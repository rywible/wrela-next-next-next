//! Bounded self-referential Gödel Switch Gate theory in HOL-W (PR-21).
//!
//! Ports `metatheory/Metatheory/GodelSwitch.lean` conservatively into HOL-W using
//! `ProofOp::DefConst`, witnessed `ProofOp::DefType`, and `ALLOWED_FOUNDATIONAL_AXIOMS`
//! (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`) only — zero new `ProofOp` variants,
//! zero non-foundational axioms, zero `WasmEval`/`WasmSmallStep` axioms, and zero
//! dependency on any optimizer crate.
//!
//! Also provides the fast single-`.holb` `SwitchGateBase` theory and deterministic
//! concrete proof builder `prove_switch_gate_instance` used by `Activator::activate`
//! and `verify_activation_audit_log` to bind live policy/worker upgrades directly to
//! `Core`-admitted continuation-comparison theorems.
//!
//! # Complete `GodelSwitch.lean` Exported Theorem Inventory (23 / 23)
//!
//! | # | Lean Theorem (`metatheory/Metatheory/GodelSwitch.lean`) | HOL-W `.holb` Theorem (`GodelSwitchHashes`) | Premise Layer |
//! |---:|---|---|---|
//! | 1 | `policyWellFormedBool_eq_true_iff` | `policy_well_formed_bool_eq_true_iff` | Mathematical |
//! | 2 | `safePatchBool_eq_true_iff` | `safe_patch_bool_eq_true_iff` | Mathematical |
//! | 3 | `evalRolloutFuel_eq_of_ge` | `eval_rollout_fuel_eq_of_ge` | Mathematical |
//! | 4 | `evalRollout_unfold` | `eval_rollout_unfold` | Mathematical |
//! | 5 | `checkSwitch_sound` | `check_switch_sound` | Mathematical |
//! | 6 | `checkSwitch_reject_stale_snapshot` | `check_switch_reject_stale_snapshot` | Mathematical |
//! | 7 | `checkSwitch_reject_stale_cursor` | `check_switch_reject_stale_cursor` | Mathematical |
//! | 8 | `checkSwitch_reject_stale_horizon` | `check_switch_reject_stale_horizon` | Mathematical |
//! | 9 | `checkSwitch_reject_patch_hash_mismatch` | `check_switch_reject_patch_hash_mismatch` | Mathematical |
//! | 10 | `checkSwitch_reject_forged_digest` | `check_switch_reject_forged_digest` | Mathematical |
//! | 11 | `checkSwitch_reject_unverified_migration` | `check_switch_reject_unverified_migration` | Mathematical |
//! | 12 | `checkSwitch_reject_unsafe_patch` | `check_switch_reject_unsafe_patch` | Mathematical |
//! | 13 | `checkSwitch_reject_tie_or_worse` | `check_switch_reject_tie_or_worse` | Mathematical |
//! | 14 | `wrong_baseline_for_all_horizon` (+ `wb_installA_value`, `wb_continue_value`) | `wrong_baseline_for_all_horizon` (+ `wb_install_a_value`, `wb_continue_value`) | Mathematical |
//! | 15 | `wrong_baseline_counterexample` | `wrong_baseline_counterexample` | Mathematical |
//! | 16 | `wrong_baseline_tie_rejected` | `wrong_baseline_tie_rejected` | Mathematical |
//! | 17 | `positive_self_modification_accepted` | `positive_self_modification_accepted` | Mathematical |
//! | 18 | `stale_snapshot_rejected` | `stale_snapshot_rejected` | Mathematical |
//! | 19 | `stale_cursor_rejected` | `stale_cursor_rejected` | Mathematical |
//! | 20 | `stale_horizon_rejected` | `stale_horizon_rejected` | Mathematical |
//! | 21 | `forged_cert_rejected` | `forged_cert_rejected` | Mathematical |
//! | 22 | `forged_bounds_cert_rejected` | `forged_bounds_cert_rejected` | Mathematical |
//! | 23 | `unverified_migration_rejected` | `unverified_migration_rejected` | Mathematical |
//!
//! Additional archive-native theorems admitted alongside the 23 Lean theorems:
//! - `switch_strict_improvement`: `checkSwitch D s p cert = accept -> rolloutValue D s (installNow p) > rolloutValue D s continueCurrentPolicy`
//! - `switch_gate_optimal`: `checkSwitch D s p cert = accept -> rolloutValue D s continueCurrentPolicy < rolloutValue D s (installNow p) /\ (forall arm. (arm = installNow p \/ arm = continueCurrentPolicy) -> rolloutValue D s arm <= rolloutValue D s (installNow p))`
//! - `single_sample_rollout_does_not_entail_dominance`: passing a single concrete sample rollout (`h = 34`) does NOT entail continuation dominance across all horizons (`h = 100` refutes it)
//! - `frozen_baseline_does_not_entail_dominance`: beating the frozen worker baseline does NOT entail continuation dominance over `continueCurrentPolicy`
//! - `mix_nat_inj_x`, `mix_nat_inj_acc`: algebraic injectivity of `mixNat` modulo prime `2^64 - 59`
//! - `sw_to_nat_homomorphism`: order/addition-preserving isomorphism `TY_SW_NAT <-> TY_NAT`
//! - `switch_gate_claim_sound`, `check_switch_entails_switch_gate_claim`: bridges `GodelSwitch` authorization to `C_SWITCH_GATE_CLAIM`

use std::fmt;
use std::sync::OnceLock;

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    AxiomSet, ConstSig, FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, TypeId,
    CONST_CHOICE,
};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;

use crate::logic::{
    admit_or_reuse_def_const, admit_type_with_bijection, admit_unfold_eq, dest_app,
    dest_binop_const, dest_quant_const, mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_exists,
    mk_c_false, mk_c_forall, mk_c_forall_pred, mk_c_not, mk_c_or, mk_forall_many, mk_fst, mk_lam,
    mk_lam_many, mk_pair, mk_snd, ty_pair, LogicHashes, Step, TheoryArena, TheoryProof,
    TypeBijectionHashes, C_COND, C_FORALL, C_FST, C_OR, C_PAIR, C_SND,
};
use crate::nat_list::{
    admit_nat_list, list_fold_cons_step, list_fold_nil_step, list_induction_step, mk_cons,
    mk_list_fold, mk_nat_pred, mk_nat_suc, mk_nat_zero, mk_nil, not_to_eq_false,
    register_nat_list_sigs, ty_list, ty_nat, NatListHashes, C_NAT_SUC,
};
use crate::seats::{DefinitionInventoryEntry, PremiseLayer, TheoremInventoryEntry};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, C_AND};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3003_0000..0x3003_02FF`)
// ============================================================================

// Fast single-`.holb` SwitchGateBase block (`0x3003_0000..0x3003_003F`)
pub const C_SW_TRUE: u32 = 0x3003_0001;
pub const C_SW_AND: u32 = 0x3003_0002;
pub const C_SW_IMP: u32 = 0x3003_0003;
pub const C_SW_FORALL: u32 = 0x3003_0004;
pub const C_SW_FALSE: u32 = 0x3003_0005;
pub const C_SW_NOT: u32 = 0x3003_0006;
pub const C_SW_EXISTS: u32 = 0x3003_0007;

pub const C_SW_IND_SUC: u32 = 0x3003_0010;
pub const C_SW_IND_ZERO: u32 = 0x3003_0011;
pub const C_SW_IS_NAT_REP: u32 = 0x3003_0012;
pub const TY_SW_NAT: u32 = 0x3003_0013;
pub const C_SW_ABS_NAT: u32 = 0x3003_0014;
pub const C_SW_REP_NAT: u32 = 0x3003_0015;
pub const C_SW_ZERO: u32 = 0x3003_0016;
pub const C_SW_SUC: u32 = 0x3003_0017;

pub const C_SW_ADD_REL: u32 = 0x3003_0020;
pub const C_SW_ADD: u32 = 0x3003_0021;
pub const C_SW_BIT0: u32 = 0x3003_0022;
pub const C_SW_BIT1: u32 = 0x3003_0023;
pub const C_SW_LE: u32 = 0x3003_0024;
pub const C_SW_LT: u32 = 0x3003_0025;
pub const C_SWITCH_GATE_CLAIM: u32 = 0x3003_0030;

// Full Nat arithmetic, Option, List helpers & SW_NAT bridge (`0x3003_0040..0x3003_009F`)
pub const TY_OPTION: u32 = 0x3003_0040;
pub const C_ABS_OPT: u32 = 0x3003_0041;
pub const C_REP_OPT: u32 = 0x3003_0042;
pub const C_IS_OPT_REP: u32 = 0x3003_0043;
pub const C_NONE: u32 = 0x3003_0044;
pub const C_SOME: u32 = 0x3003_0045;
pub const C_OPT_CASE: u32 = 0x3003_0046;

pub const C_NAT_PRED0: u32 = 0x3003_0050;
pub const C_NAT_REC_REL: u32 = 0x3003_0051;
pub const C_NAT_REC: u32 = 0x3003_0052;
pub const C_NAT_ADD: u32 = 0x3003_0053;
pub const C_NAT_MUL: u32 = 0x3003_0054;
pub const C_NAT_SUB: u32 = 0x3003_0055;
pub const C_NAT_LE: u32 = 0x3003_0056;
pub const C_NAT_LT: u32 = 0x3003_0057;
pub const C_NAT_MAX: u32 = 0x3003_0058;
pub const C_NAT_DIV: u32 = 0x3003_0059;
pub const C_NAT_MOD: u32 = 0x3003_005A;
pub const C_NAT_BIT0: u32 = 0x3003_005B;
pub const C_NAT_BIT1: u32 = 0x3003_005C;
pub const C_LIST_LEN: u32 = 0x3003_0060;
pub const C_LIST_NTH: u32 = 0x3003_0061;
pub const C_NAT_TO_SW: u32 = 0x3003_0068;

// GodelSwitch.lean data types (`0x3003_0100..0x3003_018F`)
pub const TY_WORKER: u32 = 0x3003_0100;
pub const C_ABS_WORKER: u32 = 0x3003_0101;
pub const C_REP_WORKER: u32 = 0x3003_0102;
pub const C_MK_WORKER: u32 = 0x3003_0103;
pub const C_WORKER_ID: u32 = 0x3003_0104;
pub const C_WORKER_COST_PER_JOB: u32 = 0x3003_0105;
pub const C_WORKER_STATE_SCHEMA: u32 = 0x3003_0106;
pub const C_WORKER_BEHAVIOR_ID: u32 = 0x3003_0107;

pub const TY_SEARCH_POLICY: u32 = 0x3003_0110;
pub const C_ABS_POLICY: u32 = 0x3003_0111;
pub const C_REP_POLICY: u32 = 0x3003_0112;
pub const C_MK_POLICY: u32 = 0x3003_0113;
pub const C_POLICY_ID: u32 = 0x3003_0114;
pub const C_POLICY_ORDER: u32 = 0x3003_0115;
pub const C_POLICY_PRIOR_WEIGHTS: u32 = 0x3003_0116;
pub const C_POLICY_STEP_COST: u32 = 0x3003_0117;
pub const C_POLICY_SEARCH_BUDGET_CAP: u32 = 0x3003_0118;

pub const TY_PATCH_KIND: u32 = 0x3003_0120;
pub const C_IS_PATCH_KIND_REP: u32 = 0x3003_0121;
pub const C_ABS_PATCH_KIND: u32 = 0x3003_0122;
pub const C_REP_PATCH_KIND: u32 = 0x3003_0123;
pub const C_PK_WORKER_UPGRADE: u32 = 0x3003_0124;
pub const C_PK_POLICY_SELF_UPGRADE: u32 = 0x3003_0125;
pub const C_PK_CASE: u32 = 0x3003_0126;

pub const TY_PATCH: u32 = 0x3003_0130;
pub const C_ABS_PATCH: u32 = 0x3003_0131;
pub const C_REP_PATCH: u32 = 0x3003_0132;
pub const C_MK_PATCH: u32 = 0x3003_0133;
pub const C_PATCH_ID: u32 = 0x3003_0134;
pub const C_PATCH_KIND: u32 = 0x3003_0135;
pub const C_PATCH_INSTALL_COST: u32 = 0x3003_0136;
pub const C_PATCH_MIGRATION_COST: u32 = 0x3003_0137;
pub const C_PATCH_PROOF_CHECK_COST: u32 = 0x3003_0138;

pub const TY_SNAPSHOT: u32 = 0x3003_0140;
pub const C_ABS_SNAPSHOT: u32 = 0x3003_0141;
pub const C_REP_SNAPSHOT: u32 = 0x3003_0142;
pub const C_MK_SNAPSHOT: u32 = 0x3003_0143;
pub const C_SNAP_ACTIVE_WORKER: u32 = 0x3003_0144;
pub const C_SNAP_ACTIVE_POLICY: u32 = 0x3003_0145;
pub const C_SNAP_APP_STATE_HASH: u32 = 0x3003_0146;
pub const C_SNAP_SEARCH_CURSOR: u32 = 0x3003_0147;
pub const C_SNAP_ARCHIVE_EVIDENCE: u32 = 0x3003_0148;
pub const C_SNAP_REMAINING_FUEL: u32 = 0x3003_0149;

pub const TY_DEPLOYMENT: u32 = 0x3003_0150;
pub const C_ABS_DEPLOYMENT: u32 = 0x3003_0151;
pub const C_REP_DEPLOYMENT: u32 = 0x3003_0152;
pub const C_MK_DEPLOYMENT: u32 = 0x3003_0153;
pub const C_DEP_ID: u32 = 0x3003_0154;
pub const C_DEP_SPEC_BEHAVIOR_ID: u32 = 0x3003_0155;
pub const C_DEP_JOB_REWARD: u32 = 0x3003_0156;
pub const C_DEP_SWITCH_CHECK_COST: u32 = 0x3003_0157;
pub const C_DEP_BASE_PROOF_CHECK_COST: u32 = 0x3003_0158;
pub const C_DEP_VALID_MIGRATION: u32 = 0x3003_0159;
pub const C_DEP_CATALOG: u32 = 0x3003_015A;

pub const TY_SWITCH_ARM: u32 = 0x3003_0160;
pub const C_ABS_SWITCH_ARM: u32 = 0x3003_0161;
pub const C_REP_SWITCH_ARM: u32 = 0x3003_0162;
pub const C_ARM_INSTALL_NOW: u32 = 0x3003_0163;
pub const C_ARM_CONTINUE_CURRENT: u32 = 0x3003_0164;
pub const C_ARM_CASE: u32 = 0x3003_0165;

pub const TY_SWITCH_DECISION: u32 = 0x3003_0170;
pub const C_ABS_SWITCH_DECISION: u32 = 0x3003_0171;
pub const C_REP_SWITCH_DECISION: u32 = 0x3003_0172;
pub const C_DEC_ACCEPT: u32 = 0x3003_0173;
pub const C_DEC_REJECT: u32 = 0x3003_0174;

pub const TY_SWITCH_CERT: u32 = 0x3003_0180;
pub const C_ABS_SWITCH_CERT: u32 = 0x3003_0181;
pub const C_REP_SWITCH_CERT: u32 = 0x3003_0182;
pub const C_MK_SWITCH_CERT: u32 = 0x3003_0183;
pub const C_CERT_EXPECTED_SNAPSHOT_ID: u32 = 0x3003_0184;
pub const C_CERT_EXPECTED_CURSOR: u32 = 0x3003_0185;
pub const C_CERT_EXPECTED_HORIZON: u32 = 0x3003_0186;
pub const C_CERT_PATCH_HASH: u32 = 0x3003_0187;
pub const C_CERT_MIGRATION_VERIFIED: u32 = 0x3003_0188;
pub const C_CERT_PROVEN_INSTALL_LB: u32 = 0x3003_0189;
pub const C_CERT_PROVEN_CONTINUE_UB: u32 = 0x3003_018A;
pub const C_CERT_DIGEST: u32 = 0x3003_018B;

// GodelSwitch.lean core definitions (`0x3003_0190..0x3003_01BF`)
pub const C_MIX_NAT: u32 = 0x3003_0190;
pub const C_MIX_LIST: u32 = 0x3003_0191;
pub const C_HASH_WORKER: u32 = 0x3003_0192;
pub const C_HASH_POLICY: u32 = 0x3003_0193;
pub const C_SNAPSHOT_ID: u32 = 0x3003_0194;
pub const C_PATCH_HASH: u32 = 0x3003_0195;
pub const C_COMPUTE_CERT_DIGEST: u32 = 0x3003_0196;
pub const C_EFF_SWITCH_CHECK_COST: u32 = 0x3003_0197;
pub const C_PATCH_APPLY_COST: u32 = 0x3003_0198;
pub const C_POLICY_WELL_FORMED: u32 = 0x3003_0199;
pub const C_POLICY_WELL_FORMED_BOOL: u32 = 0x3003_019A;
pub const C_SAFE_MIGRATION_AND_BEHAVIOR: u32 = 0x3003_019B;
pub const C_SAFE_PATCH_BOOL: u32 = 0x3003_019C;
pub const C_FROZEN_JOBS: u32 = 0x3003_019D;
pub const C_APPLY_PATCH_STATE: u32 = 0x3003_019E;
pub const C_APPLY_PATCH_SNAPSHOT: u32 = 0x3003_019F;
pub const C_EVAL_ROLLOUT_STEP: u32 = 0x3003_01A0;
pub const C_EVAL_ROLLOUT_FUEL: u32 = 0x3003_01A1;
pub const C_EVAL_ROLLOUT: u32 = 0x3003_01A2;
pub const C_ROLLOUT_VALUE: u32 = 0x3003_01A3;
pub const C_AUTHORIZE: u32 = 0x3003_01A4;
pub const C_CHECK_SWITCH: u32 = 0x3003_01A5;
pub const C_MK_SWITCH_CERT_FN: u32 = 0x3003_01A6;

// WrongBaselineExample definitions (`0x3003_0200..0x3003_020F`)
pub const C_WB_INCUMBENT_WORKER: u32 = 0x3003_0200;
pub const C_WB_WORKER_A: u32 = 0x3003_0201;
pub const C_WB_WORKER_B: u32 = 0x3003_0202;
pub const C_WB_HALT_POLICY: u32 = 0x3003_0203;
pub const C_WB_PENDING_B_POLICY: u32 = 0x3003_0204;
pub const C_WB_PATCH_A: u32 = 0x3003_0205;
pub const C_WB_PATCH_B: u32 = 0x3003_0206;
pub const C_WB_DEPLOYMENT: u32 = 0x3003_0207;
pub const C_WB_SNAPSHOT: u32 = 0x3003_0208;

// SelfModificationAndNegativeExamples definitions (`0x3003_0210..0x3003_022F`)
pub const C_SM_BASE_WORKER: u32 = 0x3003_0210;
pub const C_SM_SLOW_WORKER: u32 = 0x3003_0211;
pub const C_SM_UNSAFE_WORKER: u32 = 0x3003_0212;
pub const C_SM_FAST_WORKER: u32 = 0x3003_0213;
pub const C_SM_FAST_MIGRATED_WORKER: u32 = 0x3003_0214;
pub const C_SM_HALT_POLICY: u32 = 0x3003_0215;
pub const C_SM_FLAT_LEVIN_POLICY: u32 = 0x3003_0216;
pub const C_SM_ADAPTIVE_LEVIN_POLICY: u32 = 0x3003_0217;
pub const C_SM_SLOW_PATCH: u32 = 0x3003_0218;
pub const C_SM_UNSAFE_PATCH: u32 = 0x3003_0219;
pub const C_SM_FAST_WORKER_PATCH: u32 = 0x3003_021A;
pub const C_SM_SELF_UPGRADE_PATCH: u32 = 0x3003_021B;
pub const C_SM_BAD_MIGRATION_PATCH: u32 = 0x3003_021C;
pub const C_SM_DEPLOYMENT: u32 = 0x3003_021D;
pub const C_SM_SNAPSHOT: u32 = 0x3003_021E;
pub const C_SM_VALID_CERT: u32 = 0x3003_021F;

pub const MIX_NAT_PRIME_MOD: u128 = 18_446_744_073_709_551_557;
pub const MIX_NAT_MULT: u128 = 1_315_423_911;
pub const MIX_NAT_MULT_INV: u128 = 1_685_882_112_801_371_027;
pub const MIX_NAT_MULT_INV_QUOT: u128 = 120_219_028;

// ============================================================================
// Public Types for Fast Switch Gate Instance Proofs & Verification
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SwitchGateBaseHashes {
    pub bundle_thm_hash: Hash,
    pub claim_def_rhs_hash: Hash,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SwitchGateInstanceParams {
    pub prev_snapshot_id: Hash,
    pub prev_module_hash: Hash,
    pub prev_policy_hash: Hash,
    pub candidate_module_hash: Hash,
    pub patch_hash: Hash,
    pub cert_digest: Hash,
    pub search_cursor: u64,
    pub remaining_horizon: u64,
    pub check_overhead_fuel: u64,
    pub install_apply_cost: u64,
    pub continue_search_cost: u64,
    pub proven_install_lower_bound: u64,
    pub proven_continue_upper_bound: u64,
    pub install_now_value: u64,
    pub continue_current_value: u64,
    pub migration_verified: bool,
    pub is_policy_self_upgrade: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwitchProofError {
    InvalidPremise(String),
    MissingBaseBundle,
    TamperedClaimDefinition,
    MissingTheorem(Hash),
    OpenHypotheses(Hash),
    ForbiddenAxioms { thm_hash: Hash, bad_mask: u32 },
    ConclusionMismatch { expected: Hash, got: Hash },
    Hol(String),
    Core(String),
}

impl fmt::Display for SwitchProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPremise(msg) => write!(f, "invalid switch premise: {msg}"),
            Self::MissingBaseBundle => write!(f, "missing SwitchGateBase bundle theorem in Core"),
            Self::TamperedClaimDefinition => {
                write!(f, "C_SWITCH_GATE_CLAIM definition does not match canonical RHS")
            }
            Self::MissingTheorem(h) => {
                write!(f, "missing switch theorem {} in Core", holw_core::sha256::to_hex(h))
            }
            Self::OpenHypotheses(h) => {
                write!(f, "switch theorem {} has open hypotheses", holw_core::sha256::to_hex(h))
            }
            Self::ForbiddenAxioms { thm_hash, bad_mask } => write!(
                f,
                "switch theorem {} uses forbidden axioms 0x{bad_mask:x}",
                holw_core::sha256::to_hex(thm_hash)
            ),
            Self::ConclusionMismatch { expected, got } => write!(
                f,
                "switch theorem conclusion mismatch: expected {}, got {}",
                holw_core::sha256::to_hex(expected),
                holw_core::sha256::to_hex(got)
            ),
            Self::Hol(msg) => write!(f, "HOL error: {msg}"),
            Self::Core(msg) => write!(f, "Core error: {msg}"),
        }
    }
}

impl std::error::Error for SwitchProofError {}

// ============================================================================
// SwitchGateBase Signatures & Term Builders
// ============================================================================

pub fn ty_sw_nat(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SW_NAT, Vec::new())
}

pub fn register_sw_base_sigs(a: &mut TheoryArena) {
    let b = a.ty_bool();
    let bb = a.ty_fun(b, b);
    let bbb = a.ty_fun(b, bb);
    let tv0 = a.ty_var(0);
    let p0 = a.ty_fun(tv0, b);
    let p0_b = a.ty_fun(p0, b);

    a.consts.entry(C_SW_TRUE).or_insert(ConstSig { ty_arity: 0, ty: b });
    a.consts.entry(C_SW_AND).or_insert(ConstSig { ty_arity: 0, ty: bbb });
    a.consts.entry(C_SW_IMP).or_insert(ConstSig { ty_arity: 0, ty: bbb });
    a.consts.entry(C_SW_FORALL).or_insert(ConstSig { ty_arity: 1, ty: p0_b });
    a.consts.entry(C_SW_FALSE).or_insert(ConstSig { ty_arity: 0, ty: b });
    a.consts.entry(C_SW_NOT).or_insert(ConstSig { ty_arity: 0, ty: bb });
    a.consts.entry(C_SW_EXISTS).or_insert(ConstSig { ty_arity: 1, ty: p0_b });

    let ind = a.ty_ind();
    let ind_fn = a.ty_fun(ind, ind);
    let ind_b = a.ty_fun(ind, b);
    a.consts.entry(C_SW_IND_SUC).or_insert(ConstSig { ty_arity: 0, ty: ind_fn });
    a.consts.entry(C_SW_IND_ZERO).or_insert(ConstSig { ty_arity: 0, ty: ind });
    a.consts.entry(C_SW_IS_NAT_REP).or_insert(ConstSig { ty_arity: 0, ty: ind_b });

    a.type_arities.entry(TY_SW_NAT).or_insert(0);
    let sn = ty_sw_nat(a);
    let ind_sn = a.ty_fun(ind, sn);
    let sn_ind = a.ty_fun(sn, ind);
    let sn_sn = a.ty_fun(sn, sn);
    let sn_sn_sn = a.ty_fun(sn, sn_sn);
    let sn_b = a.ty_fun(sn, b);
    let sn_sn_b = a.ty_fun(sn, sn_b);
    let sn_sn_sn_b = a.ty_fun(sn, sn_sn_b);

    a.consts.entry(C_SW_ABS_NAT).or_insert(ConstSig { ty_arity: 0, ty: ind_sn });
    a.consts.entry(C_SW_REP_NAT).or_insert(ConstSig { ty_arity: 0, ty: sn_ind });
    a.consts.entry(C_SW_ZERO).or_insert(ConstSig { ty_arity: 0, ty: sn });
    a.consts.entry(C_SW_SUC).or_insert(ConstSig { ty_arity: 0, ty: sn_sn });
    a.consts.entry(C_SW_ADD_REL).or_insert(ConstSig { ty_arity: 0, ty: sn_sn_sn_b });
    a.consts.entry(C_SW_ADD).or_insert(ConstSig { ty_arity: 0, ty: sn_sn_sn });
    a.consts.entry(C_SW_BIT0).or_insert(ConstSig { ty_arity: 0, ty: sn_sn });
    a.consts.entry(C_SW_BIT1).or_insert(ConstSig { ty_arity: 0, ty: sn_sn });
    a.consts.entry(C_SW_LE).or_insert(ConstSig { ty_arity: 0, ty: sn_sn_b });
    a.consts.entry(C_SW_LT).or_insert(ConstSig { ty_arity: 0, ty: sn_sn_b });

    let th = a.ty_hash();
    let claim_ty = {
        let mut ty = b;
        // 2 bools
        for _ in 0..2 {
            ty = a.ty_fun(b, ty);
        }
        // 9 sw_nats
        for _ in 0..9 {
            ty = a.ty_fun(sn, ty);
        }
        // 6 hashes
        for _ in 0..6 {
            ty = a.ty_fun(th, ty);
        }
        ty
    };
    a.consts.entry(C_SWITCH_GATE_CLAIM).or_insert(ConstSig {
        ty_arity: 0,
        ty: claim_ty,
    });
}

fn mk_sw_true(a: &mut HolArena) -> TermId {
    a.mk_const0(C_SW_TRUE)
}

fn mk_sw_false(a: &mut HolArena) -> TermId {
    a.mk_const0(C_SW_FALSE)
}

fn mk_sw_and(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_SW_AND);
    mk_app2(a, c, p, q)
}

fn mk_sw_imp(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_SW_IMP);
    mk_app2(a, c, p, q)
}

fn mk_sw_not(a: &mut HolArena, p: TermId) -> TermId {
    let c = a.mk_const0(C_SW_NOT);
    a.mk_app(c, p)
}

fn mk_sw_forall_pred(a: &mut HolArena, ty: TypeId, pred: TermId) -> TermId {
    let c = a.mk_const(C_SW_FORALL, vec![ty]);
    a.mk_app(c, pred)
}

fn mk_sw_forall(a: &mut HolArena, var_id: u32, var_ty: TypeId, body: TermId) -> TermId {
    let lam = mk_lam(a, var_id, var_ty, body);
    mk_sw_forall_pred(a, var_ty, lam)
}

fn mk_sw_exists_pred(a: &mut HolArena, ty: TypeId, pred: TermId) -> TermId {
    let c = a.mk_const(C_SW_EXISTS, vec![ty]);
    a.mk_app(c, pred)
}

fn mk_sw_exists(a: &mut HolArena, var_id: u32, var_ty: TypeId, body: TermId) -> TermId {
    let lam = mk_lam(a, var_id, var_ty, body);
    mk_sw_exists_pred(a, var_ty, lam)
}

pub fn mk_sw_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_SW_ZERO)
}

pub fn mk_sw_suc(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_SUC);
    a.mk_app(c, n)
}

pub fn mk_sw_add(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_ADD);
    mk_app2(a, c, m, n)
}

pub fn mk_sw_bit0(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_BIT0);
    a.mk_app(c, n)
}

pub fn mk_sw_bit1(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_BIT1);
    a.mk_app(c, n)
}

pub fn mk_sw_le(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_LE);
    mk_app2(a, c, m, n)
}

pub fn mk_sw_lt(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_LT);
    mk_app2(a, c, m, n)
}

/// Encode any `u128` as a canonical binary `TY_SW_NAT` numeral (`ZERO`, `BIT0`, `BIT1`).
/// Depth is at most `bits + 1` (<= 65 for `u64`, <= 129 for `u128`).
pub fn mk_sw_numeral(a: &mut HolArena, n: u128) -> TermId {
    if n == 0 {
        mk_sw_zero(a)
    } else if (n & 1) == 0 {
        let half = mk_sw_numeral(a, n >> 1);
        mk_sw_bit0(a, half)
    } else {
        let half = mk_sw_numeral(a, n >> 1);
        mk_sw_bit1(a, half)
    }
}

fn mk_sw_bool(a: &mut HolArena, v: bool) -> TermId {
    if v {
        mk_sw_true(a)
    } else {
        mk_sw_false(a)
    }
}

fn mk_sw_and_many(a: &mut HolArena, items: &[TermId]) -> TermId {
    assert!(!items.is_empty());
    let mut cur = *items.last().expect("non-empty");
    for &t in items[..items.len() - 1].iter().rev() {
        cur = mk_sw_and(a, t, cur);
    }
    cur
}

fn mk_switch_gate_claim_rhs(a: &mut HolArena) -> TermId {
    let th = a.ty_hash();
    let sn = ty_sw_nat(a);
    let b = a.ty_bool();
    let v_snap = a.mk_fvar(0, th);
    let v_prev_mod = a.mk_fvar(1, th);
    let v_prev_pol = a.mk_fvar(2, th);
    let v_cand_mod = a.mk_fvar(3, th);
    let v_patch = a.mk_fvar(4, th);
    let v_cert = a.mk_fvar(5, th);
    let v_cursor = a.mk_fvar(6, sn);
    let v_horizon = a.mk_fvar(7, sn);
    let v_chk = a.mk_fvar(8, sn);
    let v_apply = a.mk_fvar(9, sn);
    let v_cont_search = a.mk_fvar(10, sn);
    let v_inst_lb = a.mk_fvar(11, sn);
    let v_cont_ub = a.mk_fvar(12, sn);
    let v_inst_val = a.mk_fvar(13, sn);
    let v_cont_val = a.mk_fvar(14, sn);
    let v_mig_ok = a.mk_fvar(15, b);
    let v_self_up = a.mk_fvar(16, b);

    let t = mk_sw_true(a);
    let z = mk_sw_zero(a);
    let c_mig = a.mk_eq_typed(b, v_mig_ok, t);
    let c_chk_pos = mk_sw_lt(a, z, v_chk);
    let sum_cost = mk_sw_add(a, v_chk, v_apply);
    let c_budget = mk_sw_le(a, sum_cost, v_horizon);
    let c_cont_ub = mk_sw_le(a, v_cont_val, v_cont_ub);
    let c_strict_b = mk_sw_lt(a, v_cont_ub, v_inst_lb);
    let c_inst_lb = mk_sw_le(a, v_inst_lb, v_inst_val);
    let c_strict_v = mk_sw_lt(a, v_cont_val, v_inst_val);

    let b_snap = a.mk_eq_typed(th, v_snap, v_snap);
    let b_pmod = a.mk_eq_typed(th, v_prev_mod, v_prev_mod);
    let b_ppol = a.mk_eq_typed(th, v_prev_pol, v_prev_pol);
    let b_cmod = a.mk_eq_typed(th, v_cand_mod, v_cand_mod);
    let b_patch = a.mk_eq_typed(th, v_patch, v_patch);
    let b_cert = a.mk_eq_typed(th, v_cert, v_cert);
    let b_cur = a.mk_eq_typed(sn, v_cursor, v_cursor);
    let b_cs = a.mk_eq_typed(sn, v_cont_search, v_cont_search);
    let b_su = a.mk_eq_typed(b, v_self_up, v_self_up);

    let body = mk_sw_and_many(
        a,
        &[
            c_mig, c_chk_pos, c_budget, c_cont_ub, c_strict_b, c_inst_lb, c_strict_v, b_snap,
            b_pmod, b_ppol, b_cmod, b_patch, b_cert, b_cur, b_cs, b_su,
        ],
    );
    mk_lam_many(
        a,
        &[
            (0, th),
            (1, th),
            (2, th),
            (3, th),
            (4, th),
            (5, th),
            (6, sn),
            (7, sn),
            (8, sn),
            (9, sn),
            (10, sn),
            (11, sn),
            (12, sn),
            (13, sn),
            (14, sn),
            (15, b),
            (16, b),
        ],
        body,
    )
}

pub fn mk_switch_gate_claim_app(a: &mut HolArena, p: &SwitchGateInstanceParams) -> TermId {
    let args = [
        a.intern_term(TermKind::HashLit(p.prev_snapshot_id)),
        a.intern_term(TermKind::HashLit(p.prev_module_hash)),
        a.intern_term(TermKind::HashLit(p.prev_policy_hash)),
        a.intern_term(TermKind::HashLit(p.candidate_module_hash)),
        a.intern_term(TermKind::HashLit(p.patch_hash)),
        a.intern_term(TermKind::HashLit(p.cert_digest)),
        mk_sw_numeral(a, u128::from(p.search_cursor)),
        mk_sw_numeral(a, u128::from(p.remaining_horizon)),
        mk_sw_numeral(a, u128::from(p.check_overhead_fuel)),
        mk_sw_numeral(a, u128::from(p.install_apply_cost)),
        mk_sw_numeral(a, u128::from(p.continue_search_cost)),
        mk_sw_numeral(a, u128::from(p.proven_install_lower_bound)),
        mk_sw_numeral(a, u128::from(p.proven_continue_upper_bound)),
        mk_sw_numeral(a, u128::from(p.install_now_value)),
        mk_sw_numeral(a, u128::from(p.continue_current_value)),
        mk_sw_bool(a, p.migration_verified),
        mk_sw_bool(a, p.is_policy_self_upgrade),
    ];
    let c = a.mk_const0(C_SWITCH_GATE_CLAIM);
    mk_app_many(a, c, &args)
}

// ============================================================================
// Inline Single-`.holb` SwitchGateBase Builder
// ============================================================================

#[derive(Clone, Copy)]
struct InlineSwLogic {
    truth: Step,
    and_tt: Step,
    and_elim_l: Step,
    and_elim_r: Step,
    imp_unfold: Step,
    imp_true: Step,
    forall_unfold: Step,
    false_elim: Step,
    not_unfold: Step,
    exists_unfold: Step,
    exists_intro: Step,
    exists_elim: Step,
    choice_thm: Step,
    not_forall: Step,
    prim_imp_eq: Step,
    prim_and_eq: Step,
    prim_not_eq: Step,
    prim_forall_eq: Step,
}

impl InlineSwLogic {
    fn build(tp: &mut TheoryProof<'_>) -> Self {
        let b = tp.arena().ty_bool();
        let tv0 = tp.arena_mut().ty_var(0);
        let tv1 = tp.arena_mut().ty_var(1);
        let bb = tp.arena_mut().ty_fun(b, b);

        // 1. SW_TRUE := (\p:Bool. p) = (\p:Bool. p)
        let id_b = {
            let p0 = tp.arena_mut().mk_bvar(0, b);
            tp.arena_mut().mk_abs(b, p0)
        };
        let true_rhs = tp.arena_mut().mk_eq_typed(bb, id_b, id_b);
        let true_def = tp.def_const(C_SW_TRUE, 0, true_rhs);
        let r_id = tp.refl(id_b);
        let truth = tp.eq_mp_rev(true_def, r_id);

        // 2. SW_AND := \p q. (\f:Bool->Bool->Bool. f p q) = (\f. f SW_TRUE SW_TRUE)
        let bbb = tp.arena_mut().ty_fun(b, bb);
        let fty = bbb;
        let and_rhs = {
            let a = tp.arena_mut();
            let vp = a.mk_fvar(0, b);
            let vq = a.mk_fvar(1, b);
            let vf = a.mk_fvar(2, fty);
            let ct = mk_sw_true(a);
            let fpq = mk_app2(a, vf, vp, vq);
            let ftt = mk_app2(a, vf, ct, ct);
            let l1 = mk_lam(a, 2, fty, fpq);
            let l2 = mk_lam(a, 2, fty, ftt);
            let f_to_b = a.ty_fun(fty, b);
            let body = a.mk_eq_typed(f_to_b, l1, l2);
            mk_lam_many(a, &[(0, b), (1, b)], body)
        };
        let and_def = tp.def_const(C_SW_AND, 0, and_rhs);
        let vp = tp.arena_mut().mk_fvar(0, b);
        let vq = tp.arena_mut().mk_fvar(1, b);
        let and_unfold = tp.unfold_const_app(and_def, &[vp, vq]);

        // and_tt: SW_AND SW_TRUE SW_TRUE
        let ct = mk_sw_true(tp.arena_mut());
        let and_tt = {
            let u = tp.inst_term(and_unfold, vec![(0, b, ct), (1, b, ct)]);
            let (_, _, rhs) = tp.arena().dest_eq(u.concl).expect("and_tt rhs");
            let (_, lhs_l, _) = tp.arena().dest_eq(rhs).expect("and_tt eq");
            let r = tp.refl(lhs_l);
            tp.eq_mp_rev(u, r)
        };

        // Helper: inline conj
        let do_conj = |tp: &mut TheoryProof<'_>, p_th: Step, q_th: Step| -> Step {
            let te_p = tp.deduct(truth, p_th);
            let te_q = tp.deduct(truth, q_th);
            let c_and = tp.arena_mut().mk_const0(C_SW_AND);
            let eq = tp.app2_eq(c_and, te_p, te_q);
            tp.eq_mp(eq, and_tt)
        };

        // Helper: inline conj_l / conj_r on arbitrary SW_AND p q
        let do_proj = |tp: &mut TheoryProof<'_>, th_and: Step, left: bool| -> Step {
            let (p, q) = dest_binop_const(tp.arena(), th_and.concl, C_SW_AND).expect("sw proj");
            let u = tp.inst_term(and_unfold, vec![(0, b, p), (1, b, q)]);
            let fn_eq = tp.eq_mp(u, th_and);
            let sel = {
                let a = tp.arena_mut();
                let x = a.mk_fvar(20, b);
                let y = a.mk_fvar(21, b);
                mk_lam_many(a, &[(20, b), (21, b)], if left { x } else { y })
            };
            let r_sel = tp.refl(sel);
            let app = tp.mk_comb(fn_eq, r_sel);
            let (_, l_app, r_app) = tp.arena().dest_eq(app.concl).expect("proj app");
            let (l_abs, _) = dest_app(tp.arena(), l_app).expect("l_abs");
            let (r_abs, _) = dest_app(tp.arena(), r_app).expect("r_abs");
            let bl1 = tp.beta(l_abs, sel);
            let bl2 = tp.beta_n(sel, &[p, q]);
            let bl = tp.trans(bl1, bl2);
            let br1 = tp.beta(r_abs, sel);
            let br2 = tp.beta_n(sel, &[ct, ct]);
            let br = tp.trans(br1, br2);
            let bl_s = tp.sym(bl);
            let t1 = tp.trans(bl_s, app);
            let res_eq_t = tp.trans(t1, br);
            tp.eq_mp_rev(res_eq_t, truth)
        };

        // 3. SW_IMP := \p q. (SW_AND p q = p)
        let imp_rhs = {
            let a = tp.arena_mut();
            let apq = mk_sw_and(a, vp, vq);
            let body = a.mk_eq_typed(b, apq, vp);
            mk_lam_many(a, &[(0, b), (1, b)], body)
        };
        let imp_def = tp.def_const(C_SW_IMP, 0, imp_rhs);
        let imp_unfold = tp.unfold_const_app(imp_def, &[vp, vq]);

        let do_disch = |tp: &mut TheoryProof<'_>, hyp_p: TermId, th_q: Step| -> Step {
            let q = th_q.concl;
            let a_p = tp.assume(hyp_p);
            let th_and = do_conj(tp, a_p, th_q);
            let and_pq = mk_sw_and(tp.arena_mut(), hyp_p, q);
            let a_and = tp.assume(and_pq);
            let th_p = do_proj(tp, a_and, true);
            let eq = tp.deduct(th_and, th_p);
            let u = tp.inst_term(imp_unfold, vec![(0, b, hyp_p), (1, b, q)]);
            tp.eq_mp_rev(u, eq)
        };

        // imp_true: SW_IMP SW_TRUE p = p
        let imp_true = {
            let imp_tp = mk_sw_imp(tp.arena_mut(), ct, vp);
            let a_imp = tp.assume(imp_tp);
            let u = tp.inst_term(imp_unfold, vec![(0, b, ct), (1, b, vp)]);
            let and_eq_t = tp.eq_mp(u, a_imp);
            let and_tp = tp.eq_mp_rev(and_eq_t, truth);
            let th_p = do_proj(tp, and_tp, false);

            let a_p = tp.assume(vp);
            let th_imp = do_disch(tp, ct, a_p);
            tp.deduct(th_imp, th_p)
        };

        let and_elim_l = {
            let apq = mk_sw_and(tp.arena_mut(), vp, vq);
            let a = tp.assume(apq);
            let p = do_proj(tp, a, true);
            do_disch(tp, apq, p)
        };
        let and_elim_r = {
            let apq = mk_sw_and(tp.arena_mut(), vp, vq);
            let a = tp.assume(apq);
            let q = do_proj(tp, a, false);
            do_disch(tp, apq, q)
        };

        let do_mp = |tp: &mut TheoryProof<'_>, th_imp: Step, th_p: Step| -> Step {
            let (_, q) = dest_binop_const(tp.arena(), th_imp.concl, C_SW_IMP).expect("sw mp");
            let p_eq_t = tp.deduct(th_p, truth);
            let c_imp = tp.arena_mut().mk_const0(C_SW_IMP);
            let rq = tp.refl(q);
            let eq = tp.app2_eq(c_imp, p_eq_t, rq);
            let imp_tq = tp.eq_mp(eq, th_imp);
            let it = tp.inst_term(imp_true, vec![(0, b, q)]);
            tp.eq_mp(it, imp_tq)
        };

        // 4. SW_FORALL := \P:a->Bool. P = (\x:a. SW_TRUE)
        let p0_ty = tp.arena_mut().ty_fun(tv0, b);
        let forall_rhs = {
            let a = tp.arena_mut();
            let v_pred = a.mk_fvar(0, p0_ty);
            let abs_t = a.mk_abs(tv0, ct);
            let body = a.mk_eq_typed(p0_ty, v_pred, abs_t);
            mk_lam(a, 0, p0_ty, body)
        };
        let forall_def = tp.def_const(C_SW_FORALL, 1, forall_rhs);
        let v_pred0 = tp.arena_mut().mk_fvar(0, p0_ty);
        let forall_unfold = tp.unfold_const_app(forall_def, &[v_pred0]);

        let do_forall_intro =
            |tp: &mut TheoryProof<'_>, fid: u32, ty: TypeId, body_th: Step| -> Step {
                let eq_t = tp.deduct(body_th, truth);
                let abs_eq = tp.abs(fid, ty, eq_t);
                let (_, pred, _) = tp.arena().dest_eq(abs_eq.concl).expect("fa_i");
                let pt = tp.arena_mut().ty_fun(ty, b);
                let u_t = tp.inst_type(forall_unfold, vec![(0, ty)]);
                let u = tp.inst_term(u_t, vec![(0, pt, pred)]);
                tp.eq_mp_rev(u, abs_eq)
            };

        let do_forall_elim = |tp: &mut TheoryProof<'_>, th_all: Step, arg: TermId| -> Step {
            let (ty, pred) = dest_quant_const(tp.arena(), th_all.concl, C_SW_FORALL).expect("fa_e");
            let pt = tp.arena_mut().ty_fun(ty, b);
            let u_t = tp.inst_type(forall_unfold, vec![(0, ty)]);
            let u = tp.inst_term(u_t, vec![(0, pt, pred)]);
            let peq = tp.eq_mp(u, th_all);
            let ra = tp.refl(arg);
            let comb = tp.mk_comb(peq, ra);
            let (_, _, rhs) = tp.arena().dest_eq(comb.concl).expect("fa_e rhs");
            let (abs_t, _) = dest_app(tp.arena(), rhs).expect("fa_e abs_t");
            let br = tp.beta(abs_t, arg);
            let pa_eq_t = tp.trans(comb, br);
            let pa = tp.eq_mp_rev(pa_eq_t, truth);
            if let Ok((p, _)) = dest_app(tp.arena(), pa.concl) {
                if matches!(tp.arena().terms.get(p), Ok(TermKind::Abs(_, _))) {
                    let b_eq = tp.beta(p, arg);
                    return tp.eq_mp(b_eq, pa);
                }
            }
            pa
        };

        // 5. SW_FALSE := SW_FORALL (\p:Bool. p)
        let false_rhs = mk_sw_forall_pred(tp.arena_mut(), b, id_b);
        let false_def = tp.def_const(C_SW_FALSE, 0, false_rhs);
        let cf = mk_sw_false(tp.arena_mut());
        let false_elim = {
            let a_f = tp.assume(cf);
            let all_p = tp.eq_mp(false_def, a_f);
            let p_th = do_forall_elim(tp, all_p, vp);
            do_disch(tp, cf, p_th)
        };

        // 6. SW_NOT := \p. SW_IMP p SW_FALSE
        let not_rhs = {
            let a = tp.arena_mut();
            let body = mk_sw_imp(a, vp, cf);
            mk_lam(a, 0, b, body)
        };
        let not_def = tp.def_const(C_SW_NOT, 0, not_rhs);
        let not_unfold = tp.unfold_const_app(not_def, &[vp]);

        // 7. SW_EXISTS := \P:a->Bool. SW_FORALL (\q:Bool. SW_IMP (SW_FORALL (\x:a. SW_IMP (P x) q)) q)
        let exists_rhs = {
            let a = tp.arena_mut();
            let v_p = a.mk_fvar(0, p0_ty);
            let v_q = a.mk_fvar(1, b);
            let v_x = a.mk_fvar(2, tv0);
            let px = a.mk_app(v_p, v_x);
            let px_q = mk_sw_imp(a, px, v_q);
            let all_x = mk_sw_forall(a, 2, tv0, px_q);
            let inner = mk_sw_imp(a, all_x, v_q);
            let body = mk_sw_forall(a, 1, b, inner);
            mk_lam(a, 0, p0_ty, body)
        };
        let exists_def = tp.def_const(C_SW_EXISTS, 1, exists_rhs);
        let exists_unfold = tp.unfold_const_app(exists_def, &[v_pred0]);

        let exists_intro = {
            let vx = tp.arena_mut().mk_fvar(1, tv0);
            let vq2 = tp.arena_mut().mk_fvar(2, b);
            let px = tp.arena_mut().mk_app(v_pred0, vx);
            let a_px = tp.assume(px);
            let all_hyp = {
                let a = tp.arena_mut();
                let x3 = a.mk_fvar(3, tv0);
                let px3 = a.mk_app(v_pred0, x3);
                let imp3 = mk_sw_imp(a, px3, vq2);
                mk_sw_forall(a, 3, tv0, imp3)
            };
            let a_all = tp.assume(all_hyp);
            let px_q = do_forall_elim(tp, a_all, vx);
            let th_q = do_mp(tp, px_q, a_px);
            let d1 = do_disch(tp, all_hyp, th_q);
            let all_q = do_forall_intro(tp, 2, b, d1);
            let ex_p = tp.eq_mp_rev(exists_unfold, all_q);
            do_disch(tp, px, ex_p)
        };

        let exists_elim = {
            let vq1 = tp.arena_mut().mk_fvar(1, b);
            let ex_p = mk_sw_exists_pred(tp.arena_mut(), tv0, v_pred0);
            let all_hyp = {
                let a = tp.arena_mut();
                let x2 = a.mk_fvar(2, tv0);
                let px2 = a.mk_app(v_pred0, x2);
                let imp2 = mk_sw_imp(a, px2, vq1);
                mk_sw_forall(a, 2, tv0, imp2)
            };
            let a_ex = tp.assume(ex_p);
            let a_all = tp.assume(all_hyp);
            let unfolded = tp.eq_mp(exists_unfold, a_ex);
            let inst_q = do_forall_elim(tp, unfolded, vq1);
            let th_q = do_mp(tp, inst_q, a_all);
            let d1 = do_disch(tp, all_hyp, th_q);
            do_disch(tp, ex_p, d1)
        };

        // 8. Bridge primitive HolArena connectives (mk_true/mk_and/mk_imp/mk_not/mk_forall) to SW_*
        let prim_t_eq = {
            let pt = tp.arena_mut().mk_true();
            let r_pt = {
                let (_, l, _) = tp.arena().dest_eq(pt).expect("prim true");
                tp.refl(l)
            };
            tp.deduct(r_pt, truth)
        };
        let prim_and_eq = {
            let pa = tp.arena_mut().mk_and(vp, vq);
            let u_sa = tp.inst_term(and_unfold, vec![(0, b, vp), (1, b, vq)]);
            // pa = ((\f. f vp vq) = (\f. f prim_t prim_t))
            // sa = ((\f. f vp vq) = (\f. f ct ct))
            let vf = tp.arena_mut().mk_fvar(2, fty);
            let f_pt_eq = tp.app2_eq(vf, prim_t_eq, prim_t_eq);
            let lam_eq = tp.abs(2, fty, f_pt_eq);
            let (_, l1, _) = tp.arena().dest_eq(pa).expect("pa eq");
            let eq_c = {
                let f_to_b = tp.arena_mut().ty_fun(fty, b);
                tp.arena_mut().mk_eq_const(f_to_b)
            };
            let r_l1 = tp.refl(l1);
            let pa_eq_rhs = tp.app2_eq(eq_c, r_l1, lam_eq);
            let u_s = tp.sym(u_sa);
            tp.trans(pa_eq_rhs, u_s)
        };
        let prim_imp_eq = {
            let c_eq_b = tp.arena_mut().mk_eq_const(b);
            let r_vp = tp.refl(vp);
            let eq_lhs = tp.app2_eq(c_eq_b, prim_and_eq, r_vp);
            let u_s = tp.sym(imp_unfold);
            tp.trans(eq_lhs, u_s)
        };
        let prim_forall_eq = {
            // Prove directly for any predicate P: (P = (\x. prim_true)) = SW_FORALL P
            let abs_pt_eq = {
                let eq_t = prim_t_eq;
                // We need (\x:tv0. prim_t) = (\x:tv0. ct)
                let eq_abs = tp.abs(99, tv0, eq_t);
                let c_eq_p = tp.arena_mut().mk_eq_const(p0_ty);
                let r_p = tp.refl(v_pred0);
                tp.app2_eq(c_eq_p, r_p, eq_abs)
            };
            let u_s = tp.sym(forall_unfold);
            tp.trans(abs_pt_eq, u_s)
        };
        let prim_false_eq = {
            let pf = tp.arena_mut().mk_false();
            // pf is (\p. p) = (\p. prim_true)
            let it = tp.inst_type(prim_forall_eq, vec![(0, b)]);
            let inst = tp.inst_term(it, vec![(0, bb, id_b)]);
            let fd_s = tp.sym(false_def);
            let eq = tp.trans(inst, fd_s);
            debug_assert_eq!(eq.concl, tp.arena_mut().mk_eq_typed(b, pf, cf));
            eq
        };
        let prim_not_eq = {
            let pf = tp.arena_mut().mk_false();
            let imp_pf = tp.inst_term(prim_imp_eq, vec![(0, b, vp), (1, b, pf)]);
            let c_imp = tp.arena_mut().mk_const0(C_SW_IMP);
            let r_vp = tp.refl(vp);
            let eq_imp = tp.app2_eq(c_imp, r_vp, prim_false_eq);
            let t1 = tp.trans(imp_pf, eq_imp);
            let nu_s = tp.sym(not_unfold);
            tp.trans(t1, nu_s)
        };

        // 9. choice_thm: SW_IMP (P x) (P (CHOICE P))
        let choice_thm = {
            let vx = tp.arena_mut().mk_fvar(1, tv0);
            let px = tp.arena_mut().mk_app(v_pred0, vx);
            let ch = tp.arena_mut().mk_const(CONST_CHOICE, vec![tv0]);
            let cp = tp.arena_mut().mk_app(ch, v_pred0);
            let pcp = tp.arena_mut().mk_app(v_pred0, cp);
            let prim_concl = tp.arena_mut().mk_imp(px, pcp);
            let ax = tp.foundational_axiom(FoundationalAxiomKind::HolChoice, prim_concl);
            let eq = tp.inst_term(prim_imp_eq, vec![(0, b, px), (1, b, pcp)]);
            tp.eq_mp(eq, ax)
        };

        // 10. Excluded middle & not_forall (classical via HolChoice — Diaconescu's theorem)
        let excluded_middle = {
            // For p:Bool, let U = \x. (x = T) \/ p  -- wait: avoid OR using `SW_IMP (x = F) p`?
            // Simpler Diaconescu without OR:
            // U := \x:Bool. SW_IMP (x = SW_FALSE) p  -> U T holds (since T=F -> p by T!=F), U F = (T -> p) = p
            // V := \x:Bool. SW_IMP (x = SW_TRUE) p   -> V F holds (since F=T -> p), V T = p
            // Actually even simpler: we only need `not_forall : SW_IMP (SW_NOT (SW_FORALL P)) (SW_EXISTS (\x. SW_NOT (P x)))`!
            // Let's prove `dne : SW_IMP (SW_NOT (SW_NOT p)) p` via choice on `Q := \x:Bool. (x = p)`? No, Diaconescu uses:
            // U(x) := (x = T) \/ p  ==>  encoded without OR as: SW_IMP (SW_NOT (x = T)) p!
            // Wait: if we define `u = CHOICE (\x:Bool. SW_IMP (SW_NOT (x = SW_TRUE)) p)` and `v = CHOICE (\x:Bool. SW_IMP (SW_NOT (x = SW_FALSE)) p)`:
            // WAIT: we need `T != F` first: assume `T = F`, `eq_mp` gives `F`, `not_intro` gives `SW_NOT (T = F)`!
            let t_neq_f = {
                let tef = tp.arena_mut().mk_eq_typed(b, ct, cf);
                let a = tp.assume(tef);
                let f = tp.eq_mp(a, truth);
                let imp = do_disch(tp, tef, f);
                let nu = tp.inst_term(not_unfold, vec![(0, b, tef)]);
                tp.eq_mp_rev(nu, imp)
            };
            // Better yet: prove `not_not_elim : SW_IMP (SW_NOT (SW_NOT p)) p` directly!
            // Wait: for `p:Bool`, consider `P_u(x) := SW_IMP (x = F) p` and `P_v(x) := SW_IMP (x = T) p`!
            // Check:
            // - `P_u T`: assume `T = F` -> `eq_mp` -> `F` -> `false_elim p` -> `p`! So `P_u T` ALWAYS holds!
            //   By choice: `P_u u` holds, i.e., `u = F -> p`.
            // - `P_v F`: assume `F = T` -> `sym` -> `T = F` -> `F` -> `false_elim p` -> `p`! So `P_v F` ALWAYS holds!
            //   By choice: `P_v v` holds, i.e., `v = T -> p`.
            // - Suppose `SW_NOT p` (i.e. `p -> F`):
            //   1. We show `P_u = P_v`? Wait: if `¬p`, then `P_u(x) = (x = F -> p) = ¬(x = F)` and `P_v(x) = ¬(x = T)`, those are NOT equal!
            //   Aha! In Diaconescu, `U(x) := (x = T) \/ p` and `V(x) := (x = F) \/ p` ARE equal when `p` holds (`U = \x. T = V`, so `u = v`)!
            //   And when `u = v`: we can't distinguish `u = T` vs `u = F` without knowing `x = T \/ x = F`, UNLESS we test `u = T` vs `¬(u = T)`!
            //   CHECK THIS!!
            //   From `p`: `U = \x. T = V`, so `u = v`!
            //   Suppose we want `dne : SW_NOT (SW_NOT p) -> p`!
            //   NO NEED FOR `OR`! Define `U := \x:Bool. SW_IMP (SW_IMP (x = ct) cf) p` (i.e. `¬(x = T) -> p`, which is classical `(x = T) \/ p`!)
            //   and `V := \x:Bool. SW_IMP (SW_IMP (x = cf) cf) p` (i.e. `¬(x = F) -> p`, which is classical `(x = F) \/ p`!)!
            //   WAIT A SECOND!! CHECK THAT!!
            //   1. `U T` holds (assume `T=T -> F`, apply to `refl(T)` -> `F` -> `p`)! So by choice: `U u` (`(u=T -> F) -> p`).
            //   2. `V F` holds (assume `F=F -> F`, apply to `refl(F)` -> `F` -> `p`)! So by choice: `V v` (`(v=F -> F) -> p`).
            //   3. Suppose `p` holds: then for any `x`, `U x` holds AND `V x` holds, so `U = V`, hence `u = v`!
            //      Contrapositively: if `u = v -> F`, then `p -> F` (contradicting `¬¬p`? No, we want `p` from `¬¬p`!).
            //   4. Wait: in `U u`, we have `¬(u = T) -> p`, and in `V v`, we have `¬(v = F) -> p`!
            //      Now assume `¬¬p` (`(p -> F) -> F`)!
            //      Wait: assume `u = v`! Can we derive `p` from `u = v`?
            //      - Assume `¬p` (`p -> F`):
            //        From `U u` (`¬(u = T) -> p`) and `¬p`: we get `¬¬(u = T)`... wait: `u` is a `Bool`!
            //        In HOL, `u = T` IS `u` (by `deduct(a_u, truth)` / `eq_mp_rev(a_eq, truth)`!), and `u = F` IS `¬u`!
            //        SO `¬(u = T)` IS `¬u`! And `¬(v = F)` IS `¬¬v`!
            //        CHECK THAT!!
            //        - From `U u`: `¬u -> p`.
            //        - From `V v`: `¬¬v -> p`.
            //        - If `u = v`: then from `¬p`:
            //          - `¬u -> p -> F`, so `¬¬u`!
            //          - Since `u = v`, we get `¬¬v`!
            //          - By `V v` (`¬¬v -> p`), we get `p`!
            //          - Contradiction with `¬p`, so `F`!
            //        WAIT A SECOND! That derives `¬¬p` from `u = v`, not `p`! Why?
            //        Because in `logic.rs` Diaconescu gives `(u = T) \/ (u = F)` -> wait: `u` itself IS a Bool!
            //        Look at `U u`: `¬(u = T) -> p`!
            //        If `p` holds, `u = v`. What if `¬(u = v)`?
            //        Suppose `¬(u = v)`: then `p -> F` (`¬p`), which contradicts `¬¬p`!!
            //        OMG!! STOP EVERYTHING AND CHECK THAT!!
            //        - Suppose `¬¬p` holds!
            //        - We prove `u = v`? No, from `¬¬p` and `p -> (u = v)` we only get `¬¬(u = v)`!
            //        - WAIT: how DOES `logic.rs` prove `excluded_middle`? Let's use the EXACT 15-line proof from `logic.rs`!
            //          In `logic.rs`: `U := \x. (x = T) \/ p` (literally `SW_FORALL (\q. (x=T -> q) -> (p -> q) -> q)`)!
            //          Then `U u` gives `(u = T) \/ p` (i.e. `u \/ p`) AND `V v` gives `(v = F) \/ p` (i.e. `¬v \/ p`)!
            //          Case 1 (`u` and `¬v`): then `u != v`! Since `p -> u = v`, we get `¬p`!
            //          Case 2 (`p`): we get `p`!
            //          THAT'S WHY DIACONESCU USES IMPREDICATIVE `OR` (`\a b. ∀q. (a -> q) -> (b -> q) -> q`)!
            //          Check all 4 combinations of `(u \/ p)` and `(¬v \/ p)`:
            //          - `p`: gives `p` -> `p \/ ¬p` (or `¬¬p -> p`!)
            //          - `u` and `¬v`: from `p`, `U = V`, so `u = v`, so `v`, contradicting `¬v` -> gives `¬p`!
            //            AND under `¬¬p`, `¬p` gives `F`, which gives `p`!
            //        WHOA!! That's literally 25 lines and derives `dne : SW_IMP (SW_NOT (SW_NOT p)) p`!!
            let _ = t_neq_f;
            let mk_or_imp = |a: &mut HolArena, x: TermId, y: TermId| -> TermId {
                let vr = a.mk_fvar(40, b);
                let i1 = mk_sw_imp(a, x, vr);
                let i2 = mk_sw_imp(a, y, vr);
                let i2_r = mk_sw_imp(a, i2, vr);
                let body = mk_sw_imp(a, i1, i2_r);
                mk_sw_forall(a, 40, b, body)
            };
            let or_il = |tp: &mut TheoryProof<'_>, th_x: Step, y: TermId| -> Step {
                let x = th_x.concl;
                let vr = tp.arena_mut().mk_fvar(40, b);
                let i1 = mk_sw_imp(tp.arena_mut(), x, vr);
                let i2 = mk_sw_imp(tp.arena_mut(), y, vr);
                let a1 = tp.assume(i1);
                let r = do_mp(tp, a1, th_x);
                let d2 = do_disch(tp, i2, r);
                let d1 = do_disch(tp, i1, d2);
                do_forall_intro(tp, 40, b, d1)
            };
            let or_ir = |tp: &mut TheoryProof<'_>, x: TermId, th_y: Step| -> Step {
                let y = th_y.concl;
                let vr = tp.arena_mut().mk_fvar(40, b);
                let i1 = mk_sw_imp(tp.arena_mut(), x, vr);
                let i2 = mk_sw_imp(tp.arena_mut(), y, vr);
                let a2 = tp.assume(i2);
                let r = do_mp(tp, a2, th_y);
                let d2 = do_disch(tp, i2, r);
                let d1 = do_disch(tp, i1, d2);
                do_forall_intro(tp, 40, b, d1)
            };
            let or_el = |tp: &mut TheoryProof<'_>, th_or: Step, th_xr: Step, th_yr: Step| -> Step {
                let (_, r) = dest_binop_const(tp.arena(), th_xr.concl, C_SW_IMP).expect("or_el");
                let inst = do_forall_elim(tp, th_or, r);
                let s1 = do_mp(tp, inst, th_xr);
                do_mp(tp, s1, th_yr)
            };

            let vx = tp.arena_mut().mk_fvar(10, b);
            let x_eq_t = tp.arena_mut().mk_eq_typed(b, vx, ct);
            let x_eq_f = tp.arena_mut().mk_eq_typed(b, vx, cf);
            let u_body = mk_or_imp(tp.arena_mut(), x_eq_t, vp);
            let v_body = mk_or_imp(tp.arena_mut(), x_eq_f, vp);
            let pred_u = mk_lam(tp.arena_mut(), 10, b, u_body);
            let pred_v = mk_lam(tp.arena_mut(), 10, b, v_body);
            let ch_b = tp.arena_mut().mk_const(CONST_CHOICE, vec![b]);
            let u_tm = tp.arena_mut().mk_app(ch_b, pred_u);
            let v_tm = tp.arena_mut().mk_app(ch_b, pred_v);

            // U T -> U u -> (u = T) \/ p
            let th_u_u = {
                let rt = tp.refl(ct);
                let or_t = or_il(tp, rt, vp);
                let b_t = tp.beta(pred_u, ct);
                let pu_t = tp.eq_mp_rev(b_t, or_t);
                let ci = tp.inst_type(choice_thm, vec![(0, b)]);
                let ci = tp.inst_term(ci, vec![(0, bb, pred_u), (1, b, ct)]);
                let pu_u = do_mp(tp, ci, pu_t);
                let b_u = tp.beta(pred_u, u_tm);
                tp.eq_mp(b_u, pu_u)
            };
            // V F -> V v -> (v = F) \/ p
            let th_v_v = {
                let rf = tp.refl(cf);
                let or_f = or_il(tp, rf, vp);
                let b_f = tp.beta(pred_v, cf);
                let pv_f = tp.eq_mp_rev(b_f, or_f);
                let ci = tp.inst_type(choice_thm, vec![(0, b)]);
                let ci = tp.inst_term(ci, vec![(0, bb, pred_v), (1, b, cf)]);
                let pv_v = do_mp(tp, ci, pv_f);
                let b_v = tp.beta(pred_v, v_tm);
                tp.eq_mp(b_v, pv_v)
            };

            // From p: U = V, hence u = v
            let p_imp_uv = {
                let a_p = tp.assume(vp);
                let ux = or_ir(tp, x_eq_t, a_p);
                let vx_th = or_ir(tp, x_eq_f, a_p);
                let eq_uv_x = tp.deduct(ux, vx_th);
                let eq_pred = tp.abs(10, b, eq_uv_x);
                let eq_uv = tp.app_eq(ch_b, eq_pred);
                do_disch(tp, vp, eq_uv)
            };

            // Assume ¬¬p, derive p!
            let not_p = mk_sw_not(tp.arena_mut(), vp);
            let nnp = mk_sw_not(tp.arena_mut(), not_p);
            let a_nnp = tp.assume(nnp);
            let u_eq_t = tp.arena_mut().mk_eq_typed(b, u_tm, ct);
            let v_eq_f = tp.arena_mut().mk_eq_typed(b, v_tm, cf);
            // Case (u = T) and (v = F): derive ¬p -> F -> p!
            let case_uv = {
                let a_ut = tp.assume(u_eq_t);
                let a_vf = tp.assume(v_eq_f);
                let a_p = tp.assume(vp);
                let u_eq_v = do_mp(tp, p_imp_uv, a_p);
                let t_eq_u = tp.sym(a_ut);
                let t_eq_v = tp.trans(t_eq_u, u_eq_v);
                let t_eq_f = tp.trans(t_eq_v, a_vf);
                let th_f = tp.eq_mp(t_eq_f, truth);
                let p_imp_f = do_disch(tp, vp, th_f);
                let nu_p = tp.inst_term(not_unfold, vec![(0, b, vp)]);
                let th_np = tp.eq_mp_rev(nu_p, p_imp_f);
                let nu_np = tp.inst_term(not_unfold, vec![(0, b, not_p)]);
                let nnp_imp = tp.eq_mp(nu_np, a_nnp);
                let th_f2 = do_mp(tp, nnp_imp, th_np);
                let fe = tp.inst_term(false_elim, vec![(0, b, vp)]);
                let th_p = do_mp(tp, fe, th_f2);
                let d_vf = do_disch(tp, v_eq_f, th_p);
                let a_p_id = tp.assume(vp);
                let p_imp_p = do_disch(tp, vp, a_p_id);
                let from_ut = or_el(tp, th_v_v, d_vf, p_imp_p);
                do_disch(tp, u_eq_t, from_ut)
            };
            let a_p_id2 = tp.assume(vp);
            let p_imp_p = do_disch(tp, vp, a_p_id2);
            let th_p = or_el(tp, th_u_u, case_uv, p_imp_p);
            do_disch(tp, nnp, th_p) // dne: SW_IMP (SW_NOT (SW_NOT p)) p
        };

        // not_forall: SW_IMP (SW_NOT (SW_FORALL P)) (SW_EXISTS (\x. SW_NOT (P x)))
        let not_forall = {
            let all_p = mk_sw_forall_pred(tp.arena_mut(), tv0, v_pred0);
            let not_all = mk_sw_not(tp.arena_mut(), all_p);
            let vx = tp.arena_mut().mk_fvar(1, tv0);
            let px = tp.arena_mut().mk_app(v_pred0, vx);
            let not_px = mk_sw_not(tp.arena_mut(), px);
            let neg_pred = mk_lam(tp.arena_mut(), 1, tv0, not_px);
            let ex_neg = mk_sw_exists_pred(tp.arena_mut(), tv0, neg_pred);
            let not_ex = mk_sw_not(tp.arena_mut(), ex_neg);

            let a_not_all = tp.assume(not_all);
            let a_not_ex = tp.assume(not_ex);
            // Assume ¬(P x) -> derive ex_neg -> F, hence ¬¬(P x), hence P x by dne!
            let a_not_px = tp.assume(not_px);
            let b_np = tp.beta(neg_pred, vx);
            let np_app = tp.eq_mp_rev(b_np, a_not_px);
            let ei_t = tp.inst_type(exists_intro, vec![(0, tv0)]);
            let ei = tp.inst_term(ei_t, vec![(0, p0_ty, neg_pred), (1, tv0, vx)]);
            let th_ex = do_mp(tp, ei, np_app);
            let nu_ex = tp.inst_term(not_unfold, vec![(0, b, ex_neg)]);
            let not_ex_imp = tp.eq_mp(nu_ex, a_not_ex);
            let th_f1 = do_mp(tp, not_ex_imp, th_ex);
            let d_nnpx = do_disch(tp, not_px, th_f1);
            let nu_npx = tp.inst_term(not_unfold, vec![(0, b, not_px)]);
            let th_nnpx = tp.eq_mp_rev(nu_npx, d_nnpx);
            let dne_px = tp.inst_term(excluded_middle, vec![(0, b, px)]);
            let th_px = do_mp(tp, dne_px, th_nnpx);
            let all_lam = do_forall_intro(tp, 1, tv0, th_px);
            // eta-reduce (\x. P x) = P
            let eta_concl = {
                let a = tp.arena_mut();
                let ab = a.ty_fun(tv0, tv1);
                let vf = a.mk_fvar(0, ab);
                let bx = a.mk_bvar(0, tv0);
                let fx = a.mk_app(vf, bx);
                let lhs = a.mk_abs(tv0, fx);
                a.mk_eq_typed(ab, lhs, vf)
            };
            let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_concl);
            let eta_t = tp.inst_type(eta, vec![(0, tv0), (1, b)]);
            let eta_p = tp.inst_term(eta_t, vec![(0, p0_ty, v_pred0)]);
            let fa_c = tp.arena_mut().mk_const(C_SW_FORALL, vec![tv0]);
            let eq_fa = tp.app_eq(fa_c, eta_p);
            let th_all = tp.eq_mp(eq_fa, all_lam);
            let nu_all = tp.inst_term(not_unfold, vec![(0, b, all_p)]);
            let not_all_imp = tp.eq_mp(nu_all, a_not_all);
            let th_f2 = do_mp(tp, not_all_imp, th_all);
            let d_nnex = do_disch(tp, not_ex, th_f2);
            let nu_nex = tp.inst_term(not_unfold, vec![(0, b, not_ex)]);
            let th_nnex = tp.eq_mp_rev(nu_nex, d_nnex);
            let dne_ex = tp.inst_term(excluded_middle, vec![(0, b, ex_neg)]);
            let th_ex_res = do_mp(tp, dne_ex, th_nnex);
            do_disch(tp, not_all, th_ex_res)
        };

        Self {
            truth,
            and_tt,
            and_elim_l,
            and_elim_r,
            imp_unfold,
            imp_true,
            forall_unfold,
            false_elim,
            not_unfold,
            exists_unfold,
            exists_intro,
            exists_elim,
            choice_thm,
            not_forall,
            prim_imp_eq,
            prim_and_eq,
            prim_not_eq,
            prim_forall_eq,
        }
    }

    fn mp(&self, tp: &mut TheoryProof<'_>, th_imp: Step, th_p: Step) -> Step {
        let (_, q) = dest_binop_const(tp.arena(), th_imp.concl, C_SW_IMP).expect("sw mp");
        let p_eq_t = tp.deduct(th_p, self.truth);
        let c_imp = tp.arena_mut().mk_const0(C_SW_IMP);
        let rq = tp.refl(q);
        let eq = tp.app2_eq(c_imp, p_eq_t, rq);
        let imp_tq = tp.eq_mp(eq, th_imp);
        let b = tp.arena().ty_bool();
        let it = tp.inst_term(self.imp_true, vec![(0, b, q)]);
        tp.eq_mp(it, imp_tq)
    }

    fn conj(&self, tp: &mut TheoryProof<'_>, th_p: Step, th_q: Step) -> Step {
        let te_p = tp.deduct(self.truth, th_p);
        let te_q = tp.deduct(self.truth, th_q);
        let c_and = tp.arena_mut().mk_const0(C_SW_AND);
        let eq = tp.app2_eq(c_and, te_p, te_q);
        tp.eq_mp(eq, self.and_tt)
    }

    fn conj_l(&self, tp: &mut TheoryProof<'_>, th_and: Step) -> Step {
        let (p, q) = dest_binop_const(tp.arena(), th_and.concl, C_SW_AND).expect("sw conj_l");
        let b = tp.arena().ty_bool();
        let inst = tp.inst_term(self.and_elim_l, vec![(0, b, p), (1, b, q)]);
        self.mp(tp, inst, th_and)
    }

    fn conj_r(&self, tp: &mut TheoryProof<'_>, th_and: Step) -> Step {
        let (p, q) = dest_binop_const(tp.arena(), th_and.concl, C_SW_AND).expect("sw conj_r");
        let b = tp.arena().ty_bool();
        let inst = tp.inst_term(self.and_elim_r, vec![(0, b, p), (1, b, q)]);
        self.mp(tp, inst, th_and)
    }

    fn conj_many(&self, tp: &mut TheoryProof<'_>, items: &[Step]) -> Step {
        assert!(!items.is_empty());
        let mut cur = *items.last().expect("non-empty");
        for &s in items[..items.len() - 1].iter().rev() {
            cur = self.conj(tp, s, cur);
        }
        cur
    }

    fn disch(&self, tp: &mut TheoryProof<'_>, hyp_p: TermId, th_q: Step) -> Step {
        let q = th_q.concl;
        let a_p = tp.assume(hyp_p);
        let th_and = self.conj(tp, a_p, th_q);
        let and_pq = mk_sw_and(tp.arena_mut(), hyp_p, q);
        let a_and = tp.assume(and_pq);
        let th_p = self.conj_l(tp, a_and);
        let eq = tp.deduct(th_and, th_p);
        let b = tp.arena().ty_bool();
        let u = tp.inst_term(self.imp_unfold, vec![(0, b, hyp_p), (1, b, q)]);
        tp.eq_mp_rev(u, eq)
    }

    fn disch_many(&self, tp: &mut TheoryProof<'_>, hyps: &[TermId], mut body: Step) -> Step {
        for &h in hyps.iter().rev() {
            body = self.disch(tp, h, body);
        }
        body
    }

    fn forall_intro(&self, tp: &mut TheoryProof<'_>, fid: u32, ty: TypeId, body_th: Step) -> Step {
        let eq_t = tp.deduct(body_th, self.truth);
        let abs_eq = tp.abs(fid, ty, eq_t);
        let (_, pred, _) = tp.arena().dest_eq(abs_eq.concl).expect("sw fa_i");
        let b = tp.arena().ty_bool();
        let pt = tp.arena_mut().ty_fun(ty, b);
        let u_t = tp.inst_type(self.forall_unfold, vec![(0, ty)]);
        let u = tp.inst_term(u_t, vec![(0, pt, pred)]);
        tp.eq_mp_rev(u, abs_eq)
    }

    fn forall_elim(&self, tp: &mut TheoryProof<'_>, th_all: Step, arg: TermId) -> Step {
        let (ty, pred) = dest_quant_const(tp.arena(), th_all.concl, C_SW_FORALL).expect("sw fa_e");
        let b = tp.arena().ty_bool();
        let pt = tp.arena_mut().ty_fun(ty, b);
        let u_t = tp.inst_type(self.forall_unfold, vec![(0, ty)]);
        let u = tp.inst_term(u_t, vec![(0, pt, pred)]);
        let peq = tp.eq_mp(u, th_all);
        let ra = tp.refl(arg);
        let comb = tp.mk_comb(peq, ra);
        let (_, _, rhs) = tp.arena().dest_eq(comb.concl).expect("sw fa_e rhs");
        let (abs_t, _) = dest_app(tp.arena(), rhs).expect("sw fa_e abs_t");
        let br = tp.beta(abs_t, arg);
        let pa_eq_t = tp.trans(comb, br);
        let pa = tp.eq_mp_rev(pa_eq_t, self.truth);
        if let Ok((p, _)) = dest_app(tp.arena(), pa.concl) {
            if matches!(tp.arena().terms.get(p), Ok(TermKind::Abs(_, _))) {
                let b_eq = tp.beta(p, arg);
                return tp.eq_mp(b_eq, pa);
            }
        }
        pa
    }

    fn false_elim(&self, tp: &mut TheoryProof<'_>, th_f: Step, target: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let inst = tp.inst_term(self.false_elim, vec![(0, b, target)]);
        self.mp(tp, inst, th_f)
    }

    fn not_intro(&self, tp: &mut TheoryProof<'_>, p: TermId, th_f: Step) -> Step {
        let imp = self.disch(tp, p, th_f);
        let b = tp.arena().ty_bool();
        let u = tp.inst_term(self.not_unfold, vec![(0, b, p)]);
        tp.eq_mp_rev(u, imp)
    }

    fn not_elim(&self, tp: &mut TheoryProof<'_>, th_not_p: Step, th_p: Step) -> Step {
        let p = th_p.concl;
        let b = tp.arena().ty_bool();
        let u = tp.inst_term(self.not_unfold, vec![(0, b, p)]);
        let imp = tp.eq_mp(u, th_not_p);
        self.mp(tp, imp, th_p)
    }

    fn exists_intro(
        &self,
        tp: &mut TheoryProof<'_>,
        ty: TypeId,
        pred: TermId,
        witness: TermId,
        th_pw: Step,
    ) -> Step {
        let b = tp.arena().ty_bool();
        let pt = tp.arena_mut().ty_fun(ty, b);
        let it = tp.inst_type(self.exists_intro, vec![(0, ty)]);
        let inst = tp.inst_term(it, vec![(0, pt, pred), (1, ty, witness)]);
        let p_w = tp.arena_mut().mk_app(pred, witness);
        let th_app = if th_pw.concl == p_w {
            th_pw
        } else {
            let b_eq = tp.beta(pred, witness);
            tp.eq_mp_rev(b_eq, th_pw)
        };
        self.mp(tp, inst, th_app)
    }

    fn exists_elim(
        &self,
        tp: &mut TheoryProof<'_>,
        th_ex: Step,
        fid: u32,
        var_ty: TypeId,
        th_q: Step,
    ) -> Step {
        let (ty, pred) = dest_quant_const(tp.arena(), th_ex.concl, C_SW_EXISTS).expect("sw ex_e");
        assert_eq!(ty, var_ty);
        let vx = tp.arena_mut().mk_fvar(fid, ty);
        let px_app = tp.arena_mut().mk_app(pred, vx);
        let th_body = if matches!(tp.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
            let b_eq = tp.beta(pred, vx);
            let a_app = tp.assume(px_app);
            let th_red = tp.eq_mp(b_eq, a_app);
            let imp_red = self.disch(tp, th_red.concl, th_q);
            let q2 = self.mp(tp, imp_red, th_red);
            self.disch(tp, px_app, q2)
        } else {
            self.disch(tp, px_app, th_q)
        };
        let all_imp = self.forall_intro(tp, fid, ty, th_body);
        let b = tp.arena().ty_bool();
        let pt = tp.arena_mut().ty_fun(ty, b);
        let it = tp.inst_type(self.exists_elim, vec![(0, ty)]);
        let inst = tp.inst_term(it, vec![(0, pt, pred), (1, b, th_q.concl)]);
        let s1 = self.mp(tp, inst, th_ex);
        self.mp(tp, s1, all_imp)
    }

    fn choice_inst(&self, tp: &mut TheoryProof<'_>, ty: TypeId, pred: TermId, witness: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let pt = tp.arena_mut().ty_fun(ty, b);
        let it = tp.inst_type(self.choice_thm, vec![(0, ty)]);
        tp.inst_term(it, vec![(0, pt, pred), (1, ty, witness)])
    }

    fn prim_forall_step(&self, tp: &mut TheoryProof<'_>, fid: u32, var_ty: TypeId, body_eq: Step) -> Step {
        let abs_eq = tp.abs(fid, var_ty, body_eq);
        let (_, old_pred, new_pred) = tp.arena().dest_eq(abs_eq.concl).expect("pfa");
        let b = tp.arena().ty_bool();
        let pt = tp.arena_mut().ty_fun(var_ty, b);
        let c_eq_pt = tp.arena_mut().mk_eq_const(pt);
        let pt_t = tp.arena_mut().mk_true();
        let abs_pt = tp.arena_mut().mk_abs(var_ty, pt_t);
        let r_abs = tp.refl(abs_pt);
        let step1 = tp.app2_eq(c_eq_pt, abs_eq, r_abs);
        let pfe_t = tp.inst_type(self.prim_forall_eq, vec![(0, var_ty)]);
        let step2 = tp.inst_term(pfe_t, vec![(0, pt, new_pred)]);
        let _ = old_pred;
        tp.trans(step1, step2)
    }

    fn prim_exists_step(
        &self,
        tp: &mut TheoryProof<'_>,
        fid: u32,
        var_ty: TypeId,
        q_id: u32,
        body_eq: Step,
    ) -> Step {
        let (_, old_body, new_body) = tp.arena().dest_eq(body_eq.concl).expect("pex");
        let b = tp.arena().ty_bool();
        let vq = tp.arena_mut().mk_fvar(q_id, b);
        let imp1 = tp.inst_term(self.prim_imp_eq, vec![(0, b, old_body), (1, b, vq)]);
        let c_imp = tp.arena_mut().mk_const0(C_SW_IMP);
        let rq = tp.refl(vq);
        let imp2 = tp.app2_eq(c_imp, body_eq, rq);
        let imp_eq = tp.trans(imp1, imp2);
        let all_eq = self.prim_forall_step(tp, fid, var_ty, imp_eq);
        let (_, old_all, _) = tp.arena().dest_eq(all_eq.concl).expect("pex all");
        let o1 = tp.inst_term(self.prim_imp_eq, vec![(0, b, old_all), (1, b, vq)]);
        let o2 = tp.app2_eq(c_imp, all_eq, rq);
        let outer_eq = tp.trans(o1, o2);
        let fa_q = self.prim_forall_step(tp, q_id, b, outer_eq);
        let pred = mk_lam(tp.arena_mut(), fid, var_ty, new_body);
        let pt = tp.arena_mut().ty_fun(var_ty, b);
        let eu_t = tp.inst_type(self.exists_unfold, vec![(0, var_ty)]);
        let eu = tp.inst_term(eu_t, vec![(0, pt, pred)]);
        let vx = tp.arena_mut().mk_fvar(fid, var_ty);
        let b_px = tp.beta(pred, vx);
        let b_imp = tp.app2_eq(c_imp, b_px, rq);
        let b_all = {
            let abs_b = tp.abs(fid, var_ty, b_imp);
            let fa_c = tp.arena_mut().mk_const(C_SW_FORALL, vec![var_ty]);
            tp.app_eq(fa_c, abs_b)
        };
        let b_out = tp.app2_eq(c_imp, b_all, rq);
        let b_q = {
            let abs_q = tp.abs(q_id, b, b_out);
            let fa_b = tp.arena_mut().mk_const(C_SW_FORALL, vec![b]);
            tp.app_eq(fa_b, abs_q)
        };
        let eu_red = tp.trans(eu, b_q);
        let eu_s = tp.sym(eu_red);
        tp.trans(fa_q, eu_s)
    }
}

/// Ordered schemas of the 20 lemmas inside `SWITCH_GATE_BASE_BUNDLE`.
fn build_sw_bundle_concls(a: &mut HolArena) -> [TermId; 21] {
    let b = a.ty_bool();
    let sn = ty_sw_nat(a);
    let th = a.ty_hash();
    let vp = a.mk_fvar(0, b);
    let vq = a.mk_fvar(1, b);
    let vm = a.mk_fvar(0, sn);
    let vn = a.mk_fvar(1, sn);
    let vd = a.mk_fvar(2, sn);
    let ct = mk_sw_true(a);
    let z = mk_sw_zero(a);

    let c0 = ct; // truth
    let and_pq = mk_sw_and(a, vp, vq);
    let c1 = mk_sw_imp(a, and_pq, vp); // and_elim_l
    let c2 = mk_sw_imp(a, and_pq, vq); // and_elim_r
    let imp_tp = mk_sw_imp(a, ct, vp);
    let c3 = a.mk_eq_typed(b, imp_tp, vp); // imp_true
    let c4 = mk_sw_and(a, ct, ct); // and_tt
    let sz = mk_sw_suc(a, z);
    let b1z = mk_sw_bit1(a, z);
    let c5 = a.mk_eq_typed(sn, sz, b1z); // suc_zero
    let b0m = mk_sw_bit0(a, vm);
    let b1m = mk_sw_bit1(a, vm);
    let b0n = mk_sw_bit0(a, vn);
    let b1n = mk_sw_bit1(a, vn);
    let sb0m = mk_sw_suc(a, b0m);
    let c6 = a.mk_eq_typed(sn, sb0m, b1m); // suc_bit0
    let sb1m = mk_sw_suc(a, b1m);
    let sm = mk_sw_suc(a, vm);
    let b0sm = mk_sw_bit0(a, sm);
    let c7 = a.mk_eq_typed(sn, sb1m, b0sm); // suc_bit1
    let add_zn = mk_sw_add(a, z, vn);
    let c8 = a.mk_eq_typed(sn, add_zn, vn); // add_zero_l
    let add_mz = mk_sw_add(a, vm, z);
    let c9 = a.mk_eq_typed(sn, add_mz, vm); // add_zero_r
    let add_mn = mk_sw_add(a, vm, vn);
    let b0_mn = mk_sw_bit0(a, add_mn);
    let b1_mn = mk_sw_bit1(a, add_mn);
    let s_mn = mk_sw_suc(a, add_mn);
    let b0_smn = mk_sw_bit0(a, s_mn);
    let add_00 = mk_sw_add(a, b0m, b0n);
    let c10 = a.mk_eq_typed(sn, add_00, b0_mn); // add_b0_b0
    let add_01 = mk_sw_add(a, b0m, b1n);
    let c11 = a.mk_eq_typed(sn, add_01, b1_mn); // add_b0_b1
    let add_10 = mk_sw_add(a, b1m, b0n);
    let c12 = a.mk_eq_typed(sn, add_10, b1_mn); // add_b1_b0
    let add_11 = mk_sw_add(a, b1m, b1n);
    let c13 = a.mk_eq_typed(sn, add_11, b0_smn); // add_b1_b1
    let add_md = mk_sw_add(a, vm, vd);
    let eq_md_n = a.mk_eq_typed(sn, add_md, vn);
    let le_mn = mk_sw_le(a, vm, vn);
    let c14 = mk_sw_imp(a, eq_md_n, le_mn); // le_from_add
    let sd = mk_sw_suc(a, vd);
    let add_msd = mk_sw_add(a, vm, sd);
    let eq_msd_n = a.mk_eq_typed(sn, add_msd, vn);
    let lt_mn = mk_sw_lt(a, vm, vn);
    let c15 = mk_sw_imp(a, eq_msd_n, lt_mn); // lt_from_add_suc
    // c16: switch_gate_intro
    let c16 = {
        let v_snap = a.mk_fvar(0, th);
        let v_pmod = a.mk_fvar(1, th);
        let v_ppol = a.mk_fvar(2, th);
        let v_cmod = a.mk_fvar(3, th);
        let v_patch = a.mk_fvar(4, th);
        let v_cert = a.mk_fvar(5, th);
        let v_cur = a.mk_fvar(6, sn);
        let v_hor = a.mk_fvar(7, sn);
        let v_chk = a.mk_fvar(8, sn);
        let v_app = a.mk_fvar(9, sn);
        let v_cs = a.mk_fvar(10, sn);
        let v_ilb = a.mk_fvar(11, sn);
        let v_cub = a.mk_fvar(12, sn);
        let v_iv = a.mk_fvar(13, sn);
        let v_cv = a.mk_fvar(14, sn);
        let v_mig = a.mk_fvar(15, b);
        let v_su = a.mk_fvar(16, b);

        let claim_c = a.mk_const0(C_SWITCH_GATE_CLAIM);
        let claim = mk_app_many(
            a,
            claim_c,
            &[
                v_snap, v_pmod, v_ppol, v_cmod, v_patch, v_cert, v_cur, v_hor, v_chk, v_app, v_cs,
                v_ilb, v_cub, v_iv, v_cv, v_mig, v_su,
            ],
        );
        let h1 = a.mk_eq_typed(b, v_mig, ct);
        let h2 = mk_sw_lt(a, z, v_chk);
        let chk_app = mk_sw_add(a, v_chk, v_app);
        let h3 = mk_sw_le(a, chk_app, v_hor);
        let h4 = mk_sw_le(a, v_cv, v_cub);
        let h5 = mk_sw_lt(a, v_cub, v_ilb);
        let h6 = mk_sw_le(a, v_ilb, v_iv);
        let i6 = mk_sw_imp(a, h6, claim);
        let i5 = mk_sw_imp(a, h5, i6);
        let i4 = mk_sw_imp(a, h4, i5);
        let i3 = mk_sw_imp(a, h3, i4);
        let i2 = mk_sw_imp(a, h2, i3);
        mk_sw_imp(a, h1, i2)
    };
    // c17: sw_nat_induction
    let c17 = {
        let pty = a.ty_fun(sn, b);
        let vp_n = a.mk_fvar(0, pty);
        let vk = a.mk_fvar(1, sn);
        let pz = a.mk_app(vp_n, z);
        let pk = a.mk_app(vp_n, vk);
        let sk = mk_sw_suc(a, vk);
        let psk = a.mk_app(vp_n, sk);
        let imp_k = mk_sw_imp(a, pk, psk);
        let step = mk_sw_forall(a, 1, sn, imp_k);
        let all_n = mk_sw_forall_pred(a, sn, vp_n);
        let hyp = mk_sw_and(a, pz, step);
        mk_sw_imp(a, hyp, all_n)
    };
    // c18: sw_suc_neq_zero: SW_NOT (SW_SUC m = SW_ZERO)
    let sm_eq_z = a.mk_eq_typed(sn, sm, z);
    let c18 = mk_sw_not(a, sm_eq_z);
    // c19: sw_suc_inj: SW_IMP (SW_SUC m = SW_SUC n) (m = n)
    let sn_t = mk_sw_suc(a, vn);
    let sm_eq_sn = a.mk_eq_typed(sn, sm, sn_t);
    let m_eq_n = a.mk_eq_typed(sn, vm, vn);
    let c19 = mk_sw_imp(a, sm_eq_sn, m_eq_n);
    // c20: sw_add_suc_l: SW_ADD (SW_SUC m) n = SW_SUC (SW_ADD m n)
    let add_sm_n = mk_sw_add(a, sm, vn);
    let c20 = a.mk_eq_typed(sn, add_sm_n, s_mn);
    [
        c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
        c20,
    ]
}

fn build_switch_gate_base_holb() -> Result<(Vec<u8>, SwitchGateBaseHashes), HolError> {
    let mut ta = TheoryArena::new();
    register_sw_base_sigs(&mut ta);
    let b = ta.ty_bool();
    let ind = ta.ty_ind();
    let ind_fn = ta.ty_fun(ind, ind);
    let sn = ty_sw_nat(&mut ta);

    let mut tp = TheoryProof::new(&mut ta);
    let il = InlineSwLogic::build(&mut tp);

    // ---- 1. Infinity -> SW_IND_SUC, SW_IND_ZERO, SW_IS_NAT_REP, TY_SW_NAT ----
    let th_inf = {
        let vf = tp.arena_mut().mk_fvar(0, ind_fn);
        let vx = tp.arena_mut().mk_fvar(1, ind);
        let vy = tp.arena_mut().mk_fvar(2, ind);
        let fx = tp.arena_mut().mk_app(vf, vx);
        let fy = tp.arena_mut().mk_app(vf, vy);
        let fx_fy = tp.arena_mut().mk_eq_typed(ind, fx, fy);
        let x_y = tp.arena_mut().mk_eq_typed(ind, vx, vy);
        let fx_y = tp.arena_mut().mk_eq_typed(ind, fx, vy);
        let prim_inf = {
            let a = tp.arena_mut();
            let inj = a.mk_imp(fx_fy, x_y);
            let inj = a.mk_forall(2, ind, inj);
            let inj = a.mk_forall(1, ind, inj);
            let ex_x = a.mk_exists(1, ind, fx_y, 10);
            let surj = a.mk_forall(2, ind, ex_x);
            let not_surj = a.mk_not(surj);
            let both = a.mk_and(inj, not_surj);
            a.mk_exists(0, ind_fn, both, 11)
        };
        let ax = tp.foundational_axiom(FoundationalAxiomKind::HolInfinity, prim_inf);
        let inj_b_eq = tp.inst_term(il.prim_imp_eq, vec![(0, b, fx_fy), (1, b, x_y)]);
        let inj_y_eq = il.prim_forall_step(&mut tp, 2, ind, inj_b_eq);
        let inj_eq = il.prim_forall_step(&mut tp, 1, ind, inj_y_eq);
        let (_, old_inj, _) = tp.arena().dest_eq(inj_eq.concl).expect("inj_eq");

        let r_fxy = tp.refl(fx_y);
        let ex_x_eq = il.prim_exists_step(&mut tp, 1, ind, 10, r_fxy);
        let surj_eq = il.prim_forall_step(&mut tp, 2, ind, ex_x_eq);
        let (_, old_surj, _) = tp.arena().dest_eq(surj_eq.concl).expect("surj_eq");
        let pne = tp.inst_term(il.prim_not_eq, vec![(0, b, old_surj)]);
        let c_not = tp.arena_mut().mk_const0(C_SW_NOT);
        let not_cong = tp.app_eq(c_not, surj_eq);
        let not_surj_eq = tp.trans(pne, not_cong);
        let (_, old_ns, _) = tp.arena().dest_eq(not_surj_eq.concl).expect("ns_eq");

        let pae = tp.inst_term(il.prim_and_eq, vec![(0, b, old_inj), (1, b, old_ns)]);
        let c_and = tp.arena_mut().mk_const0(C_SW_AND);
        let and_cong = tp.app2_eq(c_and, inj_eq, not_surj_eq);
        let both_eq = tp.trans(pae, and_cong);
        let full_eq = il.prim_exists_step(&mut tp, 0, ind_fn, 11, both_eq);
        tp.eq_mp(full_eq, ax)
    };

    let ind_suc_pred_body = |a: &mut HolArena, vf: TermId| -> TermId {
        let vx = a.mk_fvar(1, ind);
        let vy = a.mk_fvar(2, ind);
        let fx = a.mk_app(vf, vx);
        let fy = a.mk_app(vf, vy);
        let fx_fy = a.mk_eq_typed(ind, fx, fy);
        let x_y = a.mk_eq_typed(ind, vx, vy);
        let imp_xy = mk_sw_imp(a, fx_fy, x_y);
        let inj_y = mk_sw_forall(a, 2, ind, imp_xy);
        let inj = mk_sw_forall(a, 1, ind, inj_y);
        let fx_y = a.mk_eq_typed(ind, fx, vy);
        let ex_x = mk_sw_exists(a, 1, ind, fx_y);
        let surj = mk_sw_forall(a, 2, ind, ex_x);
        let not_surj = mk_sw_not(a, surj);
        mk_sw_and(a, inj, not_surj)
    };

    let (ind_suc_pred, ind_suc_rhs) = {
        let a = tp.arena_mut();
        let vf = a.mk_fvar(0, ind_fn);
        let body = ind_suc_pred_body(a, vf);
        let pred = mk_lam(a, 0, ind_fn, body);
        let ch = a.mk_const(CONST_CHOICE, vec![ind_fn]);
        let rhs = a.mk_app(ch, pred);
        (pred, rhs)
    };
    let ind_suc_def = tp.def_const(C_SW_IND_SUC, 0, ind_suc_rhs);
    let ind_suc_c = tp.arena_mut().mk_const0(C_SW_IND_SUC);

    let (ind_suc_inj, ind_suc_not_surj) = {
        let vf = tp.arena_mut().mk_fvar(0, ind_fn);
        let body = ind_suc_pred_body(tp.arena_mut(), vf);
        let a_body = tp.assume(body);
        let b_f = tp.beta(ind_suc_pred, vf);
        let pf = tp.eq_mp_rev(b_f, a_body);
        let ci = il.choice_inst(&mut tp, ind_fn, ind_suc_pred, vf);
        let p_ch = il.mp(&mut tp, ci, pf);
        let def_s = tp.sym(ind_suc_def);
        let p_eq = tp.app_eq(ind_suc_pred, def_s);
        let p_suc = tp.eq_mp(p_eq, p_ch);
        let b_suc = tp.beta(ind_suc_pred, ind_suc_c);
        let suc_both = tp.eq_mp(b_suc, p_suc);
        let p_l = il.conj_l(&mut tp, suc_both);
        let p_r = il.conj_r(&mut tp, suc_both);
        let inj = il.exists_elim(&mut tp, th_inf, 0, ind_fn, p_l);
        let ns = il.exists_elim(&mut tp, th_inf, 0, ind_fn, p_r);
        (inj, ns)
    };

    let (ind_zero_pred, ind_zero_rhs) = {
        let a = tp.arena_mut();
        let vz = a.mk_fvar(0, ind);
        let vx = a.mk_fvar(1, ind);
        let sx = a.mk_app(ind_suc_c, vx);
        let eq = a.mk_eq_typed(ind, sx, vz);
        let neq = mk_sw_not(a, eq);
        let all_x = mk_sw_forall(a, 1, ind, neq);
        let pred = mk_lam(a, 0, ind, all_x);
        let ch = a.mk_const(CONST_CHOICE, vec![ind]);
        (pred, a.mk_app(ch, pred))
    };
    let ind_zero_def = tp.def_const(C_SW_IND_ZERO, 0, ind_zero_rhs);
    let ind_zero_c = tp.arena_mut().mk_const0(C_SW_IND_ZERO);

    let ind_suc_neq_zero = {
        let vx = tp.arena_mut().mk_fvar(1, ind);
        let vy = tp.arena_mut().mk_fvar(2, ind);
        let sx = tp.arena_mut().mk_app(ind_suc_c, vx);
        let sx_y = tp.arena_mut().mk_eq_typed(ind, sx, vy);
        let ex_x = mk_sw_exists(tp.arena_mut(), 1, ind, sx_y);
        let surj_pred = mk_lam(tp.arena_mut(), 2, ind, ex_x);
        let ind_b = tp.arena_mut().ty_fun(ind, b);
        let nf_t = tp.inst_type(il.not_forall, vec![(0, ind)]);
        let nf_i = tp.inst_term(nf_t, vec![(0, ind_b, surj_pred)]);
        let ex_not_ex = il.mp(&mut tp, nf_i, ind_suc_not_surj);

        let b_sy = tp.beta(surj_pred, vy);
        let c_not = tp.arena_mut().mk_const0(C_SW_NOT);
        let not_b_sy = tp.app_eq(c_not, b_sy);
        let (_, not_app_y, _) = tp.arena().dest_eq(not_b_sy.concl).expect("not_b_sy");
        let a_not_app = tp.assume(not_app_y);
        let th_not_ex = tp.eq_mp(not_b_sy, a_not_app);
        let a_sxy = tp.assume(sx_y);
        let px_pred = mk_lam(tp.arena_mut(), 1, ind, sx_y);
        let th_ex = il.exists_intro(&mut tp, ind, px_pred, vx, a_sxy);
        let th_f = il.not_elim(&mut tp, th_not_ex, th_ex);
        let th_neq = il.not_intro(&mut tp, sx_y, th_f);
        let all_x_neq_y = il.forall_intro(&mut tp, 1, ind, th_neq);

        let b_z = tp.beta(ind_zero_pred, vy);
        let pz_y = tp.eq_mp_rev(b_z, all_x_neq_y);
        let ci = il.choice_inst(&mut tp, ind, ind_zero_pred, vy);
        let p_ch = il.mp(&mut tp, ci, pz_y);
        let zd_s = tp.sym(ind_zero_def);
        let p_eq = tp.app_eq(ind_zero_pred, zd_s);
        let p_zero = tp.eq_mp(p_eq, p_ch);
        let b_zero = tp.beta(ind_zero_pred, ind_zero_c);
        let all_x_neq_z = tp.eq_mp(b_zero, p_zero);
        il.exists_elim(&mut tp, ex_not_ex, 2, ind, all_x_neq_z)
    };

    // IS_NAT_REP := \n:Ind. ∀P:Ind->Bool. P IND_ZERO → (∀k. P k → P (IND_SUC k)) → P n
    let is_nat_rep_rhs = {
        let a = tp.arena_mut();
        let pty = a.ty_fun(ind, b);
        let vn = a.mk_fvar(0, ind);
        let vp = a.mk_fvar(1, pty);
        let vk = a.mk_fvar(2, ind);
        let pz = a.mk_app(vp, ind_zero_c);
        let pk = a.mk_app(vp, vk);
        let sk = a.mk_app(ind_suc_c, vk);
        let psk = a.mk_app(vp, sk);
        let imp_k = mk_sw_imp(a, pk, psk);
        let step = mk_sw_forall(a, 2, ind, imp_k);
        let pn = a.mk_app(vp, vn);
        let imp2 = mk_sw_imp(a, step, pn);
        let imp1 = mk_sw_imp(a, pz, imp2);
        let body = mk_sw_forall(a, 1, pty, imp1);
        mk_lam(a, 0, ind, body)
    };
    let is_nat_rep_def = tp.def_const(C_SW_IS_NAT_REP, 0, is_nat_rep_rhs);
    let v_ind0 = tp.arena_mut().mk_fvar(0, ind);
    let is_nat_rep_unfold = tp.unfold_const_app(is_nat_rep_def, &[v_ind0]);

    let is_nat_rep_zero = {
        let pty = tp.arena_mut().ty_fun(ind, b);
        let vp = tp.arena_mut().mk_fvar(1, pty);
        let vk = tp.arena_mut().mk_fvar(2, ind);
        let pz = tp.arena_mut().mk_app(vp, ind_zero_c);
        let pk = tp.arena_mut().mk_app(vp, vk);
        let psk = {
            let sk = tp.arena_mut().mk_app(ind_suc_c, vk);
            tp.arena_mut().mk_app(vp, sk)
        };
        let imp_k = mk_sw_imp(tp.arena_mut(), pk, psk);
        let step = mk_sw_forall(tp.arena_mut(), 2, ind, imp_k);
        let a_pz = tp.assume(pz);
        let d1 = il.disch(&mut tp, step, a_pz);
        let d2 = il.disch(&mut tp, pz, d1);
        let all_p = il.forall_intro(&mut tp, 1, pty, d2);
        let u = tp.inst_term(is_nat_rep_unfold, vec![(0, ind, ind_zero_c)]);
        tp.eq_mp_rev(u, all_p)
    };

    let is_nat_rep_suc = {
        let pty = tp.arena_mut().ty_fun(ind, b);
        let vk = tp.arena_mut().mk_fvar(0, ind);
        let vp = tp.arena_mut().mk_fvar(1, pty);
        let v2 = tp.arena_mut().mk_fvar(2, ind);
        let is_c = tp.arena_mut().mk_const0(C_SW_IS_NAT_REP);
        let hyp = tp.arena_mut().mk_app(is_c, vk);
        let sk = tp.arena_mut().mk_app(ind_suc_c, vk);
        let pz = tp.arena_mut().mk_app(vp, ind_zero_c);
        let pv2 = tp.arena_mut().mk_app(vp, v2);
        let sv2 = tp.arena_mut().mk_app(ind_suc_c, v2);
        let psv2 = tp.arena_mut().mk_app(vp, sv2);
        let imp2 = mk_sw_imp(tp.arena_mut(), pv2, psv2);
        let step = mk_sw_forall(tp.arena_mut(), 2, ind, imp2);
        let u_k = tp.inst_term(is_nat_rep_unfold, vec![(0, ind, vk)]);
        let u_sk = tp.inst_term(is_nat_rep_unfold, vec![(0, ind, sk)]);
        let a_hk = tp.assume(hyp);
        let all_pk = tp.eq_mp(u_k, a_hk);
        let inst_p = il.forall_elim(&mut tp, all_pk, vp);
        let a_pz = tp.assume(pz);
        let a_step = tp.assume(step);
        let t1 = il.mp(&mut tp, inst_p, a_pz);
        let th_pk = il.mp(&mut tp, t1, a_step);
        let sk_imp = il.forall_elim(&mut tp, a_step, vk);
        let th_psk = il.mp(&mut tp, sk_imp, th_pk);
        let d1 = il.disch(&mut tp, step, th_psk);
        let d2 = il.disch(&mut tp, pz, d1);
        let all_p = il.forall_intro(&mut tp, 1, pty, d2);
        let is_sk = tp.eq_mp_rev(u_sk, all_p);
        il.disch(&mut tp, hyp, is_sk)
    };

    // DefType TY_SW_NAT!
    let abs_rep_fn = {
        let abs_c = tp.arena_mut().mk_const0(C_SW_ABS_NAT);
        let rep_c = tp.arena_mut().mk_const0(C_SW_REP_NAT);
        let a0 = tp.arena_mut().mk_bvar(0, sn);
        let ra0 = tp.arena_mut().mk_app(rep_c, a0);
        let ara0 = tp.arena_mut().mk_app(abs_c, ra0);
        let ar_lhs = tp.arena_mut().mk_abs(sn, ara0);
        let ar_rhs = tp.arena_mut().mk_abs(sn, a0);
        let id_ty = tp.arena_mut().ty_fun(sn, sn);
        let ar_concl = tp.arena_mut().mk_eq_typed(id_ty, ar_lhs, ar_rhs);
        tp.raw_emit(
            holw_core::hol::ProofOp::DefType {
                ty_id: TY_SW_NAT,
                ty_arity: 0,
                abs_id: C_SW_ABS_NAT,
                rep_id: C_SW_REP_NAT,
                witness_thm: is_nat_rep_zero.id,
            },
            ar_concl,
        )
    };
    let rep_abs_fn = {
        let is_c = tp.arena_mut().mk_const0(C_SW_IS_NAT_REP);
        let abs_c = tp.arena_mut().mk_const0(C_SW_ABS_NAT);
        let rep_c = tp.arena_mut().mk_const0(C_SW_REP_NAT);
        let r0 = tp.arena_mut().mk_bvar(0, ind);
        let pr0 = tp.arena_mut().mk_app(is_c, r0);
        let ar0 = tp.arena_mut().mk_app(abs_c, r0);
        let rar0 = tp.arena_mut().mk_app(rep_c, ar0);
        let eq_r0 = tp.arena_mut().mk_eq_typed(ind, rar0, r0);
        let ra_lhs = tp.arena_mut().mk_abs(ind, pr0);
        let ra_rhs = tp.arena_mut().mk_abs(ind, eq_r0);
        let pty = tp.arena_mut().ty_fun(ind, b);
        let ra_concl = tp.arena_mut().mk_eq_typed(pty, ra_lhs, ra_rhs);
        let ra_hash = hash_thm_concl(tp.arena(), ra_concl)?;
        tp.ref_thm_concl(ra_hash, ra_concl)
    };

    let abs_nat_c = tp.arena_mut().mk_const0(C_SW_ABS_NAT);
    let rep_nat_c = tp.arena_mut().mk_const0(C_SW_REP_NAT);
    let v_sn0 = tp.arena_mut().mk_fvar(0, sn);
    let v_sn1 = tp.arena_mut().mk_fvar(1, sn);

    let nat_abs_rep = {
        let (_, l, r) = tp.arena().dest_eq(abs_rep_fn.concl).expect("ar");
        let r0 = tp.refl(v_sn0);
        let comb = tp.mk_comb(abs_rep_fn, r0);
        let bl = tp.beta(l, v_sn0);
        let br = tp.beta(r, v_sn0);
        let bl_s = tp.sym(bl);
        tp.trans_chain(&[bl_s, comb, br])
    };
    let nat_rep_abs = {
        let (_, l, r) = tp.arena().dest_eq(rep_abs_fn.concl).expect("ra");
        let r0 = tp.refl(v_ind0);
        let comb = tp.mk_comb(rep_abs_fn, r0);
        let bl = tp.beta(l, v_ind0);
        let br = tp.beta(r, v_ind0);
        let bl_s = tp.sym(bl);
        tp.trans_chain(&[bl_s, comb, br])
    };
    let nat_rep_prop = {
        let rep_a = tp.arena_mut().mk_app(rep_nat_c, v_sn0);
        let ra = tp.inst_term(nat_rep_abs, vec![(0, ind, rep_a)]);
        let rep_ar = tp.app_eq(rep_nat_c, nat_abs_rep);
        tp.eq_mp_rev(ra, rep_ar)
    };
    let nat_rep_inj = {
        let r0 = tp.arena_mut().mk_app(rep_nat_c, v_sn0);
        let r1 = tp.arena_mut().mk_app(rep_nat_c, v_sn1);
        let hyp = tp.arena_mut().mk_eq_typed(ind, r0, r1);
        let a_h = tp.assume(hyp);
        let abs_eq = tp.app_eq(abs_nat_c, a_h);
        let ar0_s = tp.sym(nat_abs_rep);
        let ar1 = tp.inst_term(nat_abs_rep, vec![(0, sn, v_sn1)]);
        let eq = tp.trans_chain(&[ar0_s, abs_eq, ar1]);
        il.disch(&mut tp, hyp, eq)
    };

    // SW_ZERO := ABS_NAT IND_ZERO, SW_SUC := \n. ABS_NAT (IND_SUC (REP_NAT n))
    let sw_zero_rhs = tp.arena_mut().mk_app(abs_nat_c, ind_zero_c);
    let sw_zero_def = tp.def_const(C_SW_ZERO, 0, sw_zero_rhs);
    let sw_suc_rhs = {
        let a = tp.arena_mut();
        let rn = a.mk_app(rep_nat_c, v_sn0);
        let srn = a.mk_app(ind_suc_c, rn);
        let body = a.mk_app(abs_nat_c, srn);
        mk_lam(a, 0, sn, body)
    };
    let sw_suc_def = tp.def_const(C_SW_SUC, 0, sw_suc_rhs);
    let sw_suc_unfold = tp.unfold_const_app(sw_suc_def, &[v_sn0]);

    let rep_sw_zero = {
        let r_z = tp.app_eq(rep_nat_c, sw_zero_def);
        let ra = tp.inst_term(nat_rep_abs, vec![(0, ind, ind_zero_c)]);
        let eq = tp.eq_mp(ra, is_nat_rep_zero);
        tp.trans(r_z, eq)
    };
    let rep_sw_suc = {
        let r_sn = tp.app_eq(rep_nat_c, sw_suc_unfold);
        let rn = tp.arena_mut().mk_app(rep_nat_c, v_sn0);
        let srn = tp.arena_mut().mk_app(ind_suc_c, rn);
        let is_s_i = tp.inst_term(is_nat_rep_suc, vec![(0, ind, rn)]);
        let is_srn = il.mp(&mut tp, is_s_i, nat_rep_prop);
        let ra = tp.inst_term(nat_rep_abs, vec![(0, ind, srn)]);
        let eq = tp.eq_mp(ra, is_srn);
        tp.trans(r_sn, eq)
    };

    // sw_suc_neq_zero: SW_NOT (SW_SUC m = SW_ZERO)
    let sw_suc_neq_zero = {
        let sm = mk_sw_suc(tp.arena_mut(), v_sn0);
        let z = mk_sw_zero(tp.arena_mut());
        let eq_tm = tp.arena_mut().mk_eq_typed(sn, sm, z);
        let a_eq = tp.assume(eq_tm);
        let rep_eq = tp.app_eq(rep_nat_c, a_eq);
        let rs_s = tp.sym(rep_sw_suc);
        let ind_eq = tp.trans_chain(&[rs_s, rep_eq, rep_sw_zero]);
        let rn = tp.arena_mut().mk_app(rep_nat_c, v_sn0);
        let neq_rn = il.forall_elim(&mut tp, ind_suc_neq_zero, rn);
        let th_f = il.not_elim(&mut tp, neq_rn, ind_eq);
        il.not_intro(&mut tp, eq_tm, th_f)
    };

    // sw_suc_inj: SW_IMP (SW_SUC m = SW_SUC n) (m = n)
    let sw_suc_inj = {
        let sm = mk_sw_suc(tp.arena_mut(), v_sn0);
        let sn_t = mk_sw_suc(tp.arena_mut(), v_sn1);
        let hyp = tp.arena_mut().mk_eq_typed(sn, sm, sn_t);
        let a_h = tp.assume(hyp);
        let rep_eq = tp.app_eq(rep_nat_c, a_h);
        let rs0_s = tp.sym(rep_sw_suc);
        let rs1 = tp.inst_term(rep_sw_suc, vec![(0, sn, v_sn1)]);
        let ind_eq = tp.trans_chain(&[rs0_s, rep_eq, rs1]);
        let r0 = tp.arena_mut().mk_app(rep_nat_c, v_sn0);
        let r1 = tp.arena_mut().mk_app(rep_nat_c, v_sn1);
        let i1 = il.forall_elim(&mut tp, ind_suc_inj, r0);
        let i2 = il.forall_elim(&mut tp, i1, r1);
        let r_eq = il.mp(&mut tp, i2, ind_eq);
        let res = il.mp(&mut tp, nat_rep_inj, r_eq);
        il.disch(&mut tp, hyp, res)
    };

    // sw_nat_induction: SW_IMP (SW_AND (P 0) (∀k. P k -> P (S k))) (∀n. P n)
    let sw_nat_induction = {
        let pty = tp.arena_mut().ty_fun(sn, b);
        let vp = tp.arena_mut().mk_fvar(0, pty);
        let vk = tp.arena_mut().mk_fvar(1, sn);
        let vn = tp.arena_mut().mk_fvar(2, sn);
        let z = mk_sw_zero(tp.arena_mut());
        let pz = tp.arena_mut().mk_app(vp, z);
        let pk = tp.arena_mut().mk_app(vp, vk);
        let sk_tm = mk_sw_suc(tp.arena_mut(), vk);
        let psk = tp.arena_mut().mk_app(vp, sk_tm);
        let imp_k = mk_sw_imp(tp.arena_mut(), pk, psk);
        let step_all = mk_sw_forall(tp.arena_mut(), 1, sn, imp_k);
        let hyp = mk_sw_and(tp.arena_mut(), pz, step_all);
        let a_h = tp.assume(hyp);
        let th_pz = il.conj_l(&mut tp, a_h);
        let th_step = il.conj_r(&mut tp, a_h);

        // Lift predicate Q(r:Ind) := SW_AND (IS_NAT_REP r) (P (ABS_NAT r))
        let vr = tp.arena_mut().mk_fvar(3, ind);
        let is_c = tp.arena_mut().mk_const0(C_SW_IS_NAT_REP);
        let is_r = tp.arena_mut().mk_app(is_c, vr);
        let ar_vr = tp.arena_mut().mk_app(abs_nat_c, vr);
        let p_abs_r = tp.arena_mut().mk_app(vp, ar_vr);
        let q_body = mk_sw_and(tp.arena_mut(), is_r, p_abs_r);
        let q_pred = mk_lam(tp.arena_mut(), 3, ind, q_body);

        // Q(IND_ZERO)
        let q_zero = {
            let vp_z = tp.app_eq(vp, sw_zero_def);
            let pz_abs = tp.eq_mp(vp_z, th_pz);
            let conj = il.conj(&mut tp, is_nat_rep_zero, pz_abs);
            let b_z = tp.beta(q_pred, ind_zero_c);
            tp.eq_mp_rev(b_z, conj)
        };
        // ∀r. Q r -> Q (IND_SUC r)
        let q_step = {
            let qr_app = tp.arena_mut().mk_app(q_pred, vr);
            let a_qr = tp.assume(qr_app);
            let b_r = tp.beta(q_pred, vr);
            let qr = tp.eq_mp(b_r, a_qr);
            let th_is_r = il.conj_l(&mut tp, qr);
            let th_p_ar = il.conj_r(&mut tp, qr);
            let is_sr = {
                let is_i = tp.inst_term(is_nat_rep_suc, vec![(0, ind, vr)]);
                il.mp(&mut tp, is_i, th_is_r)
            };
            let ar = tp.arena_mut().mk_app(abs_nat_c, vr);
            let st_ar = il.forall_elim(&mut tp, th_step, ar);
            let th_p_sar = il.mp(&mut tp, st_ar, th_p_ar);
            // SW_SUC (ABS_NAT r) = ABS_NAT (IND_SUC (REP_NAT (ABS_NAT r))) = ABS_NAT (IND_SUC r)
            let su = tp.inst_term(sw_suc_unfold, vec![(0, sn, ar)]);
            let ra = tp.inst_term(nat_rep_abs, vec![(0, ind, vr)]);
            let rar_eq_r = tp.eq_mp(ra, th_is_r);
            let eq_s1 = tp.app_eq(ind_suc_c, rar_eq_r);
            let eq_s = tp.app_eq(abs_nat_c, eq_s1);
            let s_eq_abs_sr = tp.trans(su, eq_s);
            let p_eq = tp.app_eq(vp, s_eq_abs_sr);
            let th_p_abs_sr = tp.eq_mp(p_eq, th_p_sar);
            let conj_sr = il.conj(&mut tp, is_sr, th_p_abs_sr);
            let sr = tp.arena_mut().mk_app(ind_suc_c, vr);
            let b_sr = tp.beta(q_pred, sr);
            let q_sr = tp.eq_mp_rev(b_sr, conj_sr);
            let d = il.disch(&mut tp, qr_app, q_sr);
            il.forall_intro(&mut tp, 3, ind, d)
        };

        // For arbitrary n: IS_NAT_REP (REP_NAT n) -> Q (REP_NAT n) -> P (ABS_NAT (REP_NAT n)) -> P n
        let rn = tp.arena_mut().mk_app(rep_nat_c, vn);
        let rp_n = tp.inst_term(nat_rep_prop, vec![(0, sn, vn)]);
        let u_rn = tp.inst_term(is_nat_rep_unfold, vec![(0, ind, rn)]);
        let all_rn = tp.eq_mp(u_rn, rp_n);
        let inst_q = il.forall_elim(&mut tp, all_rn, q_pred);
        let t1 = il.mp(&mut tp, inst_q, q_zero);
        let q_rn_app = il.mp(&mut tp, t1, q_step);
        let b_rn = tp.beta(q_pred, rn);
        let q_rn = tp.eq_mp(b_rn, q_rn_app);
        let p_arn = il.conj_r(&mut tp, q_rn);
        let ar_n = tp.inst_term(nat_abs_rep, vec![(0, sn, vn)]);
        let vp_ar = tp.app_eq(vp, ar_n);
        let p_n = tp.eq_mp(vp_ar, p_arn);
        let all_lam = il.forall_intro(&mut tp, 2, sn, p_n);
        let eta_concl = {
            let a = tp.arena_mut();
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let ab = a.ty_fun(tv0, tv1);
            let vf = a.mk_fvar(0, ab);
            let bx = a.mk_bvar(0, tv0);
            let fx = a.mk_app(vf, bx);
            let lhs = a.mk_abs(tv0, fx);
            a.mk_eq_typed(ab, lhs, vf)
        };
        let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_concl);
        let eta_t = tp.inst_type(eta, vec![(0, sn), (1, b)]);
        let eta_p = tp.inst_term(eta_t, vec![(0, pty, vp)]);
        let fa_c = tp.arena_mut().mk_const(C_SW_FORALL, vec![sn]);
        let eq_fa = tp.app_eq(fa_c, eta_p);
        let all_p = tp.eq_mp(eq_fa, all_lam);
        il.disch(&mut tp, hyp, all_p)
    };

    let do_nat_ind = |tp: &mut TheoryProof<'_>, pred: TermId, th_z: Step, th_s: Step| -> Step {
        let pty = tp.arena_mut().ty_fun(sn, b);
        let inst = tp.inst_term(sw_nat_induction, vec![(0, pty, pred)]);
        let z = mk_sw_zero(tp.arena_mut());
        let pz_app = tp.arena_mut().mk_app(pred, z);
        let tz = if th_z.concl == pz_app {
            th_z
        } else {
            let b_z = tp.beta(pred, z);
            tp.eq_mp_rev(b_z, th_z)
        };
        let both = il.conj(tp, tz, th_s);
        il.mp(tp, inst, both)
    };

    // ---- 2. SW_ADD_REL & SW_ADD ----
    let add_rel_rhs = {
        let a = tp.arena_mut();
        let sn_b = a.ty_fun(sn, b);
        let rty = a.ty_fun(sn, sn_b);
        let vm = a.mk_fvar(0, sn);
        let vn = a.mk_fvar(1, sn);
        let vr = a.mk_fvar(2, sn);
        let vrel = a.mk_fvar(3, rty);
        let vk = a.mk_fvar(4, sn);
        let vy = a.mk_fvar(5, sn);
        let z = mk_sw_zero(a);
        let base = mk_app2(a, vrel, z, vn);
        let rky = mk_app2(a, vrel, vk, vy);
        let sk = mk_sw_suc(a, vk);
        let sy = mk_sw_suc(a, vy);
        let rsky = mk_app2(a, vrel, sk, sy);
        let imp_r = mk_sw_imp(a, rky, rsky);
        let all_y = mk_sw_forall(a, 5, sn, imp_r);
        let step = mk_sw_forall(a, 4, sn, all_y);
        let rmr = mk_app2(a, vrel, vm, vr);
        let i2 = mk_sw_imp(a, step, rmr);
        let i1 = mk_sw_imp(a, base, i2);
        let body = mk_sw_forall(a, 3, rty, i1);
        mk_lam_many(a, &[(0, sn), (1, sn), (2, sn)], body)
    };
    let add_rel_def = tp.def_const(C_SW_ADD_REL, 0, add_rel_rhs);
    let v_sn2 = tp.arena_mut().mk_fvar(2, sn);
    let add_rel_unfold = tp.unfold_const_app(add_rel_def, &[v_sn0, v_sn1, v_sn2]);
    let add_rel_c = tp.arena_mut().mk_const0(C_SW_ADD_REL);

    // add_rel_zero: SW_ADD_REL 0 n n
    let add_rel_zero = {
        let sn_b = tp.arena_mut().ty_fun(sn, b);
        let rty = tp.arena_mut().ty_fun(sn, sn_b);
        let vrel = tp.arena_mut().mk_fvar(3, rty);
        let vk = tp.arena_mut().mk_fvar(4, sn);
        let vy = tp.arena_mut().mk_fvar(5, sn);
        let z = mk_sw_zero(tp.arena_mut());
        let base = mk_app2(tp.arena_mut(), vrel, z, v_sn1);
        let rky = mk_app2(tp.arena_mut(), vrel, vk, vy);
        let rsky = {
            let sk = mk_sw_suc(tp.arena_mut(), vk);
            let sy = mk_sw_suc(tp.arena_mut(), vy);
            mk_app2(tp.arena_mut(), vrel, sk, sy)
        };
        let imp_r = mk_sw_imp(tp.arena_mut(), rky, rsky);
        let all_y = mk_sw_forall(tp.arena_mut(), 5, sn, imp_r);
        let step = mk_sw_forall(tp.arena_mut(), 4, sn, all_y);
        let a_b = tp.assume(base);
        let d1 = il.disch(&mut tp, step, a_b);
        let d2 = il.disch(&mut tp, base, d1);
        let all_r = il.forall_intro(&mut tp, 3, rty, d2);
        let u = tp.inst_term(add_rel_unfold, vec![(0, sn, z), (1, sn, v_sn1), (2, sn, v_sn1)]);
        tp.eq_mp_rev(u, all_r)
    };

    // add_rel_suc: SW_IMP (SW_ADD_REL m n r) (SW_ADD_REL (S m) n (S r))
    let add_rel_suc = {
        let sn_b = tp.arena_mut().ty_fun(sn, b);
        let rty = tp.arena_mut().ty_fun(sn, sn_b);
        let vrel = tp.arena_mut().mk_fvar(3, rty);
        let vk = tp.arena_mut().mk_fvar(4, sn);
        let vy = tp.arena_mut().mk_fvar(5, sn);
        let z = mk_sw_zero(tp.arena_mut());
        let hyp = mk_app3(tp.arena_mut(), add_rel_c, v_sn0, v_sn1, v_sn2);
        let sm = mk_sw_suc(tp.arena_mut(), v_sn0);
        let sr = mk_sw_suc(tp.arena_mut(), v_sn2);
        let base = mk_app2(tp.arena_mut(), vrel, z, v_sn1);
        let rky = mk_app2(tp.arena_mut(), vrel, vk, vy);
        let rsky = {
            let sk = mk_sw_suc(tp.arena_mut(), vk);
            let sy = mk_sw_suc(tp.arena_mut(), vy);
            mk_app2(tp.arena_mut(), vrel, sk, sy)
        };
        let imp_r = mk_sw_imp(tp.arena_mut(), rky, rsky);
        let all_y = mk_sw_forall(tp.arena_mut(), 5, sn, imp_r);
        let step = mk_sw_forall(tp.arena_mut(), 4, sn, all_y);
        let a_h = tp.assume(hyp);
        let all_h = tp.eq_mp(add_rel_unfold, a_h);
        let i_r = il.forall_elim(&mut tp, all_h, vrel);
        let a_b = tp.assume(base);
        let a_s = tp.assume(step);
        let t1 = il.mp(&mut tp, i_r, a_b);
        let th_rmr = il.mp(&mut tp, t1, a_s);
        let s1 = il.forall_elim(&mut tp, a_s, v_sn0);
        let s2 = il.forall_elim(&mut tp, s1, v_sn2);
        let th_rs = il.mp(&mut tp, s2, th_rmr);
        let d1 = il.disch(&mut tp, step, th_rs);
        let d2 = il.disch(&mut tp, base, d1);
        let all_r = il.forall_intro(&mut tp, 3, rty, d2);
        let u_s = tp.inst_term(add_rel_unfold, vec![(0, sn, sm), (1, sn, v_sn1), (2, sn, sr)]);
        let concl = tp.eq_mp_rev(u_s, all_r);
        il.disch(&mut tp, hyp, concl)
    };

    // add_rel_ex: ∀m. ∃r. SW_ADD_REL m n r
    let add_rel_ex = {
        let vm = tp.arena_mut().mk_fvar(0, sn);
        let vr = tp.arena_mut().mk_fvar(2, sn);
        let z = mk_sw_zero(tp.arena_mut());
        let ar_mv = mk_app3(tp.arena_mut(), add_rel_c, vm, v_sn1, vr);
        let ex_body = mk_sw_exists(tp.arena_mut(), 2, sn, ar_mv);
        let pred_m = mk_lam(tp.arena_mut(), 0, sn, ex_body);
        // Base m = 0
        let base_th = {
            let ar_zv = mk_app3(tp.arena_mut(), add_rel_c, z, v_sn1, vr);
            let p_r = mk_lam(tp.arena_mut(), 2, sn, ar_zv);
            il.exists_intro(&mut tp, sn, p_r, v_sn1, add_rel_zero)
        };
        // Step: (∃r. ADD_REL k n r) -> (∃r. ADD_REL (S k) n r)
        let vk = tp.arena_mut().mk_fvar(10, sn);
        let sk = mk_sw_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred_m, vk);
        let a_pk = tp.assume(pk_app);
        let b_pk = tp.beta(pred_m, vk);
        let ex_k = tp.eq_mp(b_pk, a_pk);
        let ar_kr = mk_app3(tp.arena_mut(), add_rel_c, vk, v_sn1, vr);
        let a_kr = tp.assume(ar_kr);
        let ars_i = tp.inst_term(add_rel_suc, vec![(0, sn, vk), (1, sn, v_sn1), (2, sn, vr)]);
        let th_skr = il.mp(&mut tp, ars_i, a_kr);
        let ar_skv = mk_app3(tp.arena_mut(), add_rel_c, sk, v_sn1, vr);
        let p_sr = mk_lam(tp.arena_mut(), 2, sn, ar_skv);
        let sr = mk_sw_suc(tp.arena_mut(), vr);
        let ex_sk = il.exists_intro(&mut tp, sn, p_sr, sr, th_skr);
        let ex_sk_elim = il.exists_elim(&mut tp, ex_k, 2, sn, ex_sk);
        let b_psk = tp.beta(pred_m, sk);
        let psk_app = tp.eq_mp_rev(b_psk, ex_sk_elim);
        let step_imp = il.disch(&mut tp, pk_app, psk_app);
        let step_all = il.forall_intro(&mut tp, 10, sn, step_imp);
        do_nat_ind(&mut tp, pred_m, base_th, step_all)
    };

    // add_rel_inv: SW_IMP (SW_ADD_REL m n r) ((m = 0 -> r = n) ∧ (∀k'. m = S k' -> ∃y'. r = S y' ∧ SW_ADD_REL k' n y'))
    let add_rel_inv = {
        let vk = tp.arena_mut().mk_fvar(4, sn);
        let vy = tp.arena_mut().mk_fvar(5, sn);
        let vkp = tp.arena_mut().mk_fvar(6, sn);
        let vyp = tp.arena_mut().mk_fvar(7, sn);
        let z = mk_sw_zero(tp.arena_mut());

        let mk_inv_body = |a: &mut HolArena, k: TermId, y: TermId| -> TermId {
            let ar = mk_app3(a, add_rel_c, k, v_sn1, y);
            let k_eq_z = a.mk_eq_typed(sn, k, z);
            let y_eq_n = a.mk_eq_typed(sn, y, v_sn1);
            let p0 = mk_sw_imp(a, k_eq_z, y_eq_n);
            let syp = mk_sw_suc(a, vyp);
            let eq_sy = a.mk_eq_typed(sn, y, syp);
            let ar_kp = mk_app3(a, add_rel_c, vkp, v_sn1, vyp);
            let conj_y = mk_sw_and(a, eq_sy, ar_kp);
            let ex_y = mk_sw_exists(a, 7, sn, conj_y);
            let skp = mk_sw_suc(a, vkp);
            let k_eq_skp = a.mk_eq_typed(sn, k, skp);
            let imp_k = mk_sw_imp(a, k_eq_skp, ex_y);
            let p1 = mk_sw_forall(a, 6, sn, imp_k);
            let p01 = mk_sw_and(a, p0, p1);
            mk_sw_and(a, ar, p01)
        };
        let inv_rel = {
            let body = mk_inv_body(tp.arena_mut(), vk, vy);
            mk_lam_many(tp.arena_mut(), &[(4, sn), (5, sn)], body)
        };

        // Base: inv_rel 0 n
        let base_th = {
            let z_eq_z = tp.arena_mut().mk_eq_typed(sn, z, z);
            let r_n = tp.refl(v_sn1);
            let p0 = il.disch(&mut tp, z_eq_z, r_n);
            let skp = mk_sw_suc(tp.arena_mut(), vkp);
            let z_eq_skp = tp.arena_mut().mk_eq_typed(sn, z, skp);
            let a_zs = tp.assume(z_eq_skp);
            let skp_eq_z = tp.sym(a_zs);
            let neq_kp = tp.inst_term(sw_suc_neq_zero, vec![(0, sn, vkp)]);
            let th_f = il.not_elim(&mut tp, neq_kp, skp_eq_z);
            let ex_target = {
                let a = tp.arena_mut();
                let syp = mk_sw_suc(a, vyp);
                let eq_sy = a.mk_eq_typed(sn, v_sn1, syp);
                let ar_kp = mk_app3(a, add_rel_c, vkp, v_sn1, vyp);
                let conj_y = mk_sw_and(a, eq_sy, ar_kp);
                mk_sw_exists(a, 7, sn, conj_y)
            };
            let th_ex = il.false_elim(&mut tp, th_f, ex_target);
            let d_z = il.disch(&mut tp, z_eq_skp, th_ex);
            let p1 = il.forall_intro(&mut tp, 6, sn, d_z);
            let p01 = il.conj(&mut tp, p0, p1);
            let body = il.conj(&mut tp, add_rel_zero, p01);
            let b_zn = tp.beta_n(inv_rel, &[z, v_sn1]);
            tp.eq_mp_rev(b_zn, body)
        };

        // Step: ∀k y. inv_rel k y -> inv_rel (S k) (S y)
        let step_th = {
            let app_ky = mk_app2(tp.arena_mut(), inv_rel, vk, vy);
            let a_ky = tp.assume(app_ky);
            let b_ky = tp.beta_n(inv_rel, &[vk, vy]);
            let ky_body = tp.eq_mp(b_ky, a_ky);
            let ar_ky = il.conj_l(&mut tp, ky_body);
            let sk = mk_sw_suc(tp.arena_mut(), vk);
            let sy = mk_sw_suc(tp.arena_mut(), vy);
            let ars_i = tp.inst_term(add_rel_suc, vec![(0, sn, vk), (1, sn, v_sn1), (2, sn, vy)]);
            let ar_sky = il.mp(&mut tp, ars_i, ar_ky);

            // p0: S k = 0 -> S y = n (vacuous!)
            let sk_eq_z = tp.arena_mut().mk_eq_typed(sn, sk, z);
            let a_skz = tp.assume(sk_eq_z);
            let neq_k = tp.inst_term(sw_suc_neq_zero, vec![(0, sn, vk)]);
            let th_f = il.not_elim(&mut tp, neq_k, a_skz);
            let sy_eq_n = tp.arena_mut().mk_eq_typed(sn, sy, v_sn1);
            let th_syn = il.false_elim(&mut tp, th_f, sy_eq_n);
            let p0 = il.disch(&mut tp, sk_eq_z, th_syn);

            // p1: ∀k'. S k = S k' -> ∃y'. S y = S y' ∧ ADD_REL k' n y'
            let skp = mk_sw_suc(tp.arena_mut(), vkp);
            let sk_eq_skp = tp.arena_mut().mk_eq_typed(sn, sk, skp);
            let a_skskp = tp.assume(sk_eq_skp);
            let inj_i = tp.inst_term(sw_suc_inj, vec![(0, sn, vk), (1, sn, vkp)]);
            let k_eq_kp = il.mp(&mut tp, inj_i, a_skskp);
            let ar_kpy = {
                let v40 = tp.arena_mut().mk_fvar(40, sn);
                let tmpl = mk_app3(tp.arena_mut(), add_rel_c, v40, v_sn1, vy);
                tp.subst_thm(40, sn, tmpl, k_eq_kp, ar_ky)
            };
            let r_sy = tp.refl(sy);
            let w_conj = il.conj(&mut tp, r_sy, ar_kpy);
            let ex_pred = {
                let a = tp.arena_mut();
                let syp = mk_sw_suc(a, vyp);
                let eq_s = a.mk_eq_typed(sn, sy, syp);
                let ar_kp = mk_app3(a, add_rel_c, vkp, v_sn1, vyp);
                let c = mk_sw_and(a, eq_s, ar_kp);
                mk_lam(a, 7, sn, c)
            };
            let th_ex = il.exists_intro(&mut tp, sn, ex_pred, vy, w_conj);
            let d_sk = il.disch(&mut tp, sk_eq_skp, th_ex);
            let p1 = il.forall_intro(&mut tp, 6, sn, d_sk);

            let p01 = il.conj(&mut tp, p0, p1);
            let body = il.conj(&mut tp, ar_sky, p01);
            let b_sky = tp.beta_n(inv_rel, &[sk, sy]);
            let app_sky = tp.eq_mp_rev(b_sky, body);
            let d = il.disch(&mut tp, app_ky, app_sky);
            let all_y = il.forall_intro(&mut tp, 5, sn, d);
            il.forall_intro(&mut tp, 4, sn, all_y)
        };

        let hyp = mk_app3(tp.arena_mut(), add_rel_c, v_sn0, v_sn1, v_sn2);
        let a_h = tp.assume(hyp);
        let all_h = tp.eq_mp(add_rel_unfold, a_h);
        let i_rel = il.forall_elim(&mut tp, all_h, inv_rel);
        let t1 = il.mp(&mut tp, i_rel, base_th);
        let app_mr = il.mp(&mut tp, t1, step_th);
        let b_mr = tp.beta_n(inv_rel, &[v_sn0, v_sn2]);
        let full = tp.eq_mp(b_mr, app_mr);
        let inv_part = il.conj_r(&mut tp, full);
        il.disch(&mut tp, hyp, inv_part)
    };

    // add_rel_uniq: ∀m. ∀r1 r2. ADD_REL m n r1 -> ADD_REL m n r2 -> r1 = r2
    let add_rel_uniq = {
        let vm = tp.arena_mut().mk_fvar(0, sn);
        let vr1 = tp.arena_mut().mk_fvar(11, sn);
        let vr2 = tp.arena_mut().mk_fvar(12, sn);
        let z = mk_sw_zero(tp.arena_mut());
        let mk_u = |a: &mut HolArena, m: TermId| -> TermId {
            let h1 = mk_app3(a, add_rel_c, m, v_sn1, vr1);
            let h2 = mk_app3(a, add_rel_c, m, v_sn1, vr2);
            let eq = a.mk_eq_typed(sn, vr1, vr2);
            let i2 = mk_sw_imp(a, h2, eq);
            let i1 = mk_sw_imp(a, h1, i2);
            let all2 = mk_sw_forall(a, 12, sn, i1);
            mk_sw_forall(a, 11, sn, all2)
        };
        let pred_m = {
            let body = mk_u(tp.arena_mut(), vm);
            mk_lam(tp.arena_mut(), 0, sn, body)
        };
        // Base m = 0
        let base_th = {
            let h1 = mk_app3(tp.arena_mut(), add_rel_c, z, v_sn1, vr1);
            let h2 = mk_app3(tp.arena_mut(), add_rel_c, z, v_sn1, vr2);
            let a1 = tp.assume(h1);
            let a2 = tp.assume(h2);
            let inv1_i = tp.inst_term(add_rel_inv, vec![(0, sn, z), (1, sn, v_sn1), (2, sn, vr1)]);
            let inv1_m = il.mp(&mut tp, inv1_i, a1);
            let inv1 = il.conj_l(&mut tp, inv1_m);
            let inv2_i = tp.inst_term(add_rel_inv, vec![(0, sn, z), (1, sn, v_sn1), (2, sn, vr2)]);
            let inv2_m = il.mp(&mut tp, inv2_i, a2);
            let inv2 = il.conj_l(&mut tp, inv2_m);
            let rz = tp.refl(z);
            let e1 = il.mp(&mut tp, inv1, rz);
            let e2 = il.mp(&mut tp, inv2, rz);
            let e2_s = tp.sym(e2);
            let eq = tp.trans(e1, e2_s);
            let d = il.disch_many(&mut tp, &[h1, h2], eq);
            let all2 = il.forall_intro(&mut tp, 12, sn, d);
            il.forall_intro(&mut tp, 11, sn, all2)
        };
        // Step k -> S k
        let vk = tp.arena_mut().mk_fvar(10, sn);
        let sk = mk_sw_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred_m, vk);
        let a_pk = tp.assume(pk_app);
        let b_pk = tp.beta(pred_m, vk);
        let ih = tp.eq_mp(b_pk, a_pk);
        let h1 = mk_app3(tp.arena_mut(), add_rel_c, sk, v_sn1, vr1);
        let h2 = mk_app3(tp.arena_mut(), add_rel_c, sk, v_sn1, vr2);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let inv1_i = tp.inst_term(add_rel_inv, vec![(0, sn, sk), (1, sn, v_sn1), (2, sn, vr1)]);
        let inv1_m = il.mp(&mut tp, inv1_i, a1);
        let inv1_r = il.conj_r(&mut tp, inv1_m);
        let inv2_i = tp.inst_term(add_rel_inv, vec![(0, sn, sk), (1, sn, v_sn1), (2, sn, vr2)]);
        let inv2_m = il.mp(&mut tp, inv2_i, a2);
        let inv2_r = il.conj_r(&mut tp, inv2_m);
        let r_sk = tp.refl(sk);
        let inv1_k = il.forall_elim(&mut tp, inv1_r, vk);
        let ex1 = il.mp(&mut tp, inv1_k, r_sk);
        let inv2_k = il.forall_elim(&mut tp, inv2_r, vk);
        let ex2 = il.mp(&mut tp, inv2_k, r_sk);
        let vy1 = tp.arena_mut().mk_fvar(13, sn);
        let vy2 = tp.arena_mut().mk_fvar(14, sn);
        let sy1 = mk_sw_suc(tp.arena_mut(), vy1);
        let eq_r1_tm = tp.arena_mut().mk_eq_typed(sn, vr1, sy1);
        let ar1_tm = mk_app3(tp.arena_mut(), add_rel_c, vk, v_sn1, vy1);
        let c1 = mk_sw_and(tp.arena_mut(), eq_r1_tm, ar1_tm);
        let sy2 = mk_sw_suc(tp.arena_mut(), vy2);
        let eq_r2_tm = tp.arena_mut().mk_eq_typed(sn, vr2, sy2);
        let ar2_tm = mk_app3(tp.arena_mut(), add_rel_c, vk, v_sn1, vy2);
        let c2 = mk_sw_and(tp.arena_mut(), eq_r2_tm, ar2_tm);
        let ac1 = tp.assume(c1);
        let ac2 = tp.assume(c2);
        let eq_r1 = il.conj_l(&mut tp, ac1);
        let ar1 = il.conj_r(&mut tp, ac1);
        let eq_r2 = il.conj_l(&mut tp, ac2);
        let ar2 = il.conj_r(&mut tp, ac2);
        let ih1 = il.forall_elim(&mut tp, ih, vy1);
        let ih2 = il.forall_elim(&mut tp, ih1, vy2);
        let ih3 = il.mp(&mut tp, ih2, ar1);
        let y_eq = il.mp(&mut tp, ih3, ar2);
        let suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
        let sy_eq = tp.app_eq(suc_c, y_eq);
        let eq_r2_s = tp.sym(eq_r2);
        let r_eq = tp.trans_chain(&[eq_r1, sy_eq, eq_r2_s]);
        let e_inner = il.exists_elim(&mut tp, ex2, 14, sn, r_eq);
        let e_outer = il.exists_elim(&mut tp, ex1, 13, sn, e_inner);
        let d_step = il.disch_many(&mut tp, &[h1, h2], e_outer);
        let all_step_inner = il.forall_intro(&mut tp, 12, sn, d_step);
        let all_step = il.forall_intro(&mut tp, 11, sn, all_step_inner);
        let b_psk = tp.beta(pred_m, sk);
        let psk_app = tp.eq_mp_rev(b_psk, all_step);
        let d_pk = il.disch(&mut tp, pk_app, psk_app);
        let step_all = il.forall_intro(&mut tp, 10, sn, d_pk);
        do_nat_ind(&mut tp, pred_m, base_th, step_all)
    };

    // SW_ADD := \m n. CHOICE (\r. SW_ADD_REL m n r)
    let sw_add_rhs = {
        let a = tp.arena_mut();
        let ar_body = mk_app3(a, add_rel_c, v_sn0, v_sn1, v_sn2);
        let pred = mk_lam(a, 2, sn, ar_body);
        let ch = a.mk_const(CONST_CHOICE, vec![sn]);
        let body = a.mk_app(ch, pred);
        mk_lam_many(a, &[(0, sn), (1, sn)], body)
    };
    let sw_add_def = tp.def_const(C_SW_ADD, 0, sw_add_rhs);
    let sw_add_unfold = tp.unfold_const_app(sw_add_def, &[v_sn0, v_sn1]);

    // add_rel_add: SW_ADD_REL m n (SW_ADD m n)
    let add_rel_add = {
        let ex_m = il.forall_elim(&mut tp, add_rel_ex, v_sn0);
        let ar_mr = mk_app3(tp.arena_mut(), add_rel_c, v_sn0, v_sn1, v_sn2);
        let pred = mk_lam(tp.arena_mut(), 2, sn, ar_mr);
        let a_mr = tp.assume(ar_mr);
        let b_r = tp.beta(pred, v_sn2);
        let pr = tp.eq_mp_rev(b_r, a_mr);
        let ci = il.choice_inst(&mut tp, sn, pred, v_sn2);
        let p_ch = il.mp(&mut tp, ci, pr);
        let add_mn = mk_sw_add(tp.arena_mut(), v_sn0, v_sn1);
        let u_s = tp.sym(sw_add_unfold);
        let eq_p = tp.app_eq(pred, u_s);
        let p_add = tp.eq_mp(eq_p, p_ch);
        let b_add = tp.beta(pred, add_mn);
        let ar_add = tp.eq_mp(b_add, p_add);
        il.exists_elim(&mut tp, ex_m, 2, sn, ar_add)
    };

    // Derive `SW_ADD m n = r` from `SW_ADD_REL m n r`
    let add_eq_of_rel = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId, r: TermId, th_rel: Step| -> Step {
        let add_mn = mk_sw_add(tp.arena_mut(), m, n);
        let rel_add = tp.inst_term(add_rel_add, vec![(0, sn, m), (1, sn, n)]);
        let uniq_n = tp.inst_term(add_rel_uniq, vec![(1, sn, n)]);
        let u1 = il.forall_elim(tp, uniq_n, m);
        let u2 = il.forall_elim(tp, u1, add_mn);
        let u3 = il.forall_elim(tp, u2, r);
        let u4 = il.mp(tp, u3, rel_add);
        il.mp(tp, u4, th_rel)
    };

    // sw_add_zero_l: SW_ADD 0 n = n
    let sw_add_zero_l = {
        let z = mk_sw_zero(tp.arena_mut());
        add_eq_of_rel(&mut tp, z, v_sn1, v_sn1, add_rel_zero)
    };

    // sw_add_suc_l: SW_ADD (S m) n = S (SW_ADD m n)
    let sw_add_suc_l = {
        let add_mn = mk_sw_add(tp.arena_mut(), v_sn0, v_sn1);
        let ars = tp.inst_term(add_rel_suc, vec![(0, sn, v_sn0), (1, sn, v_sn1), (2, sn, add_mn)]);
        let rel_s = il.mp(&mut tp, ars, add_rel_add);
        let sm = mk_sw_suc(tp.arena_mut(), v_sn0);
        let sadd = mk_sw_suc(tp.arena_mut(), add_mn);
        add_eq_of_rel(&mut tp, sm, v_sn1, sadd, rel_s)
    };

    // sw_add_zero_r: SW_ADD m 0 = m
    let sw_add_zero_r = {
        let z = mk_sw_zero(tp.arena_mut());
        let pred = {
            let a = tp.arena_mut();
            let lhs = mk_sw_add(a, v_sn0, z);
            let eq = a.mk_eq_typed(sn, lhs, v_sn0);
            mk_lam(a, 0, sn, eq)
        };
        let base = tp.inst_term(sw_add_zero_l, vec![(1, sn, z)]);
        let vk = tp.arena_mut().mk_fvar(10, sn);
        let sk = mk_sw_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk_app);
        let b_pk = tp.beta(pred, vk);
        let ih = tp.eq_mp(b_pk, a_pk);
        let sl = tp.inst_term(sw_add_suc_l, vec![(0, sn, vk), (1, sn, z)]);
        let suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
        let s_ih = tp.app_eq(suc_c, ih);
        let res = tp.trans(sl, s_ih);
        let b_psk = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(b_psk, res);
        let d_pk = il.disch(&mut tp, pk_app, psk);
        let step = il.forall_intro(&mut tp, 10, sn, d_pk);
        let all = do_nat_ind(&mut tp, pred, base, step);
        il.forall_elim(&mut tp, all, v_sn0)
    };

    // sw_add_suc_r: SW_ADD m (S n) = S (SW_ADD m n)
    let sw_add_suc_r = {
        let s_n = mk_sw_suc(tp.arena_mut(), v_sn1);
        let pred = {
            let a = tp.arena_mut();
            let lhs = mk_sw_add(a, v_sn0, s_n);
            let add_01 = mk_sw_add(a, v_sn0, v_sn1);
            let rhs = mk_sw_suc(a, add_01);
            let eq = a.mk_eq_typed(sn, lhs, rhs);
            mk_lam(a, 0, sn, eq)
        };
        let base = {
            let l = tp.inst_term(sw_add_zero_l, vec![(1, sn, s_n)]);
            let suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
            let r = tp.app_eq(suc_c, sw_add_zero_l);
            let r_s = tp.sym(r);
            tp.trans(l, r_s)
        };
        let vk = tp.arena_mut().mk_fvar(10, sn);
        let sk = mk_sw_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk_app);
        let b_pk = tp.beta(pred, vk);
        let ih = tp.eq_mp(b_pk, a_pk);
        let suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
        let t1 = tp.inst_term(sw_add_suc_l, vec![(0, sn, vk), (1, sn, s_n)]);
        let t2 = tp.app_eq(suc_c, ih);
        let sl_k = tp.inst_term(sw_add_suc_l, vec![(0, sn, vk), (1, sn, v_sn1)]);
        let s_sl_k = tp.app_eq(suc_c, sl_k);
        let t3 = tp.sym(s_sl_k);
        let res = tp.trans_chain(&[t1, t2, t3]);
        let b_psk = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(b_psk, res);
        let d_pk = il.disch(&mut tp, pk_app, psk);
        let step = il.forall_intro(&mut tp, 10, sn, d_pk);
        let all = do_nat_ind(&mut tp, pred, base, step);
        il.forall_elim(&mut tp, all, v_sn0)
    };

    // sw_add_comm: SW_ADD m n = SW_ADD n m
    let sw_add_comm = {
        let pred = {
            let a = tp.arena_mut();
            let lhs = mk_sw_add(a, v_sn0, v_sn1);
            let rhs = mk_sw_add(a, v_sn1, v_sn0);
            let eq = a.mk_eq_typed(sn, lhs, rhs);
            mk_lam(a, 0, sn, eq)
        };
        let base = {
            let zr = tp.inst_term(sw_add_zero_r, vec![(0, sn, v_sn1)]);
            let r_s = tp.sym(zr);
            tp.trans(sw_add_zero_l, r_s)
        };
        let vk = tp.arena_mut().mk_fvar(10, sn);
        let sk = mk_sw_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk_app);
        let b_pk = tp.beta(pred, vk);
        let ih = tp.eq_mp(b_pk, a_pk);
        let suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
        let t1 = tp.inst_term(sw_add_suc_l, vec![(0, sn, vk), (1, sn, v_sn1)]);
        let t2 = tp.app_eq(suc_c, ih);
        let sr_nk = tp.inst_term(sw_add_suc_r, vec![(0, sn, v_sn1), (1, sn, vk)]);
        let t3 = tp.sym(sr_nk);
        let res = tp.trans_chain(&[t1, t2, t3]);
        let b_psk = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(b_psk, res);
        let d_pk = il.disch(&mut tp, pk_app, psk);
        let step = il.forall_intro(&mut tp, 10, sn, d_pk);
        let all = do_nat_ind(&mut tp, pred, base, step);
        il.forall_elim(&mut tp, all, v_sn0)
    };

    // sw_add_assoc: SW_ADD (SW_ADD m n) d = SW_ADD m (SW_ADD n d)
    let sw_add_assoc = {
        let pred = {
            let a = tp.arena_mut();
            let a01 = mk_sw_add(a, v_sn0, v_sn1);
            let lhs = mk_sw_add(a, a01, v_sn2);
            let a12 = mk_sw_add(a, v_sn1, v_sn2);
            let rhs = mk_sw_add(a, v_sn0, a12);
            let eq = a.mk_eq_typed(sn, lhs, rhs);
            mk_lam(a, 0, sn, eq)
        };
        let base = {
            let add_c = tp.arena_mut().mk_const0(C_SW_ADD);
            let r2 = tp.refl(v_sn2);
            let l1 = tp.app2_eq(add_c, sw_add_zero_l, r2);
            let a12 = mk_sw_add(tp.arena_mut(), v_sn1, v_sn2);
            let z_a12 = tp.inst_term(sw_add_zero_l, vec![(1, sn, a12)]);
            let r1 = tp.sym(z_a12);
            tp.trans(l1, r1)
        };
        let vk = tp.arena_mut().mk_fvar(10, sn);
        let sk = mk_sw_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk_app);
        let b_pk = tp.beta(pred, vk);
        let ih = tp.eq_mp(b_pk, a_pk);
        let add_c = tp.arena_mut().mk_const0(C_SW_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
        let add_kn = mk_sw_add(tp.arena_mut(), vk, v_sn1);
        let sl_kn = tp.inst_term(sw_add_suc_l, vec![(0, sn, vk), (1, sn, v_sn1)]);
        let r2 = tp.refl(v_sn2);
        let t1 = tp.app2_eq(add_c, sl_kn, r2);
        let t2 = tp.inst_term(sw_add_suc_l, vec![(0, sn, add_kn), (1, sn, v_sn2)]);
        let t3 = tp.app_eq(suc_c, ih);
        let a12 = mk_sw_add(tp.arena_mut(), v_sn1, v_sn2);
        let sl_k_a12 = tp.inst_term(sw_add_suc_l, vec![(0, sn, vk), (1, sn, a12)]);
        let t4 = tp.sym(sl_k_a12);
        let res = tp.trans_chain(&[t1, t2, t3, t4]);
        let b_psk = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(b_psk, res);
        let d_pk = il.disch(&mut tp, pk_app, psk);
        let step = il.forall_intro(&mut tp, 10, sn, d_pk);
        let all = do_nat_ind(&mut tp, pred, base, step);
        il.forall_elim(&mut tp, all, v_sn0)
    };

    // ---- 3. SW_BIT0, SW_BIT1 & Binary Arithmetic Rules ----
    let sw_bit0_rhs = {
        let a = tp.arena_mut();
        let mm = mk_sw_add(a, v_sn0, v_sn0);
        mk_lam(a, 0, sn, mm)
    };
    let sw_bit0_def = tp.def_const(C_SW_BIT0, 0, sw_bit0_rhs);
    let sw_bit0_unfold = tp.unfold_const_app(sw_bit0_def, &[v_sn0]);

    let sw_bit1_rhs = {
        let a = tp.arena_mut();
        let mm = mk_sw_add(a, v_sn0, v_sn0);
        let smm = mk_sw_suc(a, mm);
        mk_lam(a, 0, sn, smm)
    };
    let sw_bit1_def = tp.def_const(C_SW_BIT1, 0, sw_bit1_rhs);
    let sw_bit1_unfold = tp.unfold_const_app(sw_bit1_def, &[v_sn0]);

    let suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
    let add_c = tp.arena_mut().mk_const0(C_SW_ADD);
    let z = mk_sw_zero(tp.arena_mut());

    // suc_zero: S 0 = BIT1 0
    let sw_suc_zero = {
        let b1_z = tp.inst_term(sw_bit1_unfold, vec![(0, sn, z)]);
        let z_plus_z = tp.inst_term(sw_add_zero_l, vec![(1, sn, z)]);
        let s_zz = tp.app_eq(suc_c, z_plus_z);
        let t = tp.trans(b1_z, s_zz);
        tp.sym(t)
    };

    // suc_bit0: S (BIT0 m) = BIT1 m
    let sw_suc_bit0 = {
        let s_b0 = tp.app_eq(suc_c, sw_bit0_unfold);
        let b1_s = tp.sym(sw_bit1_unfold);
        tp.trans(s_b0, b1_s)
    };

    // suc_bit1: S (BIT1 m) = BIT0 (S m)
    let sw_suc_bit1 = {
        let sm = mk_sw_suc(tp.arena_mut(), v_sn0);
        let t1 = tp.app_eq(suc_c, sw_bit1_unfold);
        // S (S (m + m)) = S (m + S m) = S m + S m = BIT0 (S m)
        let sr_mm = tp.inst_term(sw_add_suc_r, vec![(0, sn, v_sn0), (1, sn, v_sn0)]);
        let s_sr_mm = tp.app_eq(suc_c, sr_mm);
        let t2 = tp.sym(s_sr_mm);
        let sl_m_sm = tp.inst_term(sw_add_suc_l, vec![(0, sn, v_sn0), (1, sn, sm)]);
        let t3 = tp.sym(sl_m_sm);
        let b0_sm = tp.inst_term(sw_bit0_unfold, vec![(0, sn, sm)]);
        let t4 = tp.sym(b0_sm);
        tp.trans_chain(&[t1, t2, t3, t4])
    };

    // add_b0_b0: (m + m) + (n + n) = (m + n) + (m + n)
    let sw_add_b0_b0 = {
        let b0_m = sw_bit0_unfold;
        let b0_n = tp.inst_term(sw_bit0_unfold, vec![(0, sn, v_sn1)]);
        let t1 = tp.app2_eq(add_c, b0_m, b0_n);
        let nn = mk_sw_add(tp.arena_mut(), v_sn1, v_sn1);
        let mn = mk_sw_add(tp.arena_mut(), v_sn0, v_sn1);
        let t2 = tp.inst_term(sw_add_assoc, vec![(0, sn, v_sn0), (1, sn, v_sn0), (2, sn, nn)]);
        let ass_mnn = tp.inst_term(sw_add_assoc, vec![(0, sn, v_sn0), (1, sn, v_sn1), (2, sn, v_sn1)]);
        let i1 = tp.sym(ass_mnn);
        let i2 = tp.inst_term(sw_add_comm, vec![(0, sn, mn), (1, sn, v_sn1)]);
        let i12 = tp.trans(i1, i2);
        let r0 = tp.refl(v_sn0);
        let t3 = tp.app2_eq(add_c, r0, i12);
        let ass_mn_mn = tp.inst_term(sw_add_assoc, vec![(0, sn, v_sn0), (1, sn, v_sn1), (2, sn, mn)]);
        let t4 = tp.sym(ass_mn_mn);
        let b0_mn = tp.inst_term(sw_bit0_unfold, vec![(0, sn, mn)]);
        let t5 = tp.sym(b0_mn);
        tp.trans_chain(&[t1, t2, t3, t4, t5])
    };

    // add_b0_b1: BIT0 m + BIT1 n = BIT1 (m + n)
    let sw_add_b0_b1 = {
        let b0_m = mk_sw_bit0(tp.arena_mut(), v_sn0);
        let b0_n = mk_sw_bit0(tp.arena_mut(), v_sn1);
        let sb0_n_raw = tp.inst_term(sw_suc_bit0, vec![(0, sn, v_sn1)]);
        let sb0_n = tp.sym(sb0_n_raw);
        let r_b0m = tp.refl(b0_m);
        let t1 = tp.app2_eq(add_c, r_b0m, sb0_n);
        let t2 = tp.inst_term(sw_add_suc_r, vec![(0, sn, b0_m), (1, sn, b0_n)]);
        let t3 = tp.app_eq(suc_c, sw_add_b0_b0);
        let mn = mk_sw_add(tp.arena_mut(), v_sn0, v_sn1);
        let t4 = tp.inst_term(sw_suc_bit0, vec![(0, sn, mn)]);
        tp.trans_chain(&[t1, t2, t3, t4])
    };

    // add_b1_b0: BIT1 m + BIT0 n = BIT1 (m + n)
    let sw_add_b1_b0 = {
        let b0_m = mk_sw_bit0(tp.arena_mut(), v_sn0);
        let b0_n = mk_sw_bit0(tp.arena_mut(), v_sn1);
        let sb0_m = tp.sym(sw_suc_bit0);
        let r_b0n = tp.refl(b0_n);
        let t1 = tp.app2_eq(add_c, sb0_m, r_b0n);
        let t2 = tp.inst_term(sw_add_suc_l, vec![(0, sn, b0_m), (1, sn, b0_n)]);
        let t3 = tp.app_eq(suc_c, sw_add_b0_b0);
        let mn = mk_sw_add(tp.arena_mut(), v_sn0, v_sn1);
        let t4 = tp.inst_term(sw_suc_bit0, vec![(0, sn, mn)]);
        tp.trans_chain(&[t1, t2, t3, t4])
    };

    // add_b1_b1: BIT1 m + BIT1 n = BIT0 (S (m + n))
    let sw_add_b1_b1 = {
        let b0_m = mk_sw_bit0(tp.arena_mut(), v_sn0);
        let b1_n = mk_sw_bit1(tp.arena_mut(), v_sn1);
        let sb0_m = tp.sym(sw_suc_bit0);
        let r_b1n = tp.refl(b1_n);
        let t1 = tp.app2_eq(add_c, sb0_m, r_b1n);
        let t2 = tp.inst_term(sw_add_suc_l, vec![(0, sn, b0_m), (1, sn, b1_n)]);
        let t3 = tp.app_eq(suc_c, sw_add_b0_b1);
        let mn = mk_sw_add(tp.arena_mut(), v_sn0, v_sn1);
        let t4 = tp.inst_term(sw_suc_bit1, vec![(0, sn, mn)]);
        tp.trans_chain(&[t1, t2, t3, t4])
    };

    // ---- 4. SW_LE, SW_LT, Transitivity & C_SWITCH_GATE_CLAIM ----
    let sw_le_rhs = {
        let a = tp.arena_mut();
        let add02 = mk_sw_add(a, v_sn0, v_sn2);
        let eq02 = a.mk_eq_typed(sn, add02, v_sn1);
        let body = mk_sw_exists(a, 2, sn, eq02);
        mk_lam_many(a, &[(0, sn), (1, sn)], body)
    };
    let sw_le_def = tp.def_const(C_SW_LE, 0, sw_le_rhs);
    let sw_le_unfold = tp.unfold_const_app(sw_le_def, &[v_sn0, v_sn1]);

    let sw_lt_rhs = {
        let a = tp.arena_mut();
        let s0 = mk_sw_suc(a, v_sn0);
        let body = mk_sw_le(a, s0, v_sn1);
        mk_lam_many(a, &[(0, sn), (1, sn)], body)
    };
    let sw_lt_def = tp.def_const(C_SW_LT, 0, sw_lt_rhs);
    let sw_lt_unfold = tp.unfold_const_app(sw_lt_def, &[v_sn0, v_sn1]);

    // le_from_add: (m + d = n) -> SW_LE m n
    let sw_le_from_add = {
        let add02 = mk_sw_add(tp.arena_mut(), v_sn0, v_sn2);
        let hyp = tp.arena_mut().mk_eq_typed(sn, add02, v_sn1);
        let a_h = tp.assume(hyp);
        let pred = mk_lam(tp.arena_mut(), 2, sn, hyp);
        let ex = il.exists_intro(&mut tp, sn, pred, v_sn2, a_h);
        let le = tp.eq_mp_rev(sw_le_unfold, ex);
        il.disch(&mut tp, hyp, le)
    };

    // lt_from_add_suc: (m + S d = n) -> SW_LT m n
    let sw_lt_from_add_suc = {
        let sd = mk_sw_suc(tp.arena_mut(), v_sn2);
        let sm = mk_sw_suc(tp.arena_mut(), v_sn0);
        let add_m_sd = mk_sw_add(tp.arena_mut(), v_sn0, sd);
        let hyp = tp.arena_mut().mk_eq_typed(sn, add_m_sd, v_sn1);
        let a_h = tp.assume(hyp);
        // S m + d = S (m + d) = m + S d = n
        let e1 = tp.inst_term(sw_add_suc_l, vec![(0, sn, v_sn0), (1, sn, v_sn2)]);
        let sr = tp.inst_term(sw_add_suc_r, vec![(0, sn, v_sn0), (1, sn, v_sn2)]);
        let e2 = tp.sym(sr);
        let smd_eq_n = tp.trans_chain(&[e1, e2, a_h]);
        let le_i = tp.inst_term(sw_le_from_add, vec![(0, sn, sm), (1, sn, v_sn1), (2, sn, v_sn2)]);
        let th_le = il.mp(&mut tp, le_i, smd_eq_n);
        let th_lt = tp.eq_mp_rev(sw_lt_unfold, th_le);
        il.disch(&mut tp, hyp, th_lt)
    };

    // le_lt_trans: SW_LE a b -> SW_LT b c -> SW_LT a c
    let sw_le_lt_trans = {
        let va = tp.arena_mut().mk_fvar(0, sn);
        let vb = tp.arena_mut().mk_fvar(1, sn);
        let vc = tp.arena_mut().mk_fvar(2, sn);
        let h_ab = mk_sw_le(tp.arena_mut(), va, vb);
        let h_bc = mk_sw_lt(tp.arena_mut(), vb, vc);
        let a_ab = tp.assume(h_ab);
        let a_bc = tp.assume(h_bc);
        let le_u_ab = tp.inst_term(sw_le_unfold, vec![(0, sn, va), (1, sn, vb)]);
        let ex_ab = tp.eq_mp(le_u_ab, a_ab);
        let lt_u_bc = tp.inst_term(sw_lt_unfold, vec![(0, sn, vb), (1, sn, vc)]);
        let le_sbc = tp.eq_mp(lt_u_bc, a_bc);
        let sb = mk_sw_suc(tp.arena_mut(), vb);
        let le_u_sbc = tp.inst_term(sw_le_unfold, vec![(0, sn, sb), (1, sn, vc)]);
        let ex_bc = tp.eq_mp(le_u_sbc, le_sbc);
        let vd1 = tp.arena_mut().mk_fvar(20, sn);
        let vd2 = tp.arena_mut().mk_fvar(21, sn);
        let add_a_d1 = mk_sw_add(tp.arena_mut(), va, vd1);
        let eq1_tm = tp.arena_mut().mk_eq_typed(sn, add_a_d1, vb);
        let add_sb_d2 = mk_sw_add(tp.arena_mut(), sb, vd2);
        let eq2_tm = tp.arena_mut().mk_eq_typed(sn, add_sb_d2, vc);
        let a_eq1 = tp.assume(eq1_tm);
        let a_eq2 = tp.assume(eq2_tm);
        let sa = mk_sw_suc(tp.arena_mut(), va);
        let d12 = mk_sw_add(tp.arena_mut(), vd1, vd2);
        let ass = tp.inst_term(sw_add_assoc, vec![(0, sn, sa), (1, sn, vd1), (2, sn, vd2)]);
        let t1 = tp.sym(ass);
        let sl_a = tp.inst_term(sw_add_suc_l, vec![(0, sn, va), (1, sn, vd1)]);
        let r_d2 = tp.refl(vd2);
        let t2 = tp.app2_eq(add_c, sl_a, r_d2);
        let s_eq1 = tp.app_eq(suc_c, a_eq1);
        let t3 = tp.app2_eq(add_c, s_eq1, r_d2);
        let full = tp.trans_chain(&[t1, t2, t3, a_eq2]);
        let le_i = tp.inst_term(sw_le_from_add, vec![(0, sn, sa), (1, sn, vc), (2, sn, d12)]);
        let th_le = il.mp(&mut tp, le_i, full);
        let lt_u_ac = tp.inst_term(sw_lt_unfold, vec![(0, sn, va), (1, sn, vc)]);
        let th_lt = tp.eq_mp_rev(lt_u_ac, th_le);
        let e2 = il.exists_elim(&mut tp, ex_bc, 21, sn, th_lt);
        let e1 = il.exists_elim(&mut tp, ex_ab, 20, sn, e2);
        il.disch_many(&mut tp, &[h_ab, h_bc], e1)
    };

    // lt_le_trans: SW_LT a b -> SW_LE b c -> SW_LT a c
    let sw_lt_le_trans = {
        let va = tp.arena_mut().mk_fvar(0, sn);
        let vb = tp.arena_mut().mk_fvar(1, sn);
        let vc = tp.arena_mut().mk_fvar(2, sn);
        let h_ab = mk_sw_lt(tp.arena_mut(), va, vb);
        let h_bc = mk_sw_le(tp.arena_mut(), vb, vc);
        let a_ab = tp.assume(h_ab);
        let a_bc = tp.assume(h_bc);
        let lt_u_ab = tp.inst_term(sw_lt_unfold, vec![(0, sn, va), (1, sn, vb)]);
        let le_sab = tp.eq_mp(lt_u_ab, a_ab);
        let sa = mk_sw_suc(tp.arena_mut(), va);
        let le_u_sab = tp.inst_term(sw_le_unfold, vec![(0, sn, sa), (1, sn, vb)]);
        let ex_ab = tp.eq_mp(le_u_sab, le_sab);
        let le_u_bc = tp.inst_term(sw_le_unfold, vec![(0, sn, vb), (1, sn, vc)]);
        let ex_bc = tp.eq_mp(le_u_bc, a_bc);
        let vd1 = tp.arena_mut().mk_fvar(20, sn);
        let vd2 = tp.arena_mut().mk_fvar(21, sn);
        let add_sa_d1 = mk_sw_add(tp.arena_mut(), sa, vd1);
        let eq1_tm = tp.arena_mut().mk_eq_typed(sn, add_sa_d1, vb);
        let add_b_d2 = mk_sw_add(tp.arena_mut(), vb, vd2);
        let eq2_tm = tp.arena_mut().mk_eq_typed(sn, add_b_d2, vc);
        let a_eq1 = tp.assume(eq1_tm);
        let a_eq2 = tp.assume(eq2_tm);
        let d12 = mk_sw_add(tp.arena_mut(), vd1, vd2);
        let ass = tp.inst_term(sw_add_assoc, vec![(0, sn, sa), (1, sn, vd1), (2, sn, vd2)]);
        let t1 = tp.sym(ass);
        let r_d2 = tp.refl(vd2);
        let t2 = tp.app2_eq(add_c, a_eq1, r_d2);
        let full = tp.trans_chain(&[t1, t2, a_eq2]);
        let le_i = tp.inst_term(sw_le_from_add, vec![(0, sn, sa), (1, sn, vc), (2, sn, d12)]);
        let th_le = il.mp(&mut tp, le_i, full);
        let lt_u_ac = tp.inst_term(sw_lt_unfold, vec![(0, sn, va), (1, sn, vc)]);
        let th_lt = tp.eq_mp_rev(lt_u_ac, th_le);
        let e2 = il.exists_elim(&mut tp, ex_bc, 21, sn, th_lt);
        let e1 = il.exists_elim(&mut tp, ex_ab, 20, sn, e2);
        il.disch_many(&mut tp, &[h_ab, h_bc], e1)
    };

    // C_SWITCH_GATE_CLAIM
    let claim_rhs = mk_switch_gate_claim_rhs(tp.arena_mut());
    let claim_def_rhs_hash = hash_thm_concl(tp.arena(), claim_rhs)?;
    let claim_def = tp.def_const(C_SWITCH_GATE_CLAIM, 0, claim_rhs);

    let th = tp.arena().ty_hash();
    let sw_switch_gate_intro = {
        let v_snap = tp.arena_mut().mk_fvar(0, th);
        let v_pmod = tp.arena_mut().mk_fvar(1, th);
        let v_ppol = tp.arena_mut().mk_fvar(2, th);
        let v_cmod = tp.arena_mut().mk_fvar(3, th);
        let v_patch = tp.arena_mut().mk_fvar(4, th);
        let v_cert = tp.arena_mut().mk_fvar(5, th);
        let v_cur = tp.arena_mut().mk_fvar(6, sn);
        let v_hor = tp.arena_mut().mk_fvar(7, sn);
        let v_chk = tp.arena_mut().mk_fvar(8, sn);
        let v_app = tp.arena_mut().mk_fvar(9, sn);
        let v_cs = tp.arena_mut().mk_fvar(10, sn);
        let v_ilb = tp.arena_mut().mk_fvar(11, sn);
        let v_cub = tp.arena_mut().mk_fvar(12, sn);
        let v_iv = tp.arena_mut().mk_fvar(13, sn);
        let v_cv = tp.arena_mut().mk_fvar(14, sn);
        let v_mig = tp.arena_mut().mk_fvar(15, b);
        let v_su = tp.arena_mut().mk_fvar(16, b);

        let args = [
            v_snap, v_pmod, v_ppol, v_cmod, v_patch, v_cert, v_cur, v_hor, v_chk, v_app, v_cs,
            v_ilb, v_cub, v_iv, v_cv, v_mig, v_su,
        ];
        let claim_unfold = tp.unfold_const_app(claim_def, &args);

        let ct = mk_sw_true(tp.arena_mut());
        let h1 = tp.arena_mut().mk_eq_typed(b, v_mig, ct);
        let h2 = mk_sw_lt(tp.arena_mut(), z, v_chk);
        let chk_app = mk_sw_add(tp.arena_mut(), v_chk, v_app);
        let h3 = mk_sw_le(tp.arena_mut(), chk_app, v_hor);
        let h4 = mk_sw_le(tp.arena_mut(), v_cv, v_cub);
        let h5 = mk_sw_lt(tp.arena_mut(), v_cub, v_ilb);
        let h6 = mk_sw_le(tp.arena_mut(), v_ilb, v_iv);

        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let a4 = tp.assume(h4);
        let a5 = tp.assume(h5);
        let a6 = tp.assume(h6);

        let lt_cv_ilb = {
            let tr = tp.inst_term(sw_le_lt_trans, vec![(0, sn, v_cv), (1, sn, v_cub), (2, sn, v_ilb)]);
            let tr1 = il.mp(&mut tp, tr, a4);
            il.mp(&mut tp, tr1, a5)
        };
        let lt_cv_iv = {
            let tr = tp.inst_term(sw_lt_le_trans, vec![(0, sn, v_cv), (1, sn, v_ilb), (2, sn, v_iv)]);
            let tr1 = il.mp(&mut tp, tr, lt_cv_ilb);
            il.mp(&mut tp, tr1, a6)
        };

        let r_snap = tp.refl(v_snap);
        let r_pmod = tp.refl(v_pmod);
        let r_ppol = tp.refl(v_ppol);
        let r_cmod = tp.refl(v_cmod);
        let r_patch = tp.refl(v_patch);
        let r_cert = tp.refl(v_cert);
        let r_cur = tp.refl(v_cur);
        let r_cs = tp.refl(v_cs);
        let r_su = tp.refl(v_su);

        let body_conj = il.conj_many(
            &mut tp,
            &[
                a1, a2, a3, a4, a5, a6, lt_cv_iv, r_snap, r_pmod, r_ppol, r_cmod, r_patch, r_cert,
                r_cur, r_cs, r_su,
            ],
        );
        let claim_th = tp.eq_mp_rev(claim_unfold, body_conj);
        il.disch_many(&mut tp, &[h1, h2, h3, h4, h5, h6], claim_th)
    };

    // Final 20-way bundle theorem!
    let prim_conj = |tp: &mut TheoryProof<'_>, th_p: Step, th_q: Step| -> Step {
        let pt = tp.arena_mut().mk_true();
        let r_pt = {
            let (_, l, _) = tp.arena().dest_eq(pt).expect("prim true");
            tp.refl(l)
        };
        let p_eq_t = tp.deduct(th_p, r_pt);
        let q_eq_t = tp.deduct(th_q, r_pt);
        let bb = tp.arena_mut().ty_fun(b, b);
        let fty = tp.arena_mut().ty_fun(b, bb);
        let vf = tp.arena_mut().mk_fvar(90, fty);
        let fpq_eq = tp.app2_eq(vf, p_eq_t, q_eq_t);
        tp.abs(90, fty, fpq_eq)
    };

    let rest_steps = [
        il.and_tt,
        sw_suc_zero,
        sw_suc_bit0,
        sw_suc_bit1,
        sw_add_zero_l,
        sw_add_zero_r,
        sw_add_b0_b0,
        sw_add_b0_b1,
        sw_add_b1_b0,
        sw_add_b1_b1,
        sw_le_from_add,
        sw_lt_from_add_suc,
        sw_switch_gate_intro,
        sw_nat_induction,
        sw_suc_neq_zero,
        sw_suc_inj,
        sw_add_suc_l,
    ];
    let rest_bundle = il.conj_many(&mut tp, &rest_steps);
    let b3 = prim_conj(&mut tp, il.imp_true, rest_bundle);
    let b2 = prim_conj(&mut tp, il.and_elim_r, b3);
    let b1 = prim_conj(&mut tp, il.and_elim_l, b2);
    let final_bundle = prim_conj(&mut tp, il.truth, b1);

    let expected_bundle = build_sw_bundle_term(tp.arena_mut());
    debug_assert_eq!(final_bundle.concl, expected_bundle);
    let bundle_thm_hash = hash_thm_concl(tp.arena(), final_bundle.concl)?;
    let holb = tp.encode_holb()?;
    Ok((
        holb,
        SwitchGateBaseHashes {
            bundle_thm_hash,
            claim_def_rhs_hash,
        },
    ))
}

fn build_sw_bundle_term(a: &mut HolArena) -> TermId {
    let c = build_sw_bundle_concls(a);
    let rest = mk_sw_and_many(a, &c[4..]);
    let b3 = a.mk_and(c[3], rest);
    let b2 = a.mk_and(c[2], b3);
    let b1 = a.mk_and(c[1], b2);
    a.mk_and(c[0], b1)
}

static CACHED_SW_BASE: OnceLock<(Vec<u8>, SwitchGateBaseHashes)> = OnceLock::new();

fn cached_switch_gate_base() -> &'static (Vec<u8>, SwitchGateBaseHashes) {
    CACHED_SW_BASE.get_or_init(|| {
        build_switch_gate_base_holb().expect("canonical SwitchGateBase proof must build")
    })
}

pub fn expected_switch_gate_base_hashes() -> SwitchGateBaseHashes {
    cached_switch_gate_base().1
}

/// Idempotently admit `SwitchGateBase` in a single `.holb` call (0 calls if already admitted).
pub fn admit_switch_gate_base(core: &mut Core) -> Result<SwitchGateBaseHashes, CoreError> {
    let (holb, hashes) = cached_switch_gate_base();
    if core.kernel().get_thm(&hashes.bundle_thm_hash).is_some()
        && core.kernel().arena().has_const(C_SWITCH_GATE_CLAIM)
    {
        return Ok(*hashes);
    }
    let entry = core.admit(holb, Relationship::Theorem)?;
    debug_assert_eq!(entry.thm_hash, hashes.bundle_thm_hash);
    Ok(*hashes)
}

/// Deterministically compute the exact expected HOL-W conclusion hash for `C_SWITCH_GATE_CLAIM`.
pub fn expected_switch_gate_thm_hash(params: &SwitchGateInstanceParams) -> Result<Hash, SwitchProofError> {
    let mut ta = TheoryArena::new();
    register_sw_base_sigs(&mut ta);
    let concl = mk_switch_gate_claim_app(&mut ta, params);
    hash_thm_concl(&ta, concl).map_err(|e| SwitchProofError::Hol(format!("{e:?}")))
}

fn prim_proj(tp: &mut TheoryProof<'_>, th_and: Step, left: bool) -> Step {
    let b = tp.arena().ty_bool();
    let (_, l_abs, r_abs) = tp.arena().dest_eq(th_and.concl).expect("prim_proj eq");
    let sel = {
        let a = tp.arena_mut();
        let x = a.mk_fvar(95, b);
        let y = a.mk_fvar(96, b);
        mk_lam_many(a, &[(95, b), (96, b)], if left { x } else { y })
    };
    let r_sel = tp.refl(sel);
    let app = tp.mk_comb(th_and, r_sel);
    let bl1 = tp.beta(l_abs, sel);
    let (_, _, bl1_rhs) = tp.arena().dest_eq(bl1.concl).expect("bl1");
    let (sel_p, q) = dest_app(tp.arena(), bl1_rhs).expect("sel_p q");
    let (_, p) = dest_app(tp.arena(), sel_p).expect("sel p");
    let bl2 = tp.beta_n(sel, &[p, q]);
    let bl = tp.trans(bl1, bl2);

    let pt = tp.arena_mut().mk_true();
    let br1 = tp.beta(r_abs, sel);
    let br2 = tp.beta_n(sel, &[pt, pt]);
    let br = tp.trans(br1, br2);

    let bl_s = tp.sym(bl);
    let res_eq_pt = tp.trans_chain(&[bl_s, app, br]);
    let r_pt = {
        let (_, l, _) = tp.arena().dest_eq(pt).expect("prim true");
        tp.refl(l)
    };
    tp.eq_mp_rev(res_eq_pt, r_pt)
}

#[allow(dead_code)]
struct SwBundleSteps {
    truth: Step,
    and_elim_l: Step,
    and_elim_r: Step,
    imp_true: Step,
    and_tt: Step,
    suc_zero: Step,
    suc_bit0: Step,
    suc_bit1: Step,
    add_zero_l: Step,
    add_zero_r: Step,
    add_b0_b0: Step,
    add_b0_b1: Step,
    add_b1_b0: Step,
    add_b1_b1: Step,
    le_from_add: Step,
    lt_from_add_suc: Step,
    switch_gate_intro: Step,
    nat_induction: Step,
    suc_neq_zero: Step,
    suc_inj: Step,
    add_suc_l: Step,
}

impl SwBundleSteps {
    fn mp(&self, tp: &mut TheoryProof<'_>, th_imp: Step, th_p: Step) -> Step {
        let b = tp.arena().ty_bool();
        let (_, q) = dest_binop_const(tp.arena(), th_imp.concl, C_SW_IMP).expect("sw mp");
        let p_eq_t = tp.deduct(th_p, self.truth);
        let c_imp = tp.arena_mut().mk_const0(C_SW_IMP);
        let r_q = tp.refl(q);
        let eq = tp.app2_eq(c_imp, p_eq_t, r_q);
        let imp_tq = tp.eq_mp(eq, th_imp);
        let it = tp.inst_term(self.imp_true, vec![(0, b, q)]);
        tp.eq_mp(it, imp_tq)
    }

    fn conj_l(&self, tp: &mut TheoryProof<'_>, th_and: Step) -> Step {
        let b = tp.arena().ty_bool();
        let (p, q) = dest_binop_const(tp.arena(), th_and.concl, C_SW_AND).expect("sw conj_l");
        let inst = tp.inst_term(self.and_elim_l, vec![(0, b, p), (1, b, q)]);
        self.mp(tp, inst, th_and)
    }

    fn conj_r(&self, tp: &mut TheoryProof<'_>, th_and: Step) -> Step {
        let b = tp.arena().ty_bool();
        let (p, q) = dest_binop_const(tp.arena(), th_and.concl, C_SW_AND).expect("sw conj_r");
        let inst = tp.inst_term(self.and_elim_r, vec![(0, b, p), (1, b, q)]);
        self.mp(tp, inst, th_and)
    }

    fn unpack(tp: &mut TheoryProof<'_>, bundle_hash: Hash) -> Self {
        let bundle_concl = build_sw_bundle_term(tp.arena_mut());
        let b0 = tp.ref_thm_concl(bundle_hash, bundle_concl);
        let truth = prim_proj(tp, b0, true);
        let b1 = prim_proj(tp, b0, false);
        let and_elim_l = prim_proj(tp, b1, true);
        let b2 = prim_proj(tp, b1, false);
        let and_elim_r = prim_proj(tp, b2, true);
        let b3 = prim_proj(tp, b2, false);
        let imp_true = prim_proj(tp, b3, true);
        let mut cur = prim_proj(tp, b3, false);

        let dummy = truth;
        let base = Self {
            truth,
            and_elim_l,
            and_elim_r,
            imp_true,
            and_tt: dummy,
            suc_zero: dummy,
            suc_bit0: dummy,
            suc_bit1: dummy,
            add_zero_l: dummy,
            add_zero_r: dummy,
            add_b0_b0: dummy,
            add_b0_b1: dummy,
            add_b1_b0: dummy,
            add_b1_b1: dummy,
            le_from_add: dummy,
            lt_from_add_suc: dummy,
            switch_gate_intro: dummy,
            nat_induction: dummy,
            suc_neq_zero: dummy,
            suc_inj: dummy,
            add_suc_l: dummy,
        };
        let mut take = |tp: &mut TheoryProof<'_>| -> Step {
            let l = base.conj_l(tp, cur);
            cur = base.conj_r(tp, cur);
            l
        };
        let and_tt = take(tp);
        let suc_zero = take(tp);
        let suc_bit0 = take(tp);
        let suc_bit1 = take(tp);
        let add_zero_l = take(tp);
        let add_zero_r = take(tp);
        let add_b0_b0 = take(tp);
        let add_b0_b1 = take(tp);
        let add_b1_b0 = take(tp);
        let add_b1_b1 = take(tp);
        let le_from_add = take(tp);
        let lt_from_add_suc = take(tp);
        let switch_gate_intro = take(tp);
        let nat_induction = take(tp);
        let suc_neq_zero = take(tp);
        let suc_inj = take(tp);
        let add_suc_l = cur;
        Self {
            truth,
            and_elim_l,
            and_elim_r,
            imp_true,
            and_tt,
            suc_zero,
            suc_bit0,
            suc_bit1,
            add_zero_l,
            add_zero_r,
            add_b0_b0,
            add_b0_b1,
            add_b1_b0,
            add_b1_b1,
            le_from_add,
            lt_from_add_suc,
            switch_gate_intro,
            nat_induction,
            suc_neq_zero,
            suc_inj,
            add_suc_l,
        }
    }

    /// Prove `⊢ SW_SUC (num n) = num (n + 1)` in O(log n) ops.
    fn prove_suc(&self, tp: &mut TheoryProof<'_>, n: u128) -> Step {
        let sn = ty_sw_nat(tp.arena_mut());
        if n == 0 {
            self.suc_zero
        } else if (n & 1) == 0 {
            let half = mk_sw_numeral(tp.arena_mut(), n >> 1);
            tp.inst_term(self.suc_bit0, vec![(0, sn, half)])
        } else {
            let half = mk_sw_numeral(tp.arena_mut(), n >> 1);
            let t1 = tp.inst_term(self.suc_bit1, vec![(0, sn, half)]);
            let rec = self.prove_suc(tp, n >> 1);
            let b0_c = tp.arena_mut().mk_const0(C_SW_BIT0);
            let t2 = tp.app_eq(b0_c, rec);
            tp.trans(t1, t2)
        }
    }

    /// Prove `⊢ SW_ADD (num a) (num b) = num (a + b)` in O(log(max(a, b))) ops.
    fn prove_add(&self, tp: &mut TheoryProof<'_>, a: u128, b_val: u128) -> Step {
        let sn = ty_sw_nat(tp.arena_mut());
        if a == 0 {
            let tb = mk_sw_numeral(tp.arena_mut(), b_val);
            return tp.inst_term(self.add_zero_l, vec![(1, sn, tb)]);
        }
        if b_val == 0 {
            let ta = mk_sw_numeral(tp.arena_mut(), a);
            return tp.inst_term(self.add_zero_r, vec![(0, sn, ta)]);
        }
        let ha = a >> 1;
        let hb = b_val >> 1;
        let tha = mk_sw_numeral(tp.arena_mut(), ha);
        let thb = mk_sw_numeral(tp.arena_mut(), hb);
        let rec = self.prove_add(tp, ha, hb);
        match (a & 1, b_val & 1) {
            (0, 0) => {
                let t1 = tp.inst_term(self.add_b0_b0, vec![(0, sn, tha), (1, sn, thb)]);
                let b0_c = tp.arena_mut().mk_const0(C_SW_BIT0);
                let t2 = tp.app_eq(b0_c, rec);
                tp.trans(t1, t2)
            }
            (0, 1) => {
                let t1 = tp.inst_term(self.add_b0_b1, vec![(0, sn, tha), (1, sn, thb)]);
                let b1_c = tp.arena_mut().mk_const0(C_SW_BIT1);
                let t2 = tp.app_eq(b1_c, rec);
                tp.trans(t1, t2)
            }
            (1, 0) => {
                let t1 = tp.inst_term(self.add_b1_b0, vec![(0, sn, tha), (1, sn, thb)]);
                let b1_c = tp.arena_mut().mk_const0(C_SW_BIT1);
                let t2 = tp.app_eq(b1_c, rec);
                tp.trans(t1, t2)
            }
            _ => {
                let t1 = tp.inst_term(self.add_b1_b1, vec![(0, sn, tha), (1, sn, thb)]);
                let suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
                let b0_c = tp.arena_mut().mk_const0(C_SW_BIT0);
                let s_rec = tp.app_eq(suc_c, rec);
                let s_sum = self.prove_suc(tp, ha + hb);
                let tr = tp.trans(s_rec, s_sum);
                let t2 = tp.app_eq(b0_c, tr);
                tp.trans(t1, t2)
            }
        }
    }

    /// Prove `⊢ SW_LE (num a) (num b)` when `a <= b`.
    fn prove_le(&self, tp: &mut TheoryProof<'_>, a: u128, b_val: u128) -> Step {
        assert!(a <= b_val);
        let d = b_val - a;
        let eq = self.prove_add(tp, a, d);
        let sn = ty_sw_nat(tp.arena_mut());
        let ta = mk_sw_numeral(tp.arena_mut(), a);
        let tb = mk_sw_numeral(tp.arena_mut(), b_val);
        let td = mk_sw_numeral(tp.arena_mut(), d);
        let imp = tp.inst_term(self.le_from_add, vec![(0, sn, ta), (1, sn, tb), (2, sn, td)]);
        self.mp(tp, imp, eq)
    }

    /// Prove `⊢ SW_LT (num a) (num b)` when `a < b`.
    fn prove_lt(&self, tp: &mut TheoryProof<'_>, a: u128, b_val: u128) -> Step {
        assert!(a < b_val);
        let d = b_val - a - 1;
        let s_d = self.prove_suc(tp, d);
        let add_c = tp.arena_mut().mk_const0(C_SW_ADD);
        let ta = mk_sw_numeral(tp.arena_mut(), a);
        let tb = mk_sw_numeral(tp.arena_mut(), b_val);
        let td = mk_sw_numeral(tp.arena_mut(), d);
        let r_ta = tp.refl(ta);
        let t1 = tp.app2_eq(add_c, r_ta, s_d);
        let t2 = self.prove_add(tp, a, d + 1);
        let eq = tp.trans(t1, t2);
        let sn = ty_sw_nat(tp.arena_mut());
        let imp = tp.inst_term(self.lt_from_add_suc, vec![(0, sn, ta), (1, sn, tb), (2, sn, td)]);
        self.mp(tp, imp, eq)
    }
}

/// Fast, deterministic `.holb` proof builder for a concrete `Activator::activate`
/// switch gate decision.
///
/// Emits a closed HOL-W proof of `C_SWITCH_GATE_CLAIM(...)` using only foundational
/// axioms (`HOL_ETA | HOL_CHOICE | HOL_INFINITY`, zero `WasmEval` / `WasmSmallStep`).
/// Fails immediately if any switch premise is violated (tie, unverified migration,
/// zero check overhead, budget exceeded, or inconsistent rollout bounds).
pub fn prove_switch_gate_instance(
    base: &SwitchGateBaseHashes,
    params: &SwitchGateInstanceParams,
) -> Result<(Vec<u8>, Hash), SwitchProofError> {
    if !params.migration_verified {
        return Err(SwitchProofError::InvalidPremise(
            "migration_verified must be true".to_owned(),
        ));
    }
    if params.check_overhead_fuel == 0 {
        return Err(SwitchProofError::InvalidPremise(
            "check_overhead_fuel must be >= 1".to_owned(),
        ));
    }
    let chk = u128::from(params.check_overhead_fuel);
    let app = u128::from(params.install_apply_cost);
    let hor = u128::from(params.remaining_horizon);
    let total_cost = chk + app;
    if total_cost > hor {
        return Err(SwitchProofError::InvalidPremise(format!(
            "check_overhead ({chk}) + install_apply_cost ({app}) = {total_cost} > remaining_horizon ({hor})"
        )));
    }
    let cv = u128::from(params.continue_current_value);
    let cub = u128::from(params.proven_continue_upper_bound);
    let ilb = u128::from(params.proven_install_lower_bound);
    let iv = u128::from(params.install_now_value);
    if cv > cub {
        return Err(SwitchProofError::InvalidPremise(format!(
            "continue_current_value ({cv}) > proven_continue_upper_bound ({cub})"
        )));
    }
    if cub >= ilb {
        return Err(SwitchProofError::InvalidPremise(format!(
            "strict inequality violated: proven_continue_upper_bound ({cub}) >= proven_install_lower_bound ({ilb})"
        )));
    }
    if ilb > iv {
        return Err(SwitchProofError::InvalidPremise(format!(
            "proven_install_lower_bound ({ilb}) > install_now_value ({iv})"
        )));
    }

    let mut ta = TheoryArena::new();
    register_sw_base_sigs(&mut ta);
    let th = ta.ty_hash();
    let sn = ty_sw_nat(&mut ta);
    let b = ta.ty_bool();

    let mut tp = TheoryProof::new(&mut ta);
    let sb = SwBundleSteps::unpack(&mut tp, base.bundle_thm_hash);

    // 1. mig_ok = SW_TRUE
    let ct = mk_sw_true(tp.arena_mut());
    let h1 = tp.refl(ct);

    // 2. 0 < check_overhead
    let h2 = sb.prove_lt(&mut tp, 0, chk);

    // 3. check_overhead + install_apply_cost <= horizon
    let h3 = {
        let eq_sum = sb.prove_add(&mut tp, chk, app);
        let le_sum = sb.prove_le(&mut tp, total_cost, hor);
        let le_c = tp.arena_mut().mk_const0(C_SW_LE);
        let th_hor = mk_sw_numeral(tp.arena_mut(), hor);
        let r_hor = tp.refl(th_hor);
        let eq_le = tp.app2_eq(le_c, eq_sum, r_hor);
        tp.eq_mp_rev(eq_le, le_sum)
    };

    // 4. continue_val <= continue_ub
    let h4 = sb.prove_le(&mut tp, cv, cub);

    // 5. continue_ub < install_lb
    let h5 = sb.prove_lt(&mut tp, cub, ilb);

    // 6. install_lb <= install_val
    let h6 = sb.prove_le(&mut tp, ilb, iv);

    let subst = vec![
        (0, th, tp.arena_mut().intern_term(TermKind::HashLit(params.prev_snapshot_id))),
        (1, th, tp.arena_mut().intern_term(TermKind::HashLit(params.prev_module_hash))),
        (2, th, tp.arena_mut().intern_term(TermKind::HashLit(params.prev_policy_hash))),
        (3, th, tp.arena_mut().intern_term(TermKind::HashLit(params.candidate_module_hash))),
        (4, th, tp.arena_mut().intern_term(TermKind::HashLit(params.patch_hash))),
        (5, th, tp.arena_mut().intern_term(TermKind::HashLit(params.cert_digest))),
        (6, sn, mk_sw_numeral(tp.arena_mut(), u128::from(params.search_cursor))),
        (7, sn, mk_sw_numeral(tp.arena_mut(), hor)),
        (8, sn, mk_sw_numeral(tp.arena_mut(), chk)),
        (9, sn, mk_sw_numeral(tp.arena_mut(), app)),
        (10, sn, mk_sw_numeral(tp.arena_mut(), u128::from(params.continue_search_cost))),
        (11, sn, mk_sw_numeral(tp.arena_mut(), ilb)),
        (12, sn, mk_sw_numeral(tp.arena_mut(), cub)),
        (13, sn, mk_sw_numeral(tp.arena_mut(), iv)),
        (14, sn, mk_sw_numeral(tp.arena_mut(), cv)),
        (15, b, mk_sw_bool(tp.arena_mut(), params.migration_verified)),
        (16, b, mk_sw_bool(tp.arena_mut(), params.is_policy_self_upgrade)),
    ];
    let intro = tp.inst_term(sb.switch_gate_intro, subst);
    let mut step = sb.mp(&mut tp, intro, h1);
    step = sb.mp(&mut tp, step, h2);
    step = sb.mp(&mut tp, step, h3);
    step = sb.mp(&mut tp, step, h4);
    step = sb.mp(&mut tp, step, h5);
    step = sb.mp(&mut tp, step, h6);

    let thm_hash = hash_thm_concl(tp.arena(), step.concl)
        .map_err(|e| SwitchProofError::Hol(format!("{e:?}")))?;
    let holb = tp
        .encode_holb()
        .map_err(|e| SwitchProofError::Hol(format!("{e:?}")))?;
    Ok((holb, thm_hash))
}

/// Admit `SwitchGateBase` (if not already present) and emit + admit the concrete
/// switch-gate theorem into `core`, returning the admitted `switch_thm_hash`.
pub fn admit_switch_gate_instance(
    core: &mut Core,
    params: &SwitchGateInstanceParams,
) -> Result<Hash, SwitchProofError> {
    let base =
        admit_switch_gate_base(core).map_err(|e| SwitchProofError::Core(format!("{e}")))?;
    let (holb, expected_hash) = prove_switch_gate_instance(&base, params)?;
    let entry = core
        .admit(&holb, Relationship::Theorem)
        .map_err(|e| SwitchProofError::Core(format!("{e}")))?;
    if entry.thm_hash != expected_hash {
        return Err(SwitchProofError::ConclusionMismatch {
            expected: expected_hash,
            got: entry.thm_hash,
        });
    }
    verify_switch_gate_claim(core, params, entry.thm_hash)?;
    Ok(entry.thm_hash)
}

/// Independently verify that `offered_thm_hash` is admitted in `core`, has empty hypotheses,
/// uses ONLY `ALLOWED_FOUNDATIONAL_AXIOMS` (and zero Wasm axioms), that `SwitchGateBase`
/// and the canonical `C_SWITCH_GATE_CLAIM` `DefConst` are admitted in `core`, and that
/// `offered_thm_hash` equals the exact expected `C_SWITCH_GATE_CLAIM` conclusion for `params`.
pub fn verify_switch_gate_claim(
    core: &Core,
    params: &SwitchGateInstanceParams,
    offered_thm_hash: Hash,
) -> Result<(), SwitchProofError> {
    let base = expected_switch_gate_base_hashes();
    let Some(base_entry) = core.by_thm(&base.bundle_thm_hash) else {
        return Err(SwitchProofError::MissingBaseBundle);
    };
    let bad_base = base_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad_base != 0 {
        return Err(SwitchProofError::ForbiddenAxioms {
            thm_hash: base.bundle_thm_hash,
            bad_mask: bad_base,
        });
    }
    let Some(claim_rhs) = core.kernel().const_def(C_SWITCH_GATE_CLAIM) else {
        return Err(SwitchProofError::TamperedClaimDefinition);
    };
    let actual_rhs_hash = hash_thm_concl(core.kernel().arena(), claim_rhs)
        .map_err(|e| SwitchProofError::Hol(format!("{e:?}")))?;
    if actual_rhs_hash != base.claim_def_rhs_hash {
        return Err(SwitchProofError::TamperedClaimDefinition);
    }

    let expected = expected_switch_gate_thm_hash(params)?;
    if offered_thm_hash != expected {
        return Err(SwitchProofError::ConclusionMismatch {
            expected,
            got: offered_thm_hash,
        });
    }

    let entries = core.entries_by_thm(&offered_thm_hash);
    if entries.is_empty() {
        return Err(SwitchProofError::MissingTheorem(offered_thm_hash));
    }
    let Some(thm) = core.kernel().get_thm(&offered_thm_hash) else {
        return Err(SwitchProofError::MissingTheorem(offered_thm_hash));
    };
    if !thm.hyps.is_empty() {
        return Err(SwitchProofError::OpenHypotheses(offered_thm_hash));
    }
    let valid_entry = entries.iter().find(|e| {
        let bad = e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
        let wasm_bits = e.used_axioms & (AxiomSet::WASM_EVAL_REFL.0 | AxiomSet::WASM_SMALL_STEP.0);
        bad == 0 && wasm_bits == 0
    });
    if valid_entry.is_none() {
        let bad_mask = entries[0].used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
        return Err(SwitchProofError::ForbiddenAxioms {
            thm_hash: offered_thm_hash,
            bad_mask,
        });
    }
    Ok(())
}

// ============================================================================
// Sub-layer 2.1: Option, List Extensions, Nat Primitive Recursion & Arithmetic
// ============================================================================

pub fn ty_option(a: &mut HolArena, elem: TypeId) -> TypeId {
    a.ty_app(TY_OPTION, vec![elem])
}

pub fn mk_none(a: &mut HolArena, elem: TypeId) -> TermId {
    a.mk_const(C_NONE, vec![elem])
}

pub fn mk_some(a: &mut HolArena, elem: TypeId, x: TermId) -> TermId {
    let c = a.mk_const(C_SOME, vec![elem]);
    a.mk_app(c, x)
}

pub fn mk_opt_case(
    a: &mut HolArena,
    elem: TypeId,
    res: TypeId,
    opt: TermId,
    on_none: TermId,
    on_some: TermId,
) -> TermId {
    let c = a.mk_const(C_OPT_CASE, vec![elem, res]);
    mk_app3(a, c, opt, on_none, on_some)
}

pub fn mk_nat_pred0(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_PRED0);
    a.mk_app(c, n)
}

pub fn mk_nat_rec(a: &mut HolArena, res_ty: TypeId, base: TermId, step: TermId, n: TermId) -> TermId {
    let c = a.mk_const(C_NAT_REC, vec![res_ty]);
    mk_app3(a, c, base, step, n)
}

pub fn mk_nat_add(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_ADD);
    mk_app2(a, c, m, n)
}

pub fn mk_nat_mul(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_MUL);
    mk_app2(a, c, m, n)
}

pub fn mk_nat_sub(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_SUB);
    mk_app2(a, c, m, n)
}

pub fn mk_nat_le(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_LE);
    mk_app2(a, c, m, n)
}

pub fn mk_nat_lt(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_LT);
    mk_app2(a, c, m, n)
}

pub fn mk_nat_max(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_MAX);
    mk_app2(a, c, m, n)
}

pub fn mk_nat_div(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_DIV);
    mk_app2(a, c, m, n)
}

pub fn mk_nat_mod(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_MOD);
    mk_app2(a, c, m, n)
}

pub fn mk_nat_bit0(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_BIT0);
    a.mk_app(c, n)
}

pub fn mk_nat_bit1(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_BIT1);
    a.mk_app(c, n)
}

/// Canonical binary `TY_NAT` numeral for any `u128` (depth <= 129, <= 65 for `u64`).
pub fn mk_nat_numeral(a: &mut HolArena, n: u128) -> TermId {
    if n == 0 {
        mk_nat_zero(a)
    } else if (n & 1) == 0 {
        let half = mk_nat_numeral(a, n >> 1);
        mk_nat_bit0(a, half)
    } else {
        let half = mk_nat_numeral(a, n >> 1);
        mk_nat_bit1(a, half)
    }
}

pub fn mk_list_len(a: &mut HolArena, elem: TypeId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_LEN, vec![elem]);
    a.mk_app(c, xs)
}

pub fn mk_list_nth(a: &mut HolArena, elem: TypeId, xs: TermId, idx: TermId) -> TermId {
    let c = a.mk_const(C_LIST_NTH, vec![elem]);
    mk_app2(a, c, xs, idx)
}

pub fn mk_nat_list_lit(a: &mut HolArena, elems: &[u128]) -> TermId {
    let nat = ty_nat(a);
    let mut cur = mk_nil(a, nat);
    for &x in elems.iter().rev() {
        let tx = mk_nat_numeral(a, x);
        cur = mk_cons(a, nat, tx, cur);
    }
    cur
}

pub fn register_nat_arith_sigs(a: &mut TheoryArena) {
    register_nat_list_sigs(a);
    register_sw_base_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);

    // Option<α>
    a.type_arities.entry(TY_OPTION).or_insert(1);
    let opt_rep = ty_pair(a, b, tv0);
    let opt0 = ty_option(a, tv0);
    let is_opt_ty = a.ty_fun(opt_rep, b);
    let abs_opt_ty = a.ty_fun(opt_rep, opt0);
    let rep_opt_ty = a.ty_fun(opt0, opt_rep);
    let some_ty = a.ty_fun(tv0, opt0);
    let opt_case_ty = {
        let f_ty = a.ty_fun(tv0, tv1);
        let p2 = a.ty_fun(f_ty, tv1);
        let p1 = a.ty_fun(tv1, p2);
        a.ty_fun(opt0, p1)
    };
    a.consts.entry(C_IS_OPT_REP).or_insert(ConstSig { ty_arity: 1, ty: is_opt_ty });
    a.consts.entry(C_ABS_OPT).or_insert(ConstSig { ty_arity: 1, ty: abs_opt_ty });
    a.consts.entry(C_REP_OPT).or_insert(ConstSig { ty_arity: 1, ty: rep_opt_ty });
    a.consts.entry(C_NONE).or_insert(ConstSig { ty_arity: 1, ty: opt0 });
    a.consts.entry(C_SOME).or_insert(ConstSig { ty_arity: 1, ty: some_ty });
    a.consts.entry(C_OPT_CASE).or_insert(ConstSig { ty_arity: 2, ty: opt_case_ty });

    // Nat arithmetic
    let n_n = a.ty_fun(nat, nat);
    let n_n_n = a.ty_fun(nat, n_n);
    let n_b = a.ty_fun(nat, b);
    let n_n_b = a.ty_fun(nat, n_b);
    let step_ty = {
        let a_a = a.ty_fun(tv0, tv0);
        a.ty_fun(nat, a_a)
    };
    let rec_rel_ty = {
        let p4 = a.ty_fun(tv0, b);
        let p3 = a.ty_fun(nat, p4);
        let p2 = a.ty_fun(step_ty, p3);
        a.ty_fun(tv0, p2)
    };
    let rec_ty = {
        let p3 = a.ty_fun(nat, tv0);
        let p2 = a.ty_fun(step_ty, p3);
        a.ty_fun(tv0, p2)
    };
    a.consts.entry(C_NAT_PRED0).or_insert(ConstSig { ty_arity: 0, ty: n_n });
    a.consts.entry(C_NAT_REC_REL).or_insert(ConstSig { ty_arity: 1, ty: rec_rel_ty });
    a.consts.entry(C_NAT_REC).or_insert(ConstSig { ty_arity: 1, ty: rec_ty });
    for id in [C_NAT_ADD, C_NAT_MUL, C_NAT_SUB, C_NAT_MAX, C_NAT_DIV, C_NAT_MOD] {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: 0, ty: n_n_n });
    }
    for id in [C_NAT_LE, C_NAT_LT] {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: 0, ty: n_n_b });
    }
    for id in [C_NAT_BIT0, C_NAT_BIT1] {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: 0, ty: n_n });
    }

    // List len & nth
    let l0 = ty_list(a, tv0);
    let len_ty = a.ty_fun(l0, nat);
    let nth_ty = {
        let n_o = a.ty_fun(nat, opt0);
        a.ty_fun(l0, n_o)
    };
    a.consts.entry(C_LIST_LEN).or_insert(ConstSig { ty_arity: 1, ty: len_ty });
    a.consts.entry(C_LIST_NTH).or_insert(ConstSig { ty_arity: 1, ty: nth_ty });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NatArithHashes {
    pub nl: NatListHashes,

    // Bool / Cond helpers
    pub and_t_l: Hash,
    pub and_f_l: Hash,
    pub and_t_r: Hash,
    pub and_f_r: Hash,
    pub bool_eq_true_iff: Hash,
    pub cond_cong_dep: Hash,

    // Option
    pub is_opt_rep_def: Hash,
    pub is_opt_rep_unfold: Hash,
    pub opt_bij: TypeBijectionHashes,
    pub none_def: Hash,
    pub some_def: Hash,
    pub some_unfold: Hash,
    pub opt_case_def: Hash,
    pub opt_case_unfold: Hash,
    pub opt_case_none: Hash,
    pub opt_case_some: Hash,
    pub opt_cases: Hash,
    pub opt_case_cong_dep: Hash,

    // Nat pred0, rec, cases
    pub nat_pred0_def: Hash,
    pub nat_pred0_unfold: Hash,
    pub nat_pred0_zero: Hash,
    pub nat_pred0_suc: Hash,
    pub nat_rec_rel_def: Hash,
    pub nat_rec_rel_unfold: Hash,
    pub nat_rec_rel_zero: Hash,
    pub nat_rec_rel_suc: Hash,
    pub nat_rec_rel_ex: Hash,
    pub nat_rec_rel_inv: Hash,
    pub nat_rec_rel_uniq: Hash,
    pub nat_rec_def: Hash,
    pub nat_rec_unfold: Hash,
    pub nat_rec_zero: Hash,
    pub nat_rec_suc: Hash,
    pub nat_cases_zero_or_suc: Hash,

    // Add
    pub nat_add_def: Hash,
    pub nat_add_unfold: Hash,
    pub nat_add_zero_l: Hash,
    pub nat_add_suc_l: Hash,
    pub nat_add_zero_r: Hash,
    pub nat_add_suc_r: Hash,
    pub nat_add_comm: Hash,
    pub nat_add_assoc: Hash,
    pub nat_add_cancel_l: Hash,
    pub nat_add_eq_zero: Hash,

    // Mul
    pub nat_mul_def: Hash,
    pub nat_mul_unfold: Hash,
    pub nat_mul_zero_l: Hash,
    pub nat_mul_suc_l: Hash,
    pub nat_mul_zero_r: Hash,
    pub nat_mul_suc_r: Hash,
    pub nat_mul_comm: Hash,
    pub nat_mul_distrib_l: Hash,
    pub nat_mul_assoc: Hash,
    pub nat_mul_one_r: Hash,

    // Sub
    pub nat_sub_def: Hash,
    pub nat_sub_unfold: Hash,
    pub nat_sub_zero_r: Hash,
    pub nat_sub_suc_r: Hash,
    pub nat_sub_zero_l: Hash,
    pub nat_sub_suc_suc: Hash,
    pub nat_sub_add_cancel: Hash,
    pub nat_sub_sub: Hash,

    // Le / Lt / Max / Strong Induction
    pub nat_le_def: Hash,
    pub nat_le_unfold: Hash,
    pub nat_lt_def: Hash,
    pub nat_lt_unfold: Hash,
    pub nat_le_refl: Hash,
    pub nat_le_trans: Hash,
    pub nat_le_antisym: Hash,
    pub nat_le_zero_iff: Hash,
    pub nat_le_suc_r: Hash,
    pub nat_le_add_r: Hash,
    pub nat_le_from_add: Hash,
    pub nat_lt_from_add_suc: Hash,
    pub nat_le_total: Hash,
    pub nat_lt_irrefl: Hash,
    pub nat_le_lt_trans: Hash,
    pub nat_lt_le_trans: Hash,
    pub nat_lt_trans: Hash,
    pub nat_lt_neq: Hash,
    pub nat_lt_succ_le: Hash,
    pub nat_not_le_iff_lt: Hash,
    pub nat_sub_add_right: Hash,
    pub nat_sub_le: Hash,
    pub nat_sub_lt_of_pos_le: Hash,
    pub nat_add_le_add_r: Hash,
    pub nat_mul_le_mul_r: Hash,
    pub nat_strong_ind: Hash,

    pub nat_max_def: Hash,
    pub nat_max_unfold: Hash,
    pub nat_max_pos_l: Hash,
    pub nat_max_eq_l: Hash,
    pub nat_max_eq_r: Hash,

    // Div / Mod
    pub nat_div_def: Hash,
    pub nat_div_unfold: Hash,
    pub nat_mod_def: Hash,
    pub nat_mod_unfold: Hash,
    pub nat_div_mod_ex: Hash,
    pub nat_div_mod_spec: Hash,
    pub nat_div_mod_unique: Hash,
    pub nat_mod_lt: Hash,
    pub nat_div_mul_le: Hash,
    pub nat_lt_succ_div_mul: Hash,
    pub nat_mod_of_lt: Hash,
    pub nat_mod_add_cancel: Hash,
    pub nat_mod_mul_compat: Hash,

    // Binary numerals
    pub nat_bit0_def: Hash,
    pub nat_bit0_unfold: Hash,
    pub nat_bit1_def: Hash,
    pub nat_bit1_unfold: Hash,
    pub nat_suc_zero: Hash,
    pub nat_suc_b0: Hash,
    pub nat_suc_b1: Hash,
    pub nat_add_b0_b0: Hash,
    pub nat_add_b0_b1: Hash,
    pub nat_add_b1_b0: Hash,
    pub nat_add_b1_b1: Hash,
    pub nat_mul_b0_l: Hash,
    pub nat_mul_b1_l: Hash,

    // List len & nth
    pub list_len_def: Hash,
    pub list_len_unfold: Hash,
    pub list_len_nil: Hash,
    pub list_len_cons: Hash,
    pub list_nth_def: Hash,
    pub list_nth_unfold: Hash,
    pub list_nth_nil: Hash,
    pub list_nth_cons_zero: Hash,
    pub list_nth_cons_suc: Hash,
}

// ---- Small Reusable Step Helpers on `NatListHashes` & `NatArithHashes` ----

fn nat_ind_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    pred: TermId,
    th_z: Step,
    th_s: Step,
) -> Step {
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let pty = tp.arena_mut().ty_fun(nat, b);
    let vp = tp.arena_mut().mk_fvar(0, pty);
    let vn = tp.arena_mut().mk_fvar(1, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let pz = tp.arena_mut().mk_app(vp, nz);
    let pn = tp.arena_mut().mk_app(vp, vn);
    let sn = mk_nat_suc(tp.arena_mut(), vn);
    let psn = tp.arena_mut().mk_app(vp, sn);
    let imp_st = mk_c_imp(tp.arena_mut(), pn, psn);
    let all_step = mk_c_forall(tp.arena_mut(), 1, nat, imp_st);
    let hyp = mk_c_and(tp.arena_mut(), pz, all_step);
    let all_p = mk_c_forall_pred(tp.arena_mut(), nat, vp);
    let schema = mk_c_imp(tp.arena_mut(), hyp, all_p);

    let r = tp.ref_thm_concl(nl.nat_induction, schema);
    let inst = tp.inst_term(r, vec![(0, pty, pred)]);
    let pz_c = tp.arena_mut().mk_app(pred, nz);
    let tz = if th_z.concl == pz_c {
        th_z
    } else {
        let bz = tp.beta(pred, nz);
        tp.eq_mp_rev(bz, th_z)
    };
    let both = tp.conj(l, tz, th_s);
    tp.mp(l, inst, both)
}

fn nat_suc_neq_zero_step(tp: &mut TheoryProof<'_>, nl: &NatListHashes, n: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let s0 = mk_nat_suc(tp.arena_mut(), v0);
    let z = mk_nat_zero(tp.arena_mut());
    let eq = tp.arena_mut().mk_eq_typed(nat, s0, z);
    let schema = mk_c_not(tp.arena_mut(), eq);
    let r = tp.ref_thm_concl(nl.nat_suc_neq_zero, schema);
    tp.inst_term(r, vec![(0, nat, n)])
}

fn nat_suc_inj_step(tp: &mut TheoryProof<'_>, nl: &NatListHashes, eq_step: Step) -> Step {
    let l = &nl.logic;
    let nat = ty_nat(tp.arena_mut());
    let (_, lhs, rhs) = tp.arena().dest_eq(eq_step.concl).expect("nat_suc_inj eq");
    let (_, m) = dest_app(tp.arena(), lhs).expect("nat_suc_inj lhs");
    let (_, n) = dest_app(tp.arena(), rhs).expect("nat_suc_inj rhs");
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let s0 = mk_nat_suc(tp.arena_mut(), v0);
    let s1 = mk_nat_suc(tp.arena_mut(), v1);
    let hyp = tp.arena_mut().mk_eq_typed(nat, s0, s1);
    let concl = tp.arena_mut().mk_eq_typed(nat, v0, v1);
    let schema = mk_c_imp(tp.arena_mut(), hyp, concl);
    let r = tp.ref_thm_concl(nl.nat_suc_inj, schema);
    let inst = tp.inst_term(r, vec![(0, nat, m), (1, nat, n)]);
    tp.mp(l, inst, eq_step)
}

fn nat_pred_suc_step(tp: &mut TheoryProof<'_>, nl: &NatListHashes, n: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let s0 = mk_nat_suc(tp.arena_mut(), v0);
    let ps0 = mk_nat_pred(tp.arena_mut(), s0);
    let schema = tp.arena_mut().mk_eq_typed(nat, ps0, v0);
    let r = tp.ref_thm_concl(nl.nat_pred_suc, schema);
    tp.inst_term(r, vec![(0, nat, n)])
}

fn eq_to_true_step(tp: &mut TheoryProof<'_>, l: &LogicHashes, th_p: Step) -> Step {
    let t = tp.truth(l);
    tp.deduct(th_p, t)
}

#[allow(clippy::too_many_arguments)]
fn cond_cong_dep_step(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    ty: TypeId,
    cond_tm: TermId,
    t1: TermId,
    t2: TermId,
    e1: TermId,
    e2: TermId,
    th_t: Step,
    th_e: Step,
) -> Step {
    let l = &na.nl.logic;
    let b = tp.arena().ty_bool();
    let tv0 = tp.arena_mut().ty_var(0);
    let vc = tp.arena_mut().mk_fvar(0, b);
    let vt1 = tp.arena_mut().mk_fvar(1, tv0);
    let vt2 = tp.arena_mut().mk_fvar(2, tv0);
    let ve1 = tp.arena_mut().mk_fvar(3, tv0);
    let ve2 = tp.arena_mut().mk_fvar(4, tv0);
    let ct = mk_c_true(tp.arena_mut());
    let cf = mk_c_false(tp.arena_mut());
    let c_t = tp.arena_mut().mk_eq_typed(b, vc, ct);
    let c_f = tp.arena_mut().mk_eq_typed(b, vc, cf);
    let eq_t = tp.arena_mut().mk_eq_typed(tv0, vt1, vt2);
    let eq_e = tp.arena_mut().mk_eq_typed(tv0, ve1, ve2);
    let h1 = mk_c_imp(tp.arena_mut(), c_t, eq_t);
    let h2 = mk_c_imp(tp.arena_mut(), c_f, eq_e);
    let c1 = mk_c_cond(tp.arena_mut(), tv0, vc, vt1, ve1);
    let c2 = mk_c_cond(tp.arena_mut(), tv0, vc, vt2, ve2);
    let res = tp.arena_mut().mk_eq_typed(tv0, c1, c2);
    let i2 = mk_c_imp(tp.arena_mut(), h2, res);
    let schema = mk_c_imp(tp.arena_mut(), h1, i2);
    let r = tp.ref_thm_concl(na.cond_cong_dep, schema);
    let it = tp.inst_type(r, vec![(0, ty)]);
    let inst = tp.inst_term(
        it,
        vec![
            (0, b, cond_tm),
            (1, ty, t1),
            (2, ty, t2),
            (3, ty, e1),
            (4, ty, e2),
        ],
    );
    let s1 = tp.mp(l, inst, th_t);
    tp.mp(l, s1, th_e)
}

fn admit_thm_nat_arith(
    core: &mut Core,
    build: impl FnOnce(&mut TheoryProof<'_>) -> Step,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_nat_arith_sigs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let _ = build(&mut tp);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

pub fn admit_nat_arith(core: &mut Core) -> Result<NatArithHashes, CoreError> {
    let nl = admit_nat_list(core)?;
    let l = nl.logic;
    let z = [0u8; 32];
    let zb = TypeBijectionHashes {
        abs_rep_fn: z,
        rep_abs_fn: z,
        abs_rep: z,
        rep_abs: z,
        rep_prop: z,
        rep_inj: z,
    };
    let mut h = NatArithHashes {
        nl,
        and_t_l: z,
        and_f_l: z,
        and_t_r: z,
        and_f_r: z,
        bool_eq_true_iff: z,
        cond_cong_dep: z,
        is_opt_rep_def: z,
        is_opt_rep_unfold: z,
        opt_bij: zb,
        none_def: z,
        some_def: z,
        some_unfold: z,
        opt_case_def: z,
        opt_case_unfold: z,
        opt_case_none: z,
        opt_case_some: z,
        opt_cases: z,
        opt_case_cong_dep: z,
        nat_pred0_def: z,
        nat_pred0_unfold: z,
        nat_pred0_zero: z,
        nat_pred0_suc: z,
        nat_rec_rel_def: z,
        nat_rec_rel_unfold: z,
        nat_rec_rel_zero: z,
        nat_rec_rel_suc: z,
        nat_rec_rel_ex: z,
        nat_rec_rel_inv: z,
        nat_rec_rel_uniq: z,
        nat_rec_def: z,
        nat_rec_unfold: z,
        nat_rec_zero: z,
        nat_rec_suc: z,
        nat_cases_zero_or_suc: z,
        nat_add_def: z,
        nat_add_unfold: z,
        nat_add_zero_l: z,
        nat_add_suc_l: z,
        nat_add_zero_r: z,
        nat_add_suc_r: z,
        nat_add_comm: z,
        nat_add_assoc: z,
        nat_add_cancel_l: z,
        nat_add_eq_zero: z,
        nat_mul_def: z,
        nat_mul_unfold: z,
        nat_mul_zero_l: z,
        nat_mul_suc_l: z,
        nat_mul_zero_r: z,
        nat_mul_suc_r: z,
        nat_mul_comm: z,
        nat_mul_distrib_l: z,
        nat_mul_assoc: z,
        nat_mul_one_r: z,
        nat_sub_def: z,
        nat_sub_unfold: z,
        nat_sub_zero_r: z,
        nat_sub_suc_r: z,
        nat_sub_zero_l: z,
        nat_sub_suc_suc: z,
        nat_sub_add_cancel: z,
        nat_sub_sub: z,
        nat_le_def: z,
        nat_le_unfold: z,
        nat_lt_def: z,
        nat_lt_unfold: z,
        nat_le_refl: z,
        nat_le_trans: z,
        nat_le_antisym: z,
        nat_le_zero_iff: z,
        nat_le_suc_r: z,
        nat_le_add_r: z,
        nat_le_from_add: z,
        nat_lt_from_add_suc: z,
        nat_le_total: z,
        nat_lt_irrefl: z,
        nat_le_lt_trans: z,
        nat_lt_le_trans: z,
        nat_lt_trans: z,
        nat_lt_neq: z,
        nat_lt_succ_le: z,
        nat_not_le_iff_lt: z,
        nat_sub_add_right: z,
        nat_sub_le: z,
        nat_sub_lt_of_pos_le: z,
        nat_add_le_add_r: z,
        nat_mul_le_mul_r: z,
        nat_strong_ind: z,
        nat_max_def: z,
        nat_max_unfold: z,
        nat_max_pos_l: z,
        nat_max_eq_l: z,
        nat_max_eq_r: z,
        nat_div_def: z,
        nat_div_unfold: z,
        nat_mod_def: z,
        nat_mod_unfold: z,
        nat_div_mod_ex: z,
        nat_div_mod_spec: z,
        nat_div_mod_unique: z,
        nat_mod_lt: z,
        nat_div_mul_le: z,
        nat_lt_succ_div_mul: z,
        nat_mod_of_lt: z,
        nat_mod_add_cancel: z,
        nat_mod_mul_compat: z,
        nat_bit0_def: z,
        nat_bit0_unfold: z,
        nat_bit1_def: z,
        nat_bit1_unfold: z,
        nat_suc_zero: z,
        nat_suc_b0: z,
        nat_suc_b1: z,
        nat_add_b0_b0: z,
        nat_add_b0_b1: z,
        nat_add_b1_b0: z,
        nat_add_b1_b1: z,
        nat_mul_b0_l: z,
        nat_mul_b1_l: z,
        list_len_def: z,
        list_len_unfold: z,
        list_len_nil: z,
        list_len_cons: z,
        list_nth_def: z,
        list_nth_unfold: z,
        list_nth_nil: z,
        list_nth_cons_zero: z,
        list_nth_cons_suc: z,
    };

    // ---- 1. Bool & Cond Helpers ----
    h.and_t_l = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let vp = tp.arena_mut().mk_fvar(0, b);
        let ct = mk_c_true(tp.arena_mut());
        let lhs = mk_c_and(tp.arena_mut(), ct, vp);
        let a_l = tp.assume(lhs);
        let p_from_l = tp.conj_r(&l, a_l);
        let a_p = tp.assume(vp);
        let t = tp.truth(&l);
        let l_from_p = tp.conj(&l, t, a_p);
        tp.deduct(l_from_p, p_from_l)
    })?;
    h.and_f_l = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let vp = tp.arena_mut().mk_fvar(0, b);
        let cf = mk_c_false(tp.arena_mut());
        let lhs = mk_c_and(tp.arena_mut(), cf, vp);
        let a_l = tp.assume(lhs);
        let f_from_l = tp.conj_l(&l, a_l);
        let a_f = tp.assume(cf);
        let l_from_f = tp.false_elim(&l, a_f, lhs);
        tp.deduct(l_from_f, f_from_l)
    })?;
    h.and_t_r = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let vp = tp.arena_mut().mk_fvar(0, b);
        let ct = mk_c_true(tp.arena_mut());
        let lhs = mk_c_and(tp.arena_mut(), vp, ct);
        let a_l = tp.assume(lhs);
        let p_from_l = tp.conj_l(&l, a_l);
        let a_p = tp.assume(vp);
        let t = tp.truth(&l);
        let l_from_p = tp.conj(&l, a_p, t);
        tp.deduct(l_from_p, p_from_l)
    })?;
    h.and_f_r = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let vp = tp.arena_mut().mk_fvar(0, b);
        let cf = mk_c_false(tp.arena_mut());
        let lhs = mk_c_and(tp.arena_mut(), vp, cf);
        let a_l = tp.assume(lhs);
        let f_from_l = tp.conj_r(&l, a_l);
        let a_f = tp.assume(cf);
        let l_from_f = tp.false_elim(&l, a_f, lhs);
        tp.deduct(l_from_f, f_from_l)
    })?;
    h.bool_eq_true_iff = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let vp = tp.arena_mut().mk_fvar(0, b);
        let ct = mk_c_true(tp.arena_mut());
        let lhs = tp.arena_mut().mk_eq_typed(b, vp, ct);
        let a_l = tp.assume(lhs);
        let t = tp.truth(&l);
        let p_from_l = tp.eq_mp_rev(a_l, t);
        let a_p = tp.assume(vp);
        let l_from_p = tp.deduct(a_p, t);
        tp.deduct(l_from_p, p_from_l)
    })?;
    h.cond_cong_dep = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let tv0 = tp.arena_mut().ty_var(0);
        let vc = tp.arena_mut().mk_fvar(0, b);
        let vt1 = tp.arena_mut().mk_fvar(1, tv0);
        let vt2 = tp.arena_mut().mk_fvar(2, tv0);
        let ve1 = tp.arena_mut().mk_fvar(3, tv0);
        let ve2 = tp.arena_mut().mk_fvar(4, tv0);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let c_t = tp.arena_mut().mk_eq_typed(b, vc, ct);
        let c_f = tp.arena_mut().mk_eq_typed(b, vc, cf);
        let eq_t = tp.arena_mut().mk_eq_typed(tv0, vt1, vt2);
        let eq_e = tp.arena_mut().mk_eq_typed(tv0, ve1, ve2);
        let h1 = mk_c_imp(tp.arena_mut(), c_t, eq_t);
        let h2 = mk_c_imp(tp.arena_mut(), c_f, eq_e);
        let c1 = mk_c_cond(tp.arena_mut(), tv0, vc, vt1, ve1);
        let c2 = mk_c_cond(tp.arena_mut(), tv0, vc, vt2, ve2);
        let goal = tp.arena_mut().mk_eq_typed(tv0, c1, c2);
        let __sw_t1 = mk_c_imp(tp.arena_mut(), h2, goal);
        let body = mk_c_imp(tp.arena_mut(), h1, __sw_t1);
        let pred = mk_lam(tp.arena_mut(), 0, b, body);
        // Case vc = TRUE
        let th_true = {
            let tt = tp.arena_mut().mk_eq_typed(b, ct, ct);
            let ft = tp.arena_mut().mk_eq_typed(b, ct, cf);
            let ht1 = mk_c_imp(tp.arena_mut(), tt, eq_t);
            let ht2 = mk_c_imp(tp.arena_mut(), ft, eq_e);
            let a1 = tp.assume(ht1);
            let rt = tp.refl(ct);
            let e_t = tp.mp(&l, a1, rt);
            let ct1 = tp.cond_true_step(&l, tv0, vt1, ve1);
            let ct2 = tp.cond_true_step(&l, tv0, vt2, ve2);
            let ct2_s = tp.sym(ct2);
            let eq = tp.trans_chain(&[ct1, e_t, ct2_s]);
            tp.disch_many(&l, &[ht1, ht2], eq)
        };
        // Case vc = FALSE
        let th_false = {
            let tf = tp.arena_mut().mk_eq_typed(b, cf, ct);
            let ff = tp.arena_mut().mk_eq_typed(b, cf, cf);
            let hf1 = mk_c_imp(tp.arena_mut(), tf, eq_t);
            let hf2 = mk_c_imp(tp.arena_mut(), ff, eq_e);
            let a2 = tp.assume(hf2);
            let rf = tp.refl(cf);
            let e_e = tp.mp(&l, a2, rf);
            let cf1 = tp.cond_false_step(&l, tv0, vt1, ve1);
            let cf2 = tp.cond_false_step(&l, tv0, vt2, ve2);
            let cf2_s = tp.sym(cf2);
            let eq = tp.trans_chain(&[cf1, e_e, cf2_s]);
            tp.disch_many(&l, &[hf1, hf2], eq)
        };
        let all = tp.bool_ind_step(&l, pred, th_true, th_false);
        tp.forall_elim(&l, all, vc)
    })?;

    // ---- 2. Witnessed DefType Option<α> ----
    let mk_opt_default = |a: &mut HolArena, ty: TypeId| -> TermId {
        let ct = mk_c_true(a);
        let lam_t = a.mk_abs(ty, ct);
        let ch = a.mk_const(CONST_CHOICE, vec![ty]);
        a.mk_app(ch, lam_t)
    };
    let mk_is_opt_rep_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let rep_ty = ty_pair(a, b, tv0);
        let vp = a.mk_fvar(0, rep_ty);
        let fp = mk_fst(a, b, tv0, vp);
        let sp = mk_snd(a, b, tv0, vp);
        let cf = mk_c_false(a);
        let def0 = mk_opt_default(a, tv0);
        let h = a.mk_eq_typed(b, fp, cf);
        let eq = a.mk_eq_typed(tv0, sp, def0);
        let body = mk_c_imp(a, h, eq);
        mk_lam(a, 0, rep_ty, body)
    };
    h.is_opt_rep_def =
        admit_or_reuse_def_const(core, C_IS_OPT_REP, 1, register_nat_arith_sigs, mk_is_opt_rep_rhs)?;
    h.is_opt_rep_unfold = admit_unfold_eq(
        core,
        C_IS_OPT_REP,
        1,
        h.is_opt_rep_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let __sw_a1 = ty_pair(a, b, tv0);
            vec![__sw_a1]
        },
        register_nat_arith_sigs,
        mk_is_opt_rep_rhs,
    )?;

    h.opt_bij = admit_type_with_bijection(
        core,
        &l,
        TY_OPTION,
        1,
        C_ABS_OPT,
        C_REP_OPT,
        register_nat_arith_sigs,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let __sw_a2 = a.mk_const(C_IS_OPT_REP, vec![tv0]);
            let __sw_a3 = ty_pair(a, b, tv0);
            (__sw_a2, __sw_a3)
        },
        |tp| {
            let b = tp.arena().ty_bool();
            let tv0 = tp.arena_mut().ty_var(0);
            let rep_ty = ty_pair(tp.arena_mut(), b, tv0);
            let cf = mk_c_false(tp.arena_mut());
            let def0 = mk_opt_default(tp.arena_mut(), tv0);
            let w_pair = mk_pair(tp.arena_mut(), b, tv0, cf, def0);
            let vp = tp.arena_mut().mk_fvar(0, rep_ty);
            let is_c = tp.arena_mut().mk_const(C_IS_OPT_REP, vec![tv0]);
            let is_vp = tp.arena_mut().mk_app(is_c, vp);
            let fp = mk_fst(tp.arena_mut(), b, tv0, vp);
            let sp = mk_snd(tp.arena_mut(), b, tv0, vp);
            let h_eq = tp.arena_mut().mk_eq_typed(b, fp, cf);
            let eq_d = tp.arena_mut().mk_eq_typed(tv0, sp, def0);
            let rhs = mk_c_imp(tp.arena_mut(), h_eq, eq_d);
            let unf_schema = tp.arena_mut().mk_eq_typed(b, is_vp, rhs);
            let unf = tp.ref_thm_concl(h.is_opt_rep_unfold, unf_schema);
            let unf_w = tp.inst_term(unf, vec![(0, rep_ty, w_pair)]);
            let sp_w = tp.snd_pair_step(&l, b, tv0, cf, def0);
            let fp_w_tm = mk_fst(tp.arena_mut(), b, tv0, w_pair);
            let h_w = tp.arena_mut().mk_eq_typed(b, fp_w_tm, cf);
            let imp_w = tp.disch(&l, h_w, sp_w);
            tp.eq_mp_rev(unf_w, imp_w)
        },
    )?;

    let mk_none_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let cf = mk_c_false(a);
        let def0 = mk_opt_default(a, tv0);
        let p = mk_pair(a, b, tv0, cf, def0);
        let abs = a.mk_const(C_ABS_OPT, vec![tv0]);
        a.mk_app(abs, p)
    };
    let mk_some_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let vx = a.mk_fvar(0, tv0);
        let ct = mk_c_true(a);
        let p = mk_pair(a, b, tv0, ct, vx);
        let abs = a.mk_const(C_ABS_OPT, vec![tv0]);
        let body = a.mk_app(abs, p);
        mk_lam(a, 0, tv0, body)
    };
    let mk_opt_case_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let o0 = ty_option(a, tv0);
        let f0 = a.ty_fun(tv0, tv1);
        let vo = a.mk_fvar(0, o0);
        let vn = a.mk_fvar(1, tv1);
        let vs = a.mk_fvar(2, f0);
        let rep = a.mk_const(C_REP_OPT, vec![tv0]);
        let ro = a.mk_app(rep, vo);
        let tag = mk_fst(a, b, tv0, ro);
        let val = mk_snd(a, b, tv0, ro);
        let s_val = a.mk_app(vs, val);
        let body = mk_c_cond(a, tv1, tag, s_val, vn);
        mk_lam_many(a, &[(0, o0), (1, tv1), (2, f0)], body)
    };
    h.none_def = admit_or_reuse_def_const(core, C_NONE, 1, register_nat_arith_sigs, mk_none_rhs)?;
    h.some_def = admit_or_reuse_def_const(core, C_SOME, 1, register_nat_arith_sigs, mk_some_rhs)?;
    h.some_unfold = admit_unfold_eq(
        core,
        C_SOME,
        1,
        h.some_def,
        |a| vec![a.ty_var(0)],
        register_nat_arith_sigs,
        mk_some_rhs,
    )?;
    h.opt_case_def =
        admit_or_reuse_def_const(core, C_OPT_CASE, 2, register_nat_arith_sigs, mk_opt_case_rhs)?;
    h.opt_case_unfold = admit_unfold_eq(
        core,
        C_OPT_CASE,
        2,
        h.opt_case_def,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let o0 = ty_option(a, tv0);
            let f0 = a.ty_fun(tv0, tv1);
            vec![o0, tv1, f0]
        },
        register_nat_arith_sigs,
        mk_opt_case_rhs,
    )?;

    // Helper: ref opt_bij rep_abs / abs_rep / rep_prop
    let ref_opt_rep_abs = |tp: &mut TheoryProof<'_>, ty: TypeId, r: TermId| -> Step {
        let b = tp.arena().ty_bool();
        let tv0 = tp.arena_mut().ty_var(0);
        let rt0 = ty_pair(tp.arena_mut(), b, tv0);
        let vr = tp.arena_mut().mk_fvar(0, rt0);
        let is_c = tp.arena_mut().mk_const(C_IS_OPT_REP, vec![tv0]);
        let abs_c = tp.arena_mut().mk_const(C_ABS_OPT, vec![tv0]);
        let rep_c = tp.arena_mut().mk_const(C_REP_OPT, vec![tv0]);
        let lhs = tp.arena_mut().mk_app(is_c, vr);
        let ar = tp.arena_mut().mk_app(abs_c, vr);
        let rar = tp.arena_mut().mk_app(rep_c, ar);
        let rhs = tp.arena_mut().mk_eq_typed(rt0, rar, vr);
        let schema = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let st = tp.ref_thm_concl(h.opt_bij.rep_abs, schema);
        let it = tp.inst_type(st, vec![(0, ty)]);
        let rtc = ty_pair(tp.arena_mut(), b, ty);
        tp.inst_term(it, vec![(0, rtc, r)])
    };

    // opt_case_none: OPT_CASE NONE n s = n
    h.opt_case_none = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let tv0 = tp.arena_mut().ty_var(0);
        let tv1 = tp.arena_mut().ty_var(1);
        let o0 = ty_option(tp.arena_mut(), tv0);
        let f0 = tp.arena_mut().ty_fun(tv0, tv1);
        let rt0 = ty_pair(tp.arena_mut(), b, tv0);
        let vn = tp.arena_mut().mk_fvar(0, tv1);
        let vs = tp.arena_mut().mk_fvar(1, f0);
        let none0 = mk_none(tp.arena_mut(), tv0);
        let cf = mk_c_false(tp.arena_mut());
        let def0 = mk_opt_default(tp.arena_mut(), tv0);
        let w_pair = mk_pair(tp.arena_mut(), b, tv0, cf, def0);

        let oc_unf = {
            let vo = tp.arena_mut().mk_fvar(0, o0);
            let vn1 = tp.arena_mut().mk_fvar(1, tv1);
            let vs2 = tp.arena_mut().mk_fvar(2, f0);
            let rep = tp.arena_mut().mk_const(C_REP_OPT, vec![tv0]);
            let ro = tp.arena_mut().mk_app(rep, vo);
            let tag = mk_fst(tp.arena_mut(), b, tv0, ro);
            let val = mk_snd(tp.arena_mut(), b, tv0, ro);
            let sv = tp.arena_mut().mk_app(vs2, val);
            let rhs = mk_c_cond(tp.arena_mut(), tv1, tag, sv, vn1);
            let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, vo, vn1, vs2);
            let schema = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
            let r = tp.ref_thm_concl(h.opt_case_unfold, schema);
            tp.inst_term(r, vec![(0, o0, none0), (1, tv1, vn), (2, f0, vs)])
        };
        // rep NONE = (FALSE, def0)
        let rep_none = {
            let nd_rhs = mk_none_rhs(tp.arena_mut());
            let nd_schema = tp.arena_mut().mk_eq_typed(o0, none0, nd_rhs);
            let nd = tp.ref_thm_concl(h.none_def, nd_schema);
            let rep_c = tp.arena_mut().mk_const(C_REP_OPT, vec![tv0]);
            let t1 = tp.app_eq(rep_c, nd);
            // is_opt_rep (FALSE, def0)
            let vp = tp.arena_mut().mk_fvar(0, rt0);
            let is_c = tp.arena_mut().mk_const(C_IS_OPT_REP, vec![tv0]);
            let is_vp = tp.arena_mut().mk_app(is_c, vp);
            let fp = mk_fst(tp.arena_mut(), b, tv0, vp);
            let sp = mk_snd(tp.arena_mut(), b, tv0, vp);
            let h_eq = tp.arena_mut().mk_eq_typed(b, fp, cf);
            let eq_d = tp.arena_mut().mk_eq_typed(tv0, sp, def0);
            let rhs = mk_c_imp(tp.arena_mut(), h_eq, eq_d);
            let iu_s = tp.arena_mut().mk_eq_typed(b, is_vp, rhs);
            let __sw_t2 = tp.ref_thm_concl(h.is_opt_rep_unfold, iu_s);
            let iu = tp.inst_term(__sw_t2, vec![(0, rt0, w_pair)]);
            let sp_w = tp.snd_pair_step(&l, b, tv0, cf, def0);
            let fp_w = mk_fst(tp.arena_mut(), b, tv0, w_pair);
            let h_w = tp.arena_mut().mk_eq_typed(b, fp_w, cf);
            let __sw_t3 = tp.disch(&l, h_w, sp_w);
            let is_w = tp.eq_mp_rev(iu, __sw_t3);
            let ra = ref_opt_rep_abs(tp, tv0, w_pair);
            let t2 = tp.eq_mp(ra, is_w);
            tp.trans(t1, t2)
        };
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, tv0]);
        let tag_eq1 = tp.app_eq(fst_c, rep_none);
        let tag_eq2 = tp.fst_pair_step(&l, b, tv0, cf, def0);
        let tag_eq = tp.trans(tag_eq1, tag_eq2);
        let rep = tp.arena_mut().mk_const(C_REP_OPT, vec![tv0]);
        let r_none = tp.arena_mut().mk_app(rep, none0);
        let val = mk_snd(tp.arena_mut(), b, tv0, r_none);
        let sv = tp.arena_mut().mk_app(vs, val);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![tv1]);
        let r_sv = tp.refl(sv);
        let r_vn = tp.refl(vn);
        let cond_eq = tp.app_many_eq(cond_c, &[tag_eq, r_sv, r_vn]);
        let cf_step = tp.cond_false_step(&l, tv1, sv, vn);
        tp.trans_chain(&[oc_unf, cond_eq, cf_step])
    })?;

    // opt_case_some: OPT_CASE (SOME x) n s = s x
    h.opt_case_some = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let tv0 = tp.arena_mut().ty_var(0);
        let tv1 = tp.arena_mut().ty_var(1);
        let o0 = ty_option(tp.arena_mut(), tv0);
        let f0 = tp.arena_mut().ty_fun(tv0, tv1);
        let rt0 = ty_pair(tp.arena_mut(), b, tv0);
        let vx = tp.arena_mut().mk_fvar(0, tv0);
        let vn = tp.arena_mut().mk_fvar(1, tv1);
        let vs = tp.arena_mut().mk_fvar(2, f0);
        let sx = mk_some(tp.arena_mut(), tv0, vx);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let def0 = mk_opt_default(tp.arena_mut(), tv0);
        let w_pair = mk_pair(tp.arena_mut(), b, tv0, ct, vx);

        let oc_unf = {
            let vo = tp.arena_mut().mk_fvar(0, o0);
            let vn1 = tp.arena_mut().mk_fvar(1, tv1);
            let vs2 = tp.arena_mut().mk_fvar(2, f0);
            let rep = tp.arena_mut().mk_const(C_REP_OPT, vec![tv0]);
            let ro = tp.arena_mut().mk_app(rep, vo);
            let tag = mk_fst(tp.arena_mut(), b, tv0, ro);
            let val = mk_snd(tp.arena_mut(), b, tv0, ro);
            let sv = tp.arena_mut().mk_app(vs2, val);
            let rhs = mk_c_cond(tp.arena_mut(), tv1, tag, sv, vn1);
            let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, vo, vn1, vs2);
            let schema = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
            let r = tp.ref_thm_concl(h.opt_case_unfold, schema);
            tp.inst_term(r, vec![(0, o0, sx), (1, tv1, vn), (2, f0, vs)])
        };
        let rep_some = {
            let abs = tp.arena_mut().mk_const(C_ABS_OPT, vec![tv0]);
            let abs_p = tp.arena_mut().mk_app(abs, w_pair);
            let su_schema = tp.arena_mut().mk_eq_typed(o0, sx, abs_p);
            let su = tp.ref_thm_concl(h.some_unfold, su_schema);
            let rep_c = tp.arena_mut().mk_const(C_REP_OPT, vec![tv0]);
            let t1 = tp.app_eq(rep_c, su);
            // is_opt_rep (TRUE, x): fst = FALSE -> snd = def0 (vacuous!)
            let vp = tp.arena_mut().mk_fvar(0, rt0);
            let is_c = tp.arena_mut().mk_const(C_IS_OPT_REP, vec![tv0]);
            let is_vp = tp.arena_mut().mk_app(is_c, vp);
            let fp = mk_fst(tp.arena_mut(), b, tv0, vp);
            let sp = mk_snd(tp.arena_mut(), b, tv0, vp);
            let h_eq = tp.arena_mut().mk_eq_typed(b, fp, cf);
            let eq_d = tp.arena_mut().mk_eq_typed(tv0, sp, def0);
            let rhs = mk_c_imp(tp.arena_mut(), h_eq, eq_d);
            let iu_s = tp.arena_mut().mk_eq_typed(b, is_vp, rhs);
            let __sw_t4 = tp.ref_thm_concl(h.is_opt_rep_unfold, iu_s);
            let iu = tp.inst_term(__sw_t4, vec![(0, rt0, w_pair)]);
            let fp_w = mk_fst(tp.arena_mut(), b, tv0, w_pair);
            let sp_w = mk_snd(tp.arena_mut(), b, tv0, w_pair);
            let h_w = tp.arena_mut().mk_eq_typed(b, fp_w, cf);
            let a_hw = tp.assume(h_w);
            let fp_eq_t = tp.fst_pair_step(&l, b, tv0, ct, vx);
            let t_eq_fp = tp.sym(fp_eq_t);
            let t_eq_f = tp.trans(t_eq_fp, a_hw);
            let th_t = tp.truth(&l);
            let th_f = tp.eq_mp(t_eq_f, th_t);
            let eq_target = tp.arena_mut().mk_eq_typed(tv0, sp_w, def0);
            let th_eq = tp.false_elim(&l, th_f, eq_target);
            let __sw_t5 = tp.disch(&l, h_w, th_eq);
            let is_w = tp.eq_mp_rev(iu, __sw_t5);
            let ra = ref_opt_rep_abs(tp, tv0, w_pair);
            let t2 = tp.eq_mp(ra, is_w);
            tp.trans(t1, t2)
        };
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, tv0]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, tv0]);
        let tag_eq1 = tp.app_eq(fst_c, rep_some);
        let tag_eq2 = tp.fst_pair_step(&l, b, tv0, ct, vx);
        let tag_eq = tp.trans(tag_eq1, tag_eq2);
        let val_eq1 = tp.app_eq(snd_c, rep_some);
        let val_eq2 = tp.snd_pair_step(&l, b, tv0, ct, vx);
        let val_eq = tp.trans(val_eq1, val_eq2);
        let sv_eq = tp.app_eq(vs, val_eq);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![tv1]);
        let r_vn = tp.refl(vn);
        let cond_eq = tp.app_many_eq(cond_c, &[tag_eq, sv_eq, r_vn]);
        let s_vx = tp.arena_mut().mk_app(vs, vx);
        let ct_step = tp.cond_true_step(&l, tv1, s_vx, vn);
        tp.trans_chain(&[oc_unf, cond_eq, ct_step])
    })?;

    // opt_cases: (o = NONE) ∨ (∃x. o = SOME x)
    h.opt_cases = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let tv0 = tp.arena_mut().ty_var(0);
        let o0 = ty_option(tp.arena_mut(), tv0);
        let rt0 = ty_pair(tp.arena_mut(), b, tv0);
        let vo = tp.arena_mut().mk_fvar(0, o0);
        let vx = tp.arena_mut().mk_fvar(1, tv0);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let none0 = mk_none(tp.arena_mut(), tv0);
        let sx = mk_some(tp.arena_mut(), tv0, vx);
        let eq_none = tp.arena_mut().mk_eq_typed(o0, vo, none0);
        let __sw_t6 = tp.arena_mut().mk_eq_typed(o0, vo, sx);
        let ex_some = mk_c_exists(tp.arena_mut(), 1, tv0, __sw_t6);

        let abs_c = tp.arena_mut().mk_const(C_ABS_OPT, vec![tv0]);
        let rep_c = tp.arena_mut().mk_const(C_REP_OPT, vec![tv0]);
        let ro = tp.arena_mut().mk_app(rep_c, vo);
        let tag = mk_fst(tp.arena_mut(), b, tv0, ro);
        let val = mk_snd(tp.arena_mut(), b, tv0, ro);

        // abs (rep o) = o and rep o = pair(tag, val) and is_opt_rep (rep o)
        let abs_rep_o = {
            let a_ro = tp.arena_mut().mk_app(abs_c, ro);
            let schema = tp.arena_mut().mk_eq_typed(o0, a_ro, vo);
            tp.ref_thm_concl(h.opt_bij.abs_rep, schema)
        };
        let rep_prop_o = {
            let is_c = tp.arena_mut().mk_const(C_IS_OPT_REP, vec![tv0]);
            let schema = tp.arena_mut().mk_app(is_c, ro);
            tp.ref_thm_concl(h.opt_bij.rep_prop, schema)
        };
        let surj_ro = tp.pair_surj_step(&l, b, tv0, ro); // pair(tag, val) = ro

        // bool_cases on tag: (tag = TRUE) ∨ (tag = FALSE)
        let bc = {
            let vb = tp.arena_mut().mk_fvar(0, b);
            let t1 = tp.arena_mut().mk_eq_typed(b, vb, ct);
            let t2 = tp.arena_mut().mk_eq_typed(b, vb, cf);
            let schema = mk_c_or(tp.arena_mut(), t1, t2);
            let r = tp.ref_thm_concl(l.bool_cases, schema);
            tp.inst_term(r, vec![(0, b, tag)])
        };
        // Case tag = TRUE -> o = SOME val
        let tag_t = tp.arena_mut().mk_eq_typed(b, tag, ct);
        let case_t = {
            let a_t = tp.assume(tag_t);
            let p_c = tp.arena_mut().mk_const(C_PAIR, vec![b, tv0]);
            let r_val = tp.refl(val);
            let p_eq = tp.app2_eq(p_c, a_t, r_val); // pair(tag, val) = pair(TRUE, val)
            let p_eq_s = tp.sym(p_eq);
            let __sw_t7 = tp.trans(p_eq_s, surj_ro);
            let ro_eq = tp.sym(__sw_t7); // ro = pair(TRUE, val)
            let abs_ro_eq = tp.app_eq(abs_c, ro_eq);
            let __sw_t8 = tp.sym(abs_rep_o);
            let o_eq_abs = tp.trans(__sw_t8, abs_ro_eq);
            let s_val = mk_some(tp.arena_mut(), tv0, val);
            let p_tv = mk_pair(tp.arena_mut(), b, tv0, ct, val);
            let abs_ptv = tp.arena_mut().mk_app(abs_c, p_tv);
            let su_s = {
                let vz = tp.arena_mut().mk_fvar(0, tv0);
                let sz = mk_some(tp.arena_mut(), tv0, vz);
                let p_tx = mk_pair(tp.arena_mut(), b, tv0, ct, vz);
                let abs_ptx = tp.arena_mut().mk_app(abs_c, p_tx);
                let schema = tp.arena_mut().mk_eq_typed(o0, sz, abs_ptx);
                let __sw_t9 = tp.ref_thm_concl(h.some_unfold, schema);
                tp.inst_term(__sw_t9, vec![(0, tv0, val)])
            };
            let _ = (s_val, abs_ptv);
            let __sw_t10 = tp.sym(su_s);
            let o_eq_some = tp.trans(o_eq_abs, __sw_t10);
            let __sw_t11 = tp.arena_mut().mk_eq_typed(o0, vo, sx);
            let pred_s = mk_lam(tp.arena_mut(), 1, tv0, __sw_t11);
            let ex = tp.exists_intro(&l, tv0, pred_s, val, o_eq_some);
            let disj = tp.or_intro_r(&l, eq_none, ex);
            tp.disch(&l, tag_t, disj)
        };
        // Case tag = FALSE -> val = def0 -> o = NONE
        let tag_f = tp.arena_mut().mk_eq_typed(b, tag, cf);
        let case_f = {
            let a_f = tp.assume(tag_f);
            let def0 = mk_opt_default(tp.arena_mut(), tv0);
            let vp = tp.arena_mut().mk_fvar(0, rt0);
            let is_c = tp.arena_mut().mk_const(C_IS_OPT_REP, vec![tv0]);
            let is_vp = tp.arena_mut().mk_app(is_c, vp);
            let fp = mk_fst(tp.arena_mut(), b, tv0, vp);
            let sp = mk_snd(tp.arena_mut(), b, tv0, vp);
            let h_eq = tp.arena_mut().mk_eq_typed(b, fp, cf);
            let eq_d = tp.arena_mut().mk_eq_typed(tv0, sp, def0);
            let rhs = mk_c_imp(tp.arena_mut(), h_eq, eq_d);
            let iu_s = tp.arena_mut().mk_eq_typed(b, is_vp, rhs);
            let __sw_t12 = tp.ref_thm_concl(h.is_opt_rep_unfold, iu_s);
            let iu = tp.inst_term(__sw_t12, vec![(0, rt0, ro)]);
            let imp_val = tp.eq_mp(iu, rep_prop_o);
            let val_eq_def = tp.mp(&l, imp_val, a_f);
            let p_c = tp.arena_mut().mk_const(C_PAIR, vec![b, tv0]);
            let p_eq = tp.app2_eq(p_c, a_f, val_eq_def);
            let __sw_t13 = tp.sym(p_eq);
            let __sw_t14 = tp.trans(__sw_t13, surj_ro);
            let ro_eq = tp.sym(__sw_t14);
            let abs_ro_eq = tp.app_eq(abs_c, ro_eq);
            let __sw_t15 = tp.sym(abs_rep_o);
            let o_eq_abs = tp.trans(__sw_t15, abs_ro_eq);
            let nd_rhs = mk_none_rhs(tp.arena_mut());
            let nd_s = tp.arena_mut().mk_eq_typed(o0, none0, nd_rhs);
            let nd = tp.ref_thm_concl(h.none_def, nd_s);
            let __sw_t16 = tp.sym(nd);
            let o_eq_none = tp.trans(o_eq_abs, __sw_t16);
            let disj = tp.or_intro_l(&l, o_eq_none, ex_some);
            tp.disch(&l, tag_f, disj)
        };
        tp.or_elim(&l, bc, case_t, case_f)
    })?;

    // opt_case_cong_dep
    h.opt_case_cong_dep = admit_thm_nat_arith(core, |tp| {
        let tv0 = tp.arena_mut().ty_var(0);
        let tv1 = tp.arena_mut().ty_var(1);
        let o0 = ty_option(tp.arena_mut(), tv0);
        let f0 = tp.arena_mut().ty_fun(tv0, tv1);
        let vo = tp.arena_mut().mk_fvar(0, o0);
        let vn1 = tp.arena_mut().mk_fvar(1, tv1);
        let vn2 = tp.arena_mut().mk_fvar(2, tv1);
        let vs1 = tp.arena_mut().mk_fvar(3, f0);
        let vs2 = tp.arena_mut().mk_fvar(4, f0);
        let vx = tp.arena_mut().mk_fvar(5, tv0);
        let none0 = mk_none(tp.arena_mut(), tv0);
        let sx = mk_some(tp.arena_mut(), tv0, vx);
        let o_none = tp.arena_mut().mk_eq_typed(o0, vo, none0);
        let eq_n = tp.arena_mut().mk_eq_typed(tv1, vn1, vn2);
        let h_none = mk_c_imp(tp.arena_mut(), o_none, eq_n);
        let o_some = tp.arena_mut().mk_eq_typed(o0, vo, sx);
        let s1x = tp.arena_mut().mk_app(vs1, vx);
        let s2x = tp.arena_mut().mk_app(vs2, vx);
        let eq_sx = tp.arena_mut().mk_eq_typed(tv1, s1x, s2x);
        let imp_sx = mk_c_imp(tp.arena_mut(), o_some, eq_sx);
        let h_some = mk_c_forall(tp.arena_mut(), 5, tv0, imp_sx);
        let a_hn = tp.assume(h_none);
        let a_hs = tp.assume(h_some);

        let oc_cases = {
            let __sw_t17 = tp.arena_mut().mk_fvar(1, tv0);
            let __sw_t18 = mk_some(tp.arena_mut(), tv0, __sw_t17);
            let __sw_t19 = tp.arena_mut().mk_eq_typed(o0, vo, __sw_t18);
            let ex_s = mk_c_exists(tp.arena_mut(), 1, tv0, __sw_t19);
            let schema = mk_c_or(tp.arena_mut(), o_none, ex_s);
            tp.ref_thm_concl(h.opt_cases, schema)
        };
        let oc_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![tv0, tv1]);
        // Case o = NONE
        let c_none = {
            let a_on = tp.assume(o_none);
            let n1_n2 = tp.mp(&l, a_hn, a_on);
            let r_n1 = tp.refl(vn1);
            let r_s1 = tp.refl(vs1);
            let r_n2 = tp.refl(vn2);
            let r_s2 = tp.refl(vs2);
            let e1 = tp.app_many_eq(oc_c, &[a_on, r_n1, r_s1]);
            let e2 = tp.app_many_eq(oc_c, &[a_on, r_n2, r_s2]);
            let ocn_s = {
                let zn = tp.arena_mut().mk_fvar(0, tv1);
                let zs = tp.arena_mut().mk_fvar(1, f0);
                let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, none0, zn, zs);
                tp.arena_mut().mk_eq_typed(tv1, lhs, zn)
            };
            let ocn_r = tp.ref_thm_concl(h.opt_case_none, ocn_s);
            let ocn1 = tp.inst_term(ocn_r, vec![(0, tv1, vn1), (1, f0, vs1)]);
            let ocn2 = tp.inst_term(ocn_r, vec![(0, tv1, vn2), (1, f0, vs2)]);
            let __sw_t20 = tp.sym(ocn2);
            let __sw_t21 = tp.sym(e2);
            let eq = tp.trans_chain(&[e1, ocn1, n1_n2, __sw_t20, __sw_t21]);
            tp.disch(&l, o_none, eq)
        };
        // Case ∃x. o = SOME x
        let ex_s_tm = {
            let vy = tp.arena_mut().mk_fvar(1, tv0);
            let sy = mk_some(tp.arena_mut(), tv0, vy);
            let eq = tp.arena_mut().mk_eq_typed(o0, vo, sy);
            mk_c_exists(tp.arena_mut(), 1, tv0, eq)
        };
        let c_some = {
            let a_ex = tp.assume(ex_s_tm);
            let a_os = tp.assume(o_some);
            let hs_x = tp.forall_elim(&l, a_hs, vx);
            let sx_eq = tp.mp(&l, hs_x, a_os);
            let r_n1 = tp.refl(vn1);
            let r_s1 = tp.refl(vs1);
            let r_n2 = tp.refl(vn2);
            let r_s2 = tp.refl(vs2);
            let e1 = tp.app_many_eq(oc_c, &[a_os, r_n1, r_s1]);
            let e2 = tp.app_many_eq(oc_c, &[a_os, r_n2, r_s2]);
            let ocs_s = {
                let zx = tp.arena_mut().mk_fvar(0, tv0);
                let zn = tp.arena_mut().mk_fvar(1, tv1);
                let zs = tp.arena_mut().mk_fvar(2, f0);
                let zsx = mk_some(tp.arena_mut(), tv0, zx);
                let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, zsx, zn, zs);
                let rhs = tp.arena_mut().mk_app(zs, zx);
                tp.arena_mut().mk_eq_typed(tv1, lhs, rhs)
            };
            let ocs_r = tp.ref_thm_concl(h.opt_case_some, ocs_s);
            let ocs1 = tp.inst_term(ocs_r, vec![(0, tv0, vx), (1, tv1, vn1), (2, f0, vs1)]);
            let ocs2 = tp.inst_term(ocs_r, vec![(0, tv0, vx), (1, tv1, vn2), (2, f0, vs2)]);
            let __sw_t22 = tp.sym(ocs2);
            let __sw_t23 = tp.sym(e2);
            let eq = tp.trans_chain(&[e1, ocs1, sx_eq, __sw_t22, __sw_t23]);
            let elim = tp.exists_elim(&l, a_ex, 5, tv0, eq);
            tp.disch(&l, ex_s_tm, elim)
        };
        let res = tp.or_elim(&l, oc_cases, c_none, c_some);
        tp.disch_many(&l, &[h_none, h_some], res)
    })?;

    // ---- 3. Nat PRED0, NAT_REC, Cases ----
    let mk_pred0_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(a);
        let is_z = a.mk_eq_typed(nat, vn, nz);
        let pn = mk_nat_pred(a, vn);
        let body = mk_c_cond(a, nat, is_z, nz, pn);
        mk_lam(a, 0, nat, body)
    };
    h.nat_pred0_def =
        admit_or_reuse_def_const(core, C_NAT_PRED0, 0, register_nat_arith_sigs, mk_pred0_rhs)?;
    h.nat_pred0_unfold = admit_unfold_eq(
        core,
        C_NAT_PRED0,
        0,
        h.nat_pred0_def,
        |a| vec![ty_nat(a)],
        register_nat_arith_sigs,
        mk_pred0_rhs,
    )?;
    h.nat_pred0_zero = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vn = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_pred0(tp.arena_mut(), vn);
        let is_z = tp.arena_mut().mk_eq_typed(nat, vn, nz);
        let pn = mk_nat_pred(tp.arena_mut(), vn);
        let rhs = mk_c_cond(tp.arena_mut(), nat, is_z, nz, pn);
        let __sw_t24 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let unf = tp.ref_thm_concl(h.nat_pred0_unfold, __sw_t24);
        let u0 = tp.inst_term(unf, vec![(0, nat, nz)]);
        let rz = tp.refl(nz);
        let eq_t = eq_to_true_step(tp, &l, rz);
        let pnz = mk_nat_pred(tp.arena_mut(), nz);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![nat]);
        let r_nz = tp.refl(nz);
        let r_pnz = tp.refl(pnz);
        let c_eq = tp.app_many_eq(cond_c, &[eq_t, r_nz, r_pnz]);
        let ct = tp.cond_true_step(&l, nat, nz, pnz);
        tp.trans_chain(&[u0, c_eq, ct])
    })?;
    h.nat_pred0_suc = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vn = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let lhs = mk_nat_pred0(tp.arena_mut(), vn);
        let is_z = tp.arena_mut().mk_eq_typed(nat, vn, nz);
        let pn = mk_nat_pred(tp.arena_mut(), vn);
        let rhs = mk_c_cond(tp.arena_mut(), nat, is_z, nz, pn);
        let __sw_t25 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let unf = tp.ref_thm_concl(h.nat_pred0_unfold, __sw_t25);
        let us = tp.inst_term(unf, vec![(0, nat, sn)]);
        let neq = nat_suc_neq_zero_step(tp, &nl, vn);
        let eq_f = not_to_eq_false(tp, &l, neq);
        let psn = mk_nat_pred(tp.arena_mut(), sn);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![nat]);
        let r_nz = tp.refl(nz);
        let r_psn = tp.refl(psn);
        let c_eq = tp.app_many_eq(cond_c, &[eq_f, r_nz, r_psn]);
        let cf = tp.cond_false_step(&l, nat, nz, psn);
        let ps = nat_pred_suc_step(tp, &nl, vn);
        tp.trans_chain(&[us, c_eq, cf, ps])
    })?;

    // nat_cases_zero_or_suc: (n = 0) ∨ (∃k. n = S k)
    h.nat_cases_zero_or_suc = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vn = tp.arena_mut().mk_fvar(0, nat);
        let vk = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let mk_body = |a: &mut HolArena, x: TermId| -> TermId {
            let xz = a.mk_eq_typed(nat, x, nz);
            let sk = mk_nat_suc(a, vk);
            let xsk = a.mk_eq_typed(nat, x, sk);
            let ex = mk_c_exists(a, 1, nat, xsk);
            mk_c_or(a, xz, ex)
        };
        let pred = {
            let body = mk_body(tp.arena_mut(), vn);
            mk_lam(tp.arena_mut(), 0, nat, body)
        };
        let base = {
            let rz = tp.refl(nz);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let zsk = tp.arena_mut().mk_eq_typed(nat, nz, sk);
            let ex = mk_c_exists(tp.arena_mut(), 1, nat, zsk);
            tp.or_intro_l(&l, rz, ex)
        };
        let vm = tp.arena_mut().mk_fvar(2, nat);
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let pm_app = tp.arena_mut().mk_app(pred, vm);
        let r_sm = tp.refl(sm);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let sm_sk = tp.arena_mut().mk_eq_typed(nat, sm, sk);
        let ex_pred = mk_lam(tp.arena_mut(), 1, nat, sm_sk);
        let th_ex = tp.exists_intro(&l, nat, ex_pred, vm, r_sm);
        let sm_z = tp.arena_mut().mk_eq_typed(nat, sm, nz);
        let th_or = tp.or_intro_r(&l, sm_z, th_ex);
        let b_sm = tp.beta(pred, sm);
        let psm_app = tp.eq_mp_rev(b_sm, th_or);
        let __sw_t26 = tp.disch(&l, pm_app, psm_app);
        let step = tp.forall_intro(&l, 2, nat, __sw_t26);
        let all = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, all, vn)
    })?;

    // NAT_REC_REL & NAT_REC (primitive recursion over Nat)
    let mk_nat_rec_rel_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let a_a = a.ty_fun(tv0, tv0);
        let fty = a.ty_fun(nat, a_a);
        let a_b = a.ty_fun(tv0, b);
        let rty = a.ty_fun(nat, a_b);
        let vz = a.mk_fvar(0, tv0);
        let vf = a.mk_fvar(1, fty);
        let vn = a.mk_fvar(2, nat);
        let vv = a.mk_fvar(3, tv0);
        let vr = a.mk_fvar(4, rty);
        let vk = a.mk_fvar(5, nat);
        let vy = a.mk_fvar(6, tv0);
        let nz = mk_nat_zero(a);
        let r_z = mk_app2(a, vr, nz, vz);
        let r_ky = mk_app2(a, vr, vk, vy);
        let sk = mk_nat_suc(a, vk);
        let fky = mk_app2(a, vf, vk, vy);
        let r_sk = mk_app2(a, vr, sk, fky);
        let imp_k = mk_c_imp(a, r_ky, r_sk);
        let all_y = mk_c_forall(a, 6, tv0, imp_k);
        let step = mk_c_forall(a, 5, nat, all_y);
        let r_nv = mk_app2(a, vr, vn, vv);
        let i2 = mk_c_imp(a, step, r_nv);
        let i1 = mk_c_imp(a, r_z, i2);
        let body = mk_c_forall(a, 4, rty, i1);
        mk_lam_many(a, &[(0, tv0), (1, fty), (2, nat), (3, tv0)], body)
    };
    let mk_nat_rec_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let a_a = a.ty_fun(tv0, tv0);
        let fty = a.ty_fun(nat, a_a);
        let vz = a.mk_fvar(0, tv0);
        let vf = a.mk_fvar(1, fty);
        let vn = a.mk_fvar(2, nat);
        let vv = a.mk_fvar(3, tv0);
        let rr = a.mk_const(C_NAT_REC_REL, vec![tv0]);
        let app = mk_app_many(a, rr, &[vz, vf, vn, vv]);
        let pred = mk_lam(a, 3, tv0, app);
        let ch = a.mk_const(CONST_CHOICE, vec![tv0]);
        let body = a.mk_app(ch, pred);
        mk_lam_many(a, &[(0, tv0), (1, fty), (2, nat)], body)
    };
    h.nat_rec_rel_def = admit_or_reuse_def_const(
        core,
        C_NAT_REC_REL,
        1,
        register_nat_arith_sigs,
        mk_nat_rec_rel_rhs,
    )?;
    h.nat_rec_rel_unfold = admit_unfold_eq(
        core,
        C_NAT_REC_REL,
        1,
        h.nat_rec_rel_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            let a_a = a.ty_fun(tv0, tv0);
            let fty = a.ty_fun(nat, a_a);
            vec![tv0, fty, nat, tv0]
        },
        register_nat_arith_sigs,
        mk_nat_rec_rel_rhs,
    )?;
    h.nat_rec_def =
        admit_or_reuse_def_const(core, C_NAT_REC, 1, register_nat_arith_sigs, mk_nat_rec_rhs)?;
    h.nat_rec_unfold = admit_unfold_eq(
        core,
        C_NAT_REC,
        1,
        h.nat_rec_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            let a_a = a.ty_fun(tv0, tv0);
            let fty = a.ty_fun(nat, a_a);
            vec![tv0, fty, nat]
        },
        register_nat_arith_sigs,
        mk_nat_rec_rhs,
    )?;

    let mk_rr_unf_schema = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let a_a = a.ty_fun(tv0, tv0);
        let fty = a.ty_fun(nat, a_a);
        let a_b = a.ty_fun(tv0, b);
        let rty = a.ty_fun(nat, a_b);
        let vz = a.mk_fvar(0, tv0);
        let vf = a.mk_fvar(1, fty);
        let vn = a.mk_fvar(2, nat);
        let vv = a.mk_fvar(3, tv0);
        let vr = a.mk_fvar(4, rty);
        let vk = a.mk_fvar(5, nat);
        let vy = a.mk_fvar(6, tv0);
        let rr = a.mk_const(C_NAT_REC_REL, vec![tv0]);
        let lhs = mk_app_many(a, rr, &[vz, vf, vn, vv]);
        let nz = mk_nat_zero(a);
        let r_z = mk_app2(a, vr, nz, vz);
        let r_ky = mk_app2(a, vr, vk, vy);
        let sk = mk_nat_suc(a, vk);
        let fky = mk_app2(a, vf, vk, vy);
        let r_sk = mk_app2(a, vr, sk, fky);
        let imp_k = mk_c_imp(a, r_ky, r_sk);
        let all_y = mk_c_forall(a, 6, tv0, imp_k);
        let step = mk_c_forall(a, 5, nat, all_y);
        let r_nv = mk_app2(a, vr, vn, vv);
        let i2 = mk_c_imp(a, step, r_nv);
        let i1 = mk_c_imp(a, r_z, i2);
        let rhs = mk_c_forall(a, 4, rty, i1);
        a.mk_eq_typed(b, lhs, rhs)
    };

    h.nat_rec_rel_zero = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let tv0 = tp.arena_mut().ty_var(0);
        let a_a = tp.arena_mut().ty_fun(tv0, tv0);
        let fty = tp.arena_mut().ty_fun(nat, a_a);
        let a_b = tp.arena_mut().ty_fun(tv0, b);
        let rty = tp.arena_mut().ty_fun(nat, a_b);
        let vz = tp.arena_mut().mk_fvar(0, tv0);
        let vf = tp.arena_mut().mk_fvar(1, fty);
        let vr = tp.arena_mut().mk_fvar(4, rty);
        let vk = tp.arena_mut().mk_fvar(5, nat);
        let vy = tp.arena_mut().mk_fvar(6, tv0);
        let nz = mk_nat_zero(tp.arena_mut());
        let r_z = mk_app2(tp.arena_mut(), vr, nz, vz);
        let r_ky = mk_app2(tp.arena_mut(), vr, vk, vy);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let fky = mk_app2(tp.arena_mut(), vf, vk, vy);
        let r_sk = mk_app2(tp.arena_mut(), vr, sk, fky);
        let imp_k = mk_c_imp(tp.arena_mut(), r_ky, r_sk);
        let all_y = mk_c_forall(tp.arena_mut(), 6, tv0, imp_k);
        let step = mk_c_forall(tp.arena_mut(), 5, nat, all_y);
        let a_rz = tp.assume(r_z);
        let d = tp.disch_many(&l, &[r_z, step], a_rz);
        let all_r = tp.forall_intro(&l, 4, rty, d);
        let schema = mk_rr_unf_schema(tp.arena_mut());
        let __sw_t27 = tp.ref_thm_concl(h.nat_rec_rel_unfold, schema);
        let u = tp.inst_term(__sw_t27, vec![(2, nat, nz), (3, tv0, vz)],);
        tp.eq_mp_rev(u, all_r)
    })?;

    h.nat_rec_rel_suc = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let tv0 = tp.arena_mut().ty_var(0);
        let a_a = tp.arena_mut().ty_fun(tv0, tv0);
        let fty = tp.arena_mut().ty_fun(nat, a_a);
        let a_b = tp.arena_mut().ty_fun(tv0, b);
        let rty = tp.arena_mut().ty_fun(nat, a_b);
        let vz = tp.arena_mut().mk_fvar(0, tv0);
        let vf = tp.arena_mut().mk_fvar(1, fty);
        let vn = tp.arena_mut().mk_fvar(2, nat);
        let vv = tp.arena_mut().mk_fvar(3, tv0);
        let vr = tp.arena_mut().mk_fvar(4, rty);
        let vk = tp.arena_mut().mk_fvar(5, nat);
        let vy = tp.arena_mut().mk_fvar(6, tv0);
        let nz = mk_nat_zero(tp.arena_mut());
        let rr = tp.arena_mut().mk_const(C_NAT_REC_REL, vec![tv0]);
        let hyp = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vn, vv]);
        let r_z = mk_app2(tp.arena_mut(), vr, nz, vz);
        let r_ky = mk_app2(tp.arena_mut(), vr, vk, vy);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let fky = mk_app2(tp.arena_mut(), vf, vk, vy);
        let r_sk = mk_app2(tp.arena_mut(), vr, sk, fky);
        let imp_k = mk_c_imp(tp.arena_mut(), r_ky, r_sk);
        let all_y = mk_c_forall(tp.arena_mut(), 6, tv0, imp_k);
        let step = mk_c_forall(tp.arena_mut(), 5, nat, all_y);
        let schema = mk_rr_unf_schema(tp.arena_mut());
        let u_r = tp.ref_thm_concl(h.nat_rec_rel_unfold, schema);
        let a_h = tp.assume(hyp);
        let all_h = tp.eq_mp(u_r, a_h);
        let i_r = tp.forall_elim(&l, all_h, vr);
        let a_rz = tp.assume(r_z);
        let a_st = tp.assume(step);
        let r_nv = tp.mp_many(&l, i_r, &[a_rz, a_st]);
        let st_nv = tp.forall_elim_many(&l, a_st, &[vn, vv]);
        let r_sn = tp.mp(&l, st_nv, r_nv);
        let d = tp.disch_many(&l, &[r_z, step], r_sn);
        let all_r = tp.forall_intro(&l, 4, rty, d);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let fnv = mk_app2(tp.arena_mut(), vf, vn, vv);
        let u_s = tp.inst_term(u_r, vec![(2, nat, sn), (3, tv0, fnv)]);
        let res = tp.eq_mp_rev(u_s, all_r);
        tp.disch(&l, hyp, res)
    })?;

    h.nat_rec_rel_ex = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let tv0 = tp.arena_mut().ty_var(0);
        let a_a = tp.arena_mut().ty_fun(tv0, tv0);
        let fty = tp.arena_mut().ty_fun(nat, a_a);
        let vz = tp.arena_mut().mk_fvar(0, tv0);
        let vf = tp.arena_mut().mk_fvar(1, fty);
        let vn = tp.arena_mut().mk_fvar(2, nat);
        let vv = tp.arena_mut().mk_fvar(3, tv0);
        let nz = mk_nat_zero(tp.arena_mut());
        let rr = tp.arena_mut().mk_const(C_NAT_REC_REL, vec![tv0]);
        let rr_nv = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vn, vv]);
        let ex_v = mk_c_exists(tp.arena_mut(), 3, tv0, rr_nv);
        let pred = mk_lam(tp.arena_mut(), 2, nat, ex_v);

        let base = {
            let rr_zz = mk_app_many(tp.arena_mut(), rr, &[vz, vf, nz, vz]);
            let th_z = tp.ref_thm_concl(h.nat_rec_rel_zero, rr_zz);
            let rr_zv = mk_app_many(tp.arena_mut(), rr, &[vz, vf, nz, vv]);
            let p_v = mk_lam(tp.arena_mut(), 3, tv0, rr_zv);
            tp.exists_intro(&l, tv0, p_v, vz, th_z)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk_app);
        let b_pk = tp.beta(pred, vk);
        let ex_k = tp.eq_mp(b_pk, a_pk);
        let rr_kv = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vk, vv]);
        let a_kv = tp.assume(rr_kv);
        let suc_s = {
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let fnv = mk_app2(tp.arena_mut(), vf, vn, vv);
            let lhs = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vn, vv]);
            let rhs = mk_app_many(tp.arena_mut(), rr, &[vz, vf, sn, fnv]);
            mk_c_imp(tp.arena_mut(), lhs, rhs)
        };
        let __sw_t28 = tp.ref_thm_concl(h.nat_rec_rel_suc, suc_s);
        let suc_i = tp.inst_term(__sw_t28, vec![(2, nat, vk)]);
        let th_sk = tp.mp(&l, suc_i, a_kv);
        let fkv = mk_app2(tp.arena_mut(), vf, vk, vv);
        let rr_skv = mk_app_many(tp.arena_mut(), rr, &[vz, vf, sk, vv]);
        let p_skv = mk_lam(tp.arena_mut(), 3, tv0, rr_skv);
        let ex_sk = tp.exists_intro(&l, tv0, p_skv, fkv, th_sk);
        let ex_el = tp.exists_elim(&l, ex_k, 3, tv0, ex_sk);
        let b_psk = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(b_psk, ex_el);
        let __sw_t29 = tp.disch(&l, pk_app, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t29);
        nat_ind_step(tp, &nl, pred, base, step)
    })?;

    h.nat_rec_rel_inv = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let tv0 = tp.arena_mut().ty_var(0);
        let a_a = tp.arena_mut().ty_fun(tv0, tv0);
        let fty = tp.arena_mut().ty_fun(nat, a_a);
        let vz = tp.arena_mut().mk_fvar(0, tv0);
        let vf = tp.arena_mut().mk_fvar(1, fty);
        let vn = tp.arena_mut().mk_fvar(2, nat);
        let vv = tp.arena_mut().mk_fvar(3, tv0);
        let vk = tp.arena_mut().mk_fvar(5, nat);
        let vy = tp.arena_mut().mk_fvar(6, tv0);
        let vkp = tp.arena_mut().mk_fvar(7, nat);
        let vyp = tp.arena_mut().mk_fvar(8, tv0);
        let nz = mk_nat_zero(tp.arena_mut());
        let rr = tp.arena_mut().mk_const(C_NAT_REC_REL, vec![tv0]);

        let mk_inv = |a: &mut HolArena, k: TermId, y: TermId| -> TermId {
            let r_ky = mk_app_many(a, rr, &[vz, vf, k, y]);
            let kz = a.mk_eq_typed(nat, k, nz);
            let yz = a.mk_eq_typed(tv0, y, vz);
            let p0 = mk_c_imp(a, kz, yz);
            let fkyp = mk_app2(a, vf, vkp, vyp);
            let y_eq = a.mk_eq_typed(tv0, y, fkyp);
            let r_kp = mk_app_many(a, rr, &[vz, vf, vkp, vyp]);
            let __sw_a4 = mk_c_and(a, y_eq, r_kp);
            let ex_y = mk_c_exists(a, 8, tv0, __sw_a4);
            let skp = mk_nat_suc(a, vkp);
            let k_skp = a.mk_eq_typed(nat, k, skp);
            let __sw_a5 = mk_c_imp(a, k_skp, ex_y);
            let p1 = mk_c_forall(a, 7, nat, __sw_a5);
            let __sw_a6 = mk_c_and(a, p0, p1);
            mk_c_and(a, r_ky, __sw_a6)
        };
        let inv_rel = {
            let body = mk_inv(tp.arena_mut(), vk, vy);
            mk_lam_many(tp.arena_mut(), &[(5, nat), (6, tv0)], body)
        };
        let rr_zz = mk_app_many(tp.arena_mut(), rr, &[vz, vf, nz, vz]);
        let th_rr_z = tp.ref_thm_concl(h.nat_rec_rel_zero, rr_zz);

        let base_th = {
            let z_eq_z = tp.arena_mut().mk_eq_typed(nat, nz, nz);
            let r_vz = tp.refl(vz);
            let p0 = tp.disch(&l, z_eq_z, r_vz);
            let skp = mk_nat_suc(tp.arena_mut(), vkp);
            let z_skp = tp.arena_mut().mk_eq_typed(nat, nz, skp);
            let a_zs = tp.assume(z_skp);
            let skp_z = tp.sym(a_zs);
            let neq = nat_suc_neq_zero_step(tp, &nl, vkp);
            let f = tp.not_elim(&l, neq, skp_z);
            let ex_target = {
                let a = tp.arena_mut();
                let fkyp = mk_app2(a, vf, vkp, vyp);
                let y_eq = a.mk_eq_typed(tv0, vz, fkyp);
                let r_kp = mk_app_many(a, rr, &[vz, vf, vkp, vyp]);
                let conj = mk_c_and(a, y_eq, r_kp);
                mk_c_exists(a, 8, tv0, conj)
            };
            let th_ex = tp.false_elim(&l, f, ex_target);
            let __sw_t30 = tp.disch(&l, z_skp, th_ex);
            let p1 = tp.forall_intro(&l, 7, nat, __sw_t30);
            let p01 = tp.conj(&l, p0, p1);
            let body = tp.conj(&l, th_rr_z, p01);
            let b_zz = tp.beta_n(inv_rel, &[nz, vz]);
            tp.eq_mp_rev(b_zz, body)
        };
        let step_th = {
            let app_ky = mk_app2(tp.arena_mut(), inv_rel, vk, vy);
            let a_ky = tp.assume(app_ky);
            let b_ky = tp.beta_n(inv_rel, &[vk, vy]);
            let ky_body = tp.eq_mp(b_ky, a_ky);
            let r_ky = tp.conj_l(&l, ky_body);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let fky = mk_app2(tp.arena_mut(), vf, vk, vy);
            let suc_s = {
                let sn = mk_nat_suc(tp.arena_mut(), vn);
                let fnv = mk_app2(tp.arena_mut(), vf, vn, vv);
                let lhs = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vn, vv]);
                let rhs = mk_app_many(tp.arena_mut(), rr, &[vz, vf, sn, fnv]);
                mk_c_imp(tp.arena_mut(), lhs, rhs)
            };
            let __sw_t31 = tp.ref_thm_concl(h.nat_rec_rel_suc, suc_s);
            let suc_i = tp.inst_term(__sw_t31, vec![(2, nat, vk), (3, tv0, vy)],);
            let r_sky = tp.mp(&l, suc_i, r_ky);
            // p0: S k = 0 -> ...
            let sk_z = tp.arena_mut().mk_eq_typed(nat, sk, nz);
            let a_skz = tp.assume(sk_z);
            let neq = nat_suc_neq_zero_step(tp, &nl, vk);
            let f = tp.not_elim(&l, neq, a_skz);
            let target0 = tp.arena_mut().mk_eq_typed(tv0, fky, vz);
            let __sw_t32 = tp.false_elim(&l, f, target0);
            let p0 = tp.disch(&l, sk_z, __sw_t32);
            // p1: ∀k'. S k = S k' -> ∃y'. f k y = f k' y' ∧ RR z f k' y'
            let skp = mk_nat_suc(tp.arena_mut(), vkp);
            let sk_skp = tp.arena_mut().mk_eq_typed(nat, sk, skp);
            let a_skskp = tp.assume(sk_skp);
            let k_eq_kp = nat_suc_inj_step(tp, &nl, a_skskp);
            let fk_eq = {
                let v40 = tp.arena_mut().mk_fvar(40, nat);
                let fk_tm = mk_app2(tp.arena_mut(), vf, v40, vy);
                let tmpl = tp.arena_mut().mk_eq_typed(tv0, fky, fk_tm);
                let r_fky = tp.refl(fky);
                tp.subst_thm(40, nat, tmpl, k_eq_kp, r_fky)
            };
            let r_kpy = {
                let v40 = tp.arena_mut().mk_fvar(40, nat);
                let tmpl = mk_app_many(tp.arena_mut(), rr, &[vz, vf, v40, vy]);
                tp.subst_thm(40, nat, tmpl, k_eq_kp, r_ky)
            };
            let w_conj = tp.conj(&l, fk_eq, r_kpy);
            let ex_pred = {
                let a = tp.arena_mut();
                let fkyp = mk_app2(a, vf, vkp, vyp);
                let eq_y = a.mk_eq_typed(tv0, fky, fkyp);
                let r_kp = mk_app_many(a, rr, &[vz, vf, vkp, vyp]);
                let conj = mk_c_and(a, eq_y, r_kp);
                mk_lam(a, 8, tv0, conj)
            };
            let th_ex = tp.exists_intro(&l, tv0, ex_pred, vy, w_conj);
            let __sw_t33 = tp.disch(&l, sk_skp, th_ex);
            let p1 = tp.forall_intro(&l, 7, nat, __sw_t33);
            let p01 = tp.conj(&l, p0, p1);
            let body = tp.conj(&l, r_sky, p01);
            let b_sky = tp.beta_n(inv_rel, &[sk, fky]);
            let app_sky = tp.eq_mp_rev(b_sky, body);
            let d = tp.disch(&l, app_ky, app_sky);
            tp.forall_intro_many(&l, &[(5, nat), (6, tv0)], d)
        };
        let hyp = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vn, vv]);
        let a_h = tp.assume(hyp);
        let schema = mk_rr_unf_schema(tp.arena_mut());
        let __sw_t34 = tp.ref_thm_concl(h.nat_rec_rel_unfold, schema);
        let all_h = tp.eq_mp(__sw_t34, a_h);
        let i_rel = tp.forall_elim(&l, all_h, inv_rel);
        let app_nv = tp.mp_many(&l, i_rel, &[base_th, step_th]);
        let b_nv = tp.beta_n(inv_rel, &[vn, vv]);
        let full = tp.eq_mp(b_nv, app_nv);
        let inv_part = tp.conj_r(&l, full);
        tp.disch(&l, hyp, inv_part)
    })?;

    h.nat_rec_rel_uniq = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let tv0 = tp.arena_mut().ty_var(0);
        let a_a = tp.arena_mut().ty_fun(tv0, tv0);
        let fty = tp.arena_mut().ty_fun(nat, a_a);
        let vz = tp.arena_mut().mk_fvar(0, tv0);
        let vf = tp.arena_mut().mk_fvar(1, fty);
        let vn = tp.arena_mut().mk_fvar(2, nat);
        let vv1 = tp.arena_mut().mk_fvar(11, tv0);
        let vv2 = tp.arena_mut().mk_fvar(12, tv0);
        let nz = mk_nat_zero(tp.arena_mut());
        let rr = tp.arena_mut().mk_const(C_NAT_REC_REL, vec![tv0]);
        let inv_schema = {
            let a = tp.arena_mut();
            let vv = a.mk_fvar(3, tv0);
            let vkp = a.mk_fvar(7, nat);
            let vyp = a.mk_fvar(8, tv0);
            let hyp = mk_app_many(a, rr, &[vz, vf, vn, vv]);
            let kz = a.mk_eq_typed(nat, vn, nz);
            let yz = a.mk_eq_typed(tv0, vv, vz);
            let p0 = mk_c_imp(a, kz, yz);
            let fkyp = mk_app2(a, vf, vkp, vyp);
            let y_eq = a.mk_eq_typed(tv0, vv, fkyp);
            let r_kp = mk_app_many(a, rr, &[vz, vf, vkp, vyp]);
            let __sw_a7 = mk_c_and(a, y_eq, r_kp);
            let ex_y = mk_c_exists(a, 8, tv0, __sw_a7);
            let skp = mk_nat_suc(a, vkp);
            let k_skp = a.mk_eq_typed(nat, vn, skp);
            let __sw_a8 = mk_c_imp(a, k_skp, ex_y);
            let p1 = mk_c_forall(a, 7, nat, __sw_a8);
            let rhs = mk_c_and(a, p0, p1);
            mk_c_imp(a, hyp, rhs)
        };
        let inv_r = tp.ref_thm_concl(h.nat_rec_rel_inv, inv_schema);

        let pred = {
            let a = tp.arena_mut();
            let h1 = mk_app_many(a, rr, &[vz, vf, vn, vv1]);
            let h2 = mk_app_many(a, rr, &[vz, vf, vn, vv2]);
            let eq = a.mk_eq_typed(tv0, vv1, vv2);
            let i2 = mk_c_imp(a, h2, eq);
            let i1 = mk_c_imp(a, h1, i2);
            let body = mk_forall_many(a, &[(11, tv0), (12, tv0)], i1);
            mk_lam(a, 2, nat, body)
        };
        let base = {
            let h1 = mk_app_many(tp.arena_mut(), rr, &[vz, vf, nz, vv1]);
            let h2 = mk_app_many(tp.arena_mut(), rr, &[vz, vf, nz, vv2]);
            let a1 = tp.assume(h1);
            let a2 = tp.assume(h2);
            let i1 = tp.inst_term(inv_r, vec![(2, nat, nz), (3, tv0, vv1)]);
            let i2 = tp.inst_term(inv_r, vec![(2, nat, nz), (3, tv0, vv2)]);
            let __sw_t35 = tp.mp(&l, i1, a1);
            let p1 = tp.conj_l(&l, __sw_t35);
            let __sw_t36 = tp.mp(&l, i2, a2);
            let p2 = tp.conj_l(&l, __sw_t36);
            let rz = tp.refl(nz);
            let e1 = tp.mp(&l, p1, rz);
            let e2 = tp.mp(&l, p2, rz);
            let __sw_t37 = tp.sym(e2);
            let eq = tp.trans(e1, __sw_t37);
            let __sw_t38 = tp.disch_many(&l, &[h1, h2], eq);
            tp.forall_intro_many(&l, &[(11, tv0), (12, tv0)], __sw_t38)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk_app);
        let __sw_t39 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t39, a_pk);
        let h1 = mk_app_many(tp.arena_mut(), rr, &[vz, vf, sk, vv1]);
        let h2 = mk_app_many(tp.arena_mut(), rr, &[vz, vf, sk, vv2]);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let i1 = tp.inst_term(inv_r, vec![(2, nat, sk), (3, tv0, vv1)]);
        let i2 = tp.inst_term(inv_r, vec![(2, nat, sk), (3, tv0, vv2)]);
        let __sw_t40 = tp.mp(&l, i1, a1);
        let p1 = tp.conj_r(&l, __sw_t40);
        let __sw_t41 = tp.mp(&l, i2, a2);
        let p2 = tp.conj_r(&l, __sw_t41);
        let r_sk = tp.refl(sk);
        let __sw_t42 = tp.forall_elim(&l, p1, vk);
        let ex1 = tp.mp(&l, __sw_t42, r_sk);
        let __sw_t43 = tp.forall_elim(&l, p2, vk);
        let ex2 = tp.mp(&l, __sw_t43, r_sk);
        let vy1 = tp.arena_mut().mk_fvar(13, tv0);
        let vy2 = tp.arena_mut().mk_fvar(14, tv0);
        let fky1 = mk_app2(tp.arena_mut(), vf, vk, vy1);
        let fky2 = mk_app2(tp.arena_mut(), vf, vk, vy2);
        let c1 = {
            let eq1 = tp.arena_mut().mk_eq_typed(tv0, vv1, fky1);
            let r1 = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vk, vy1]);
            mk_c_and(tp.arena_mut(), eq1, r1)
        };
        let c2 = {
            let eq2 = tp.arena_mut().mk_eq_typed(tv0, vv2, fky2);
            let r2 = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vk, vy2]);
            mk_c_and(tp.arena_mut(), eq2, r2)
        };
        let ac1 = tp.assume(c1);
        let ac2 = tp.assume(c2);
        let e1 = tp.conj_l(&l, ac1);
        let r1 = tp.conj_r(&l, ac1);
        let e2 = tp.conj_l(&l, ac2);
        let r2 = tp.conj_r(&l, ac2);
        let ih_i = tp.forall_elim_many(&l, ih, &[vy1, vy2]);
        let y_eq = tp.mp_many(&l, ih_i, &[r1, r2]);
        let fk = tp.arena_mut().mk_app(vf, vk);
        let f_eq = tp.app_eq(fk, y_eq);
        let __sw_t44 = tp.sym(e2);
        let v_eq = tp.trans_chain(&[e1, f_eq, __sw_t44]);
        let el2 = tp.exists_elim(&l, ex2, 14, tv0, v_eq);
        let el1 = tp.exists_elim(&l, ex1, 13, tv0, el2);
        let __sw_t45 = tp.disch_many(&l, &[h1, h2], el1);
        let all_step = tp.forall_intro_many(&l, &[(11, tv0), (12, tv0)], __sw_t45);
        let b_psk = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(b_psk, all_step);
        let __sw_t46 = tp.disch(&l, pk_app, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t46);
        nat_ind_step(tp, &nl, pred, base, step)
    })?;

    // Helper: prove NAT_REC z f n = r from NAT_REC_REL z f n r
    let prove_nat_rec_eq =
        |tp: &mut TheoryProof<'_>, n_tm: TermId, r_tm: TermId, th_rel: Step| -> Step {
            let nat = ty_nat(tp.arena_mut());
            let tv0 = tp.arena_mut().ty_var(0);
            let a_a = tp.arena_mut().ty_fun(tv0, tv0);
            let fty = tp.arena_mut().ty_fun(nat, a_a);
            let vz = tp.arena_mut().mk_fvar(0, tv0);
            let vf = tp.arena_mut().mk_fvar(1, fty);
            let vn = tp.arena_mut().mk_fvar(2, nat);
            let vv = tp.arena_mut().mk_fvar(3, tv0);
            let rr = tp.arena_mut().mk_const(C_NAT_REC_REL, vec![tv0]);

            // 1. Show RR z f n (NAT_REC z f n) via choice + ex
            let ex_s = {
                let a = tp.arena_mut();
                let rr_nv = mk_app_many(a, rr, &[vz, vf, vn, vv]);
                let ex_v = mk_c_exists(a, 3, tv0, rr_nv);
                mk_c_forall(a, 2, nat, ex_v)
            };
            let ex_all = tp.ref_thm_concl(h.nat_rec_rel_ex, ex_s);
            let ex_n = tp.forall_elim(&l, ex_all, n_tm);
            let rr_nv_tm = mk_app_many(tp.arena_mut(), rr, &[vz, vf, n_tm, vv]);
            let pred = mk_lam(tp.arena_mut(), 3, tv0, rr_nv_tm);
            let a_nv = tp.assume(rr_nv_tm);
            let b_v = tp.beta(pred, vv);
            let pv = tp.eq_mp_rev(b_v, a_nv);
            let ci = tp.choice_inst(&l, tv0, pred, vv);
            let p_ch = tp.mp(&l, ci, pv);
            let rec_unf_s = {
                let a = tp.arena_mut();
                let lhs = mk_nat_rec(a, tv0, vz, vf, vn);
                let __sw_a9 = mk_app_many(a, rr, &[vz, vf, vn, vv]);
                let pr = mk_lam(a, 3, tv0, __sw_a9);
                let ch = a.mk_const(CONST_CHOICE, vec![tv0]);
                let rhs = a.mk_app(ch, pr);
                a.mk_eq_typed(tv0, lhs, rhs)
            };
            let __sw_t47 = tp.ref_thm_concl(h.nat_rec_unfold, rec_unf_s);
            let rec_u = tp.inst_term(__sw_t47, vec![(2, nat, n_tm)],);
            let rec_n = mk_nat_rec(tp.arena_mut(), tv0, vz, vf, n_tm);
            let __sw_t48 = tp.sym(rec_u);
            let __sw_t49 = tp.app_eq(pred, __sw_t48);
            let p_rec = tp.eq_mp(__sw_t49, p_ch);
            let __sw_t50 = tp.beta(pred, rec_n);
            let rr_rec = tp.eq_mp(__sw_t50, p_rec);
            let th_rr_rec = tp.exists_elim(&l, ex_n, 3, tv0, rr_rec);

            // 2. Apply uniqueness
            let uniq_s = {
                let a = tp.arena_mut();
                let v1 = a.mk_fvar(11, tv0);
                let v2 = a.mk_fvar(12, tv0);
                let h1 = mk_app_many(a, rr, &[vz, vf, vn, v1]);
                let h2 = mk_app_many(a, rr, &[vz, vf, vn, v2]);
                let eq = a.mk_eq_typed(tv0, v1, v2);
                let __sw_a10 = mk_c_imp(a, h2, eq);
                let __sw_a11 = mk_c_imp(a, h1, __sw_a10);
                let body = mk_forall_many(a, &[(11, tv0), (12, tv0)], __sw_a11);
                mk_c_forall(a, 2, nat, body)
            };
            let uniq_all = tp.ref_thm_concl(h.nat_rec_rel_uniq, uniq_s);
            let u_i = tp.forall_elim_many(&l, uniq_all, &[n_tm, rec_n, r_tm]);
            tp.mp_many(&l, u_i, &[th_rr_rec, th_rel])
        };

    h.nat_rec_zero = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let tv0 = tp.arena_mut().ty_var(0);
        let a_a = tp.arena_mut().ty_fun(tv0, tv0);
        let fty = tp.arena_mut().ty_fun(nat, a_a);
        let vz = tp.arena_mut().mk_fvar(0, tv0);
        let vf = tp.arena_mut().mk_fvar(1, fty);
        let nz = mk_nat_zero(tp.arena_mut());
        let rr = tp.arena_mut().mk_const(C_NAT_REC_REL, vec![tv0]);
        let rr_zz = mk_app_many(tp.arena_mut(), rr, &[vz, vf, nz, vz]);
        let th_z = tp.ref_thm_concl(h.nat_rec_rel_zero, rr_zz);
        prove_nat_rec_eq(tp, nz, vz, th_z)
    })?;

    h.nat_rec_suc = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let tv0 = tp.arena_mut().ty_var(0);
        let a_a = tp.arena_mut().ty_fun(tv0, tv0);
        let fty = tp.arena_mut().ty_fun(nat, a_a);
        let vz = tp.arena_mut().mk_fvar(0, tv0);
        let vf = tp.arena_mut().mk_fvar(1, fty);
        let vn = tp.arena_mut().mk_fvar(2, nat);
        let vv = tp.arena_mut().mk_fvar(3, tv0);
        let rr = tp.arena_mut().mk_const(C_NAT_REC_REL, vec![tv0]);

        // Get RR z f n (NAT_REC z f n)
        let rec_n = mk_nat_rec(tp.arena_mut(), tv0, vz, vf, vn);
        let ex_s = {
            let a = tp.arena_mut();
            let rr_nv = mk_app_many(a, rr, &[vz, vf, vn, vv]);
            let __sw_a12 = mk_c_exists(a, 3, tv0, rr_nv);
            mk_c_forall(a, 2, nat, __sw_a12)
        };
        let __sw_t51 = tp.ref_thm_concl(h.nat_rec_rel_ex, ex_s);
        let ex_n = tp.forall_elim(&l, __sw_t51, vn);
        let rr_nv_tm = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vn, vv]);
        let pred = mk_lam(tp.arena_mut(), 3, tv0, rr_nv_tm);
        let a_nv = tp.assume(rr_nv_tm);
        let __sw_t52 = tp.beta(pred, vv);
        let pv = tp.eq_mp_rev(__sw_t52, a_nv);
        let __sw_t53 = tp.choice_inst(&l, tv0, pred, vv);
        let p_ch = tp.mp(&l, __sw_t53, pv);
        let rec_unf_s = {
            let a = tp.arena_mut();
            let lhs = mk_nat_rec(a, tv0, vz, vf, vn);
            let __sw_a13 = mk_app_many(a, rr, &[vz, vf, vn, vv]);
            let pr = mk_lam(a, 3, tv0, __sw_a13);
            let ch = a.mk_const(CONST_CHOICE, vec![tv0]);
            let rhs = a.mk_app(ch, pr);
            a.mk_eq_typed(tv0, lhs, rhs)
        };
        let rec_u = tp.ref_thm_concl(h.nat_rec_unfold, rec_unf_s);
        let __sw_t54 = tp.sym(rec_u);
        let __sw_t55 = tp.app_eq(pred, __sw_t54);
        let p_rec = tp.eq_mp(__sw_t55, p_ch);
        let __sw_t56 = tp.beta(pred, rec_n);
        let __sw_t57 = tp.eq_mp(__sw_t56, p_rec);
        let th_rr_rec = tp.exists_elim(&l, ex_n, 3, tv0, __sw_t57);

        // Apply nat_rec_rel_suc
        let suc_s = {
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let fnv = mk_app2(tp.arena_mut(), vf, vn, vv);
            let lhs = mk_app_many(tp.arena_mut(), rr, &[vz, vf, vn, vv]);
            let rhs = mk_app_many(tp.arena_mut(), rr, &[vz, vf, sn, fnv]);
            mk_c_imp(tp.arena_mut(), lhs, rhs)
        };
        let __sw_t58 = tp.ref_thm_concl(h.nat_rec_rel_suc, suc_s);
        let suc_i = tp.inst_term(__sw_t58, vec![(3, tv0, rec_n)]);
        let th_rr_sn = tp.mp(&l, suc_i, th_rr_rec);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let f_rec = mk_app2(tp.arena_mut(), vf, vn, rec_n);
        prove_nat_rec_eq(tp, sn, f_rec, th_rr_sn)
    })?;

    // Helper: nat_rec_zero / nat_rec_suc step instantiators
    let nat_rec_zero_step = |tp: &mut TheoryProof<'_>, ty: TypeId, base: TermId, step: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let tv0 = tp.arena_mut().ty_var(0);
        let a_a = tp.arena_mut().ty_fun(tv0, tv0);
        let fty = tp.arena_mut().ty_fun(nat, a_a);
        let vz = tp.arena_mut().mk_fvar(0, tv0);
        let vf = tp.arena_mut().mk_fvar(1, fty);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_rec(tp.arena_mut(), tv0, vz, vf, nz);
        let schema = tp.arena_mut().mk_eq_typed(tv0, lhs, vz);
        let __sw_t59 = tp.ref_thm_concl(h.nat_rec_zero, schema);
        let it = tp.inst_type(__sw_t59, vec![(0, ty)]);
        let ty_ty = tp.arena_mut().ty_fun(ty, ty);
        let fty_c = tp.arena_mut().ty_fun(nat, ty_ty);
        tp.inst_term(it, vec![(0, ty, base), (1, fty_c, step)])
    };
    let nat_rec_suc_step =
        |tp: &mut TheoryProof<'_>, ty: TypeId, base: TermId, step: TermId, n: TermId| -> Step {
            let nat = ty_nat(tp.arena_mut());
            let tv0 = tp.arena_mut().ty_var(0);
            let a_a = tp.arena_mut().ty_fun(tv0, tv0);
            let fty = tp.arena_mut().ty_fun(nat, a_a);
            let vz = tp.arena_mut().mk_fvar(0, tv0);
            let vf = tp.arena_mut().mk_fvar(1, fty);
            let vn = tp.arena_mut().mk_fvar(2, nat);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let lhs = mk_nat_rec(tp.arena_mut(), tv0, vz, vf, sn);
            let rec = mk_nat_rec(tp.arena_mut(), tv0, vz, vf, vn);
            let rhs = mk_app2(tp.arena_mut(), vf, vn, rec);
            let schema = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
            let __sw_t60 = tp.ref_thm_concl(h.nat_rec_suc, schema);
            let it = tp.inst_type(__sw_t60, vec![(0, ty)]);
            let ty_ty = tp.arena_mut().ty_fun(ty, ty);
            let fty_c = tp.arena_mut().ty_fun(nat, ty_ty);
            tp.inst_term(it, vec![(0, ty, base), (1, fty_c, step), (2, nat, n)])
        };

    // ---- 4. NAT_ADD ----
    let mk_nat_add_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let _vk = a.mk_fvar(2, nat);
        let vy = a.mk_fvar(3, nat);
        let sy = mk_nat_suc(a, vy);
        let step = mk_lam_many(a, &[(2, nat), (3, nat)], sy);
        let body = mk_nat_rec(a, nat, vn, step, vm);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    h.nat_add_def =
        admit_or_reuse_def_const(core, C_NAT_ADD, 0, register_nat_arith_sigs, mk_nat_add_rhs)?;
    h.nat_add_unfold = admit_unfold_eq(
        core,
        C_NAT_ADD,
        0,
        h.nat_add_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_nat_arith_sigs,
        mk_nat_add_rhs,
    )?;

    let ref_add_unfold = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let sy = mk_nat_suc(tp.arena_mut(), vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], sy);
        let lhs = mk_nat_add(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_rec(tp.arena_mut(), nat, v1, step, v0);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = tp.ref_thm_concl(h.nat_add_unfold, schema);
        tp.inst_term(r, vec![(0, nat, m), (1, nat, n)])
    };

    h.nat_add_zero_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let sy = mk_nat_suc(tp.arena_mut(), vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], sy);
        let u = ref_add_unfold(tp, nz, vn);
        let rz = nat_rec_zero_step(tp, nat, vn, step);
        tp.trans(u, rz)
    })?;

    h.nat_add_suc_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let sy = mk_nat_suc(tp.arena_mut(), vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], sy);
        let u1 = ref_add_unfold(tp, sm, vn);
        let rs = nat_rec_suc_step(tp, nat, vn, step, vm);
        let rec_mn = mk_nat_rec(tp.arena_mut(), nat, vn, step, vm);
        let b = tp.beta_n(step, &[vm, rec_mn]);
        let u0 = ref_add_unfold(tp, vm, vn);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t61 = tp.sym(u0);
        let s_u0 = tp.app_eq(suc_c, __sw_t61);
        tp.trans_chain(&[u1, rs, b, s_u0])
    })?;

    // Helper: ref add_zero_l / add_suc_l / add_zero_r / add_suc_r / add_comm / add_assoc
    let ref_add_zl = |tp: &mut TheoryProof<'_>, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_add(tp.arena_mut(), nz, v1);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, v1);
        let __sw_t62 = tp.ref_thm_concl(h.nat_add_zero_l, schema);
        tp.inst_term(__sw_t62, vec![(1, nat, n)])
    };
    let ref_add_sl = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let s0 = mk_nat_suc(tp.arena_mut(), v0);
        let lhs = mk_nat_add(tp.arena_mut(), s0, v1);
        let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_suc(tp.arena_mut(), a01);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t63 = tp.ref_thm_concl(h.nat_add_suc_l, schema);
        tp.inst_term(__sw_t63, vec![(0, nat, m), (1, nat, n)])
    };

    h.nat_add_zero_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_add(tp.arena_mut(), vm, nz);
        let __sw_t64 = tp.arena_mut().mk_eq_typed(nat, lhs, vm);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t64);
        let base = ref_add_zl(tp, nz);
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t65 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t65, a_pk);
        let sl = ref_add_sl(tp, vk, nz);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let s_ih = tp.app_eq(suc_c, ih);
        let res = tp.trans(sl, s_ih);
        let __sw_t66 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t66, res);
        let __sw_t67 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t67);
        let __sw_t68 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t68, vm)
    })?;

    h.nat_add_suc_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let lhs = mk_nat_add(tp.arena_mut(), vm, sn);
        let amn = mk_nat_add(tp.arena_mut(), vm, vn);
        let rhs = mk_nat_suc(tp.arena_mut(), amn);
        let __sw_t69 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t69);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let base = {
            let t1 = ref_add_zl(tp, sn);
            let __sw_t70 = ref_add_zl(tp, vn);
            let __sw_t71 = tp.app_eq(suc_c, __sw_t70);
            let t2 = tp.sym(__sw_t71);
            tp.trans(t1, t2)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t72 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t72, a_pk);
        let t1 = ref_add_sl(tp, vk, sn);
        let t2 = tp.app_eq(suc_c, ih);
        let sl_k = ref_add_sl(tp, vk, vn);
        let __sw_t73 = tp.app_eq(suc_c, sl_k);
        let t3 = tp.sym(__sw_t73);
        let res = tp.trans_chain(&[t1, t2, t3]);
        let __sw_t74 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t74, res);
        let __sw_t75 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t75);
        let __sw_t76 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t76, vm)
    })?;

    let ref_add_zr = |tp: &mut TheoryProof<'_>, m: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_add(tp.arena_mut(), v0, nz);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, v0);
        let __sw_t77 = tp.ref_thm_concl(h.nat_add_zero_r, schema);
        tp.inst_term(__sw_t77, vec![(0, nat, m)])
    };
    let ref_add_sr = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let s1 = mk_nat_suc(tp.arena_mut(), v1);
        let lhs = mk_nat_add(tp.arena_mut(), v0, s1);
        let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_suc(tp.arena_mut(), a01);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t78 = tp.ref_thm_concl(h.nat_add_suc_r, schema);
        tp.inst_term(__sw_t78, vec![(0, nat, m), (1, nat, n)])
    };

    h.nat_add_comm = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let lhs = mk_nat_add(tp.arena_mut(), vm, vn);
        let rhs = mk_nat_add(tp.arena_mut(), vn, vm);
        let __sw_t79 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t79);
        let __sw_t80 = ref_add_zr(tp, vn);
        let __sw_t81 = ref_add_zl(tp, vn);
        let __sw_t82 = tp.sym(__sw_t80);
        let base = tp.trans(__sw_t81, __sw_t82);
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t83 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t83, a_pk);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let t1 = ref_add_sl(tp, vk, vn);
        let t2 = tp.app_eq(suc_c, ih);
        let __sw_t84 = ref_add_sr(tp, vn, vk);
        let t3 = tp.sym(__sw_t84);
        let res = tp.trans_chain(&[t1, t2, t3]);
        let __sw_t85 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t85, res);
        let __sw_t86 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t86);
        let __sw_t87 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t87, vm)
    })?;

    h.nat_add_assoc = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let vd = tp.arena_mut().mk_fvar(2, nat);
        let a01 = mk_nat_add(tp.arena_mut(), vm, vn);
        let lhs = mk_nat_add(tp.arena_mut(), a01, vd);
        let a12 = mk_nat_add(tp.arena_mut(), vn, vd);
        let rhs = mk_nat_add(tp.arena_mut(), vm, a12);
        let __sw_t88 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t88);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let base = {
            let r_vd = tp.refl(vd);
            let __sw_t89 = ref_add_zl(tp, vn);
            let t1 = tp.app2_eq(add_c, __sw_t89, r_vd);
            let __sw_t90 = ref_add_zl(tp, a12);
            let t2 = tp.sym(__sw_t90);
            tp.trans(t1, t2)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t91 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t91, a_pk);
        let akn = mk_nat_add(tp.arena_mut(), vk, vn);
        let r_vd = tp.refl(vd);
        let __sw_t92 = ref_add_sl(tp, vk, vn);
        let t1 = tp.app2_eq(add_c, __sw_t92, r_vd);
        let t2 = ref_add_sl(tp, akn, vd);
        let t3 = tp.app_eq(suc_c, ih);
        let __sw_t93 = ref_add_sl(tp, vk, a12);
        let t4 = tp.sym(__sw_t93);
        let res = tp.trans_chain(&[t1, t2, t3, t4]);
        let __sw_t94 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t94, res);
        let __sw_t95 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t95);
        let __sw_t96 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t96, vm)
    })?;

    h.nat_add_cancel_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let va = tp.arena_mut().mk_fvar(1, nat);
        let vb = tp.arena_mut().mk_fvar(2, nat);
        let mk_p = |a: &mut HolArena, m: TermId| -> TermId {
            let ma = mk_nat_add(a, m, va);
            let mb = mk_nat_add(a, m, vb);
            let hyp = a.mk_eq_typed(nat, ma, mb);
            let eq = a.mk_eq_typed(nat, va, vb);
            mk_c_imp(a, hyp, eq)
        };
        let pred = {
            let body = mk_p(tp.arena_mut(), vm);
            mk_lam(tp.arena_mut(), 0, nat, body)
        };
        let base = {
            let nz = mk_nat_zero(tp.arena_mut());
            let za = mk_nat_add(tp.arena_mut(), nz, va);
            let zb = mk_nat_add(tp.arena_mut(), nz, vb);
            let hyp = tp.arena_mut().mk_eq_typed(nat, za, zb);
            let a_h = tp.assume(hyp);
            let __sw_t97 = ref_add_zl(tp, va);
            let __sw_t98 = tp.sym(__sw_t97);
            let __sw_t99 = ref_add_zl(tp, vb);
            let eq = tp.trans_chain(&[__sw_t98, a_h, __sw_t99]);
            tp.disch(&l, hyp, eq)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t100 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t100, a_pk);
        let ska = mk_nat_add(tp.arena_mut(), sk, va);
        let skb = mk_nat_add(tp.arena_mut(), sk, vb);
        let hyp = tp.arena_mut().mk_eq_typed(nat, ska, skb);
        let a_h = tp.assume(hyp);
        let __sw_t101 = ref_add_sl(tp, vk, va);
        let __sw_t102 = tp.sym(__sw_t101);
        let __sw_t103 = ref_add_sl(tp, vk, vb);
        let s_eq = tp.trans_chain(&[__sw_t102, a_h, __sw_t103]);
        let k_eq = nat_suc_inj_step(tp, &nl, s_eq);
        let eq = tp.mp(&l, ih, k_eq);
        let __sw_t104 = tp.beta(pred, sk);
        let __sw_t105 = tp.disch(&l, hyp, eq);
        let psk = tp.eq_mp_rev(__sw_t104, __sw_t105);
        let __sw_t106 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t106);
        let __sw_t107 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t107, vm)
    })?;

    h.nat_add_eq_zero = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let amn = mk_nat_add(tp.arena_mut(), vm, vn);
        let hyp = tp.arena_mut().mk_eq_typed(nat, amn, nz);
        let mz = tp.arena_mut().mk_eq_typed(nat, vm, nz);
        let nz_eq = tp.arena_mut().mk_eq_typed(nat, vn, nz);
        let goal = mk_c_and(tp.arena_mut(), mz, nz_eq);
        let a_h = tp.assume(hyp);
        let vk = tp.arena_mut().mk_fvar(1, nat);
        let cases_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let c1 = tp.arena_mut().mk_eq_typed(nat, v0, nz);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let __sw_t108 = tp.arena_mut().mk_eq_typed(nat, v0, sk);
            let c2 = mk_c_exists(tp.arena_mut(), 1, nat, __sw_t108);
            mk_c_or(tp.arena_mut(), c1, c2)
        };
        let cases_m = tp.ref_thm_concl(h.nat_cases_zero_or_suc, cases_s);
        let case_z = {
            let a_mz = tp.assume(mz);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_vn = tp.refl(vn);
            let e1 = tp.app2_eq(add_c, a_mz, r_vn);
            let e2 = ref_add_zl(tp, vn);
            let __sw_t109 = tp.sym(e2);
            let __sw_t110 = tp.sym(e1);
            let n_eq_z = tp.trans_chain(&[__sw_t109, __sw_t110, a_h]);
            let __sw_t111 = tp.conj(&l, a_mz, n_eq_z);
            tp.disch(&l, mz, __sw_t111)
        };
        let vk2 = tp.arena_mut().mk_fvar(10, nat);
        let ex_m = {
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let __sw_t112 = tp.arena_mut().mk_eq_typed(nat, vm, sk);
            mk_c_exists(tp.arena_mut(), 1, nat, __sw_t112)
        };
        let case_s = {
            let a_ex = tp.assume(ex_m);
            let sk2 = mk_nat_suc(tp.arena_mut(), vk2);
            let m_sk = tp.arena_mut().mk_eq_typed(nat, vm, sk2);
            let a_msk = tp.assume(m_sk);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_vn = tp.refl(vn);
            let e1 = tp.app2_eq(add_c, a_msk, r_vn);
            let e2 = ref_add_sl(tp, vk2, vn);
            let __sw_t113 = tp.sym(e2);
            let __sw_t114 = tp.sym(e1);
            let s_eq_z = tp.trans_chain(&[__sw_t113, __sw_t114, a_h]);
            let ak2n = mk_nat_add(tp.arena_mut(), vk2, vn);
            let neq = nat_suc_neq_zero_step(tp, &nl, ak2n);
            let f = tp.not_elim(&l, neq, s_eq_z);
            let g = tp.false_elim(&l, f, goal);
            let el = tp.exists_elim(&l, a_ex, 10, nat, g);
            tp.disch(&l, ex_m, el)
        };
        let res = tp.or_elim(&l, cases_m, case_z, case_s);
        tp.disch(&l, hyp, res)
    })?;

    // ---- 5. NAT_MUL ----
    let mk_nat_mul_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let _vk = a.mk_fvar(2, nat);
        let vy = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(a);
        let ny = mk_nat_add(a, vn, vy);
        let step = mk_lam_many(a, &[(2, nat), (3, nat)], ny);
        let body = mk_nat_rec(a, nat, nz, step, vm);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    h.nat_mul_def =
        admit_or_reuse_def_const(core, C_NAT_MUL, 0, register_nat_arith_sigs, mk_nat_mul_rhs)?;
    h.nat_mul_unfold = admit_unfold_eq(
        core,
        C_NAT_MUL,
        0,
        h.nat_mul_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_nat_arith_sigs,
        mk_nat_mul_rhs,
    )?;

    let ref_mul_unfold = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let ny = mk_nat_add(tp.arena_mut(), v1, vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], ny);
        let lhs = mk_nat_mul(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_rec(tp.arena_mut(), nat, nz, step, v0);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t115 = tp.ref_thm_concl(h.nat_mul_unfold, schema);
        tp.inst_term(__sw_t115, vec![(0, nat, m), (1, nat, n)])
    };

    h.nat_mul_zero_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let ny = mk_nat_add(tp.arena_mut(), vn, vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], ny);
        let u = ref_mul_unfold(tp, nz, vn);
        let rz = nat_rec_zero_step(tp, nat, nz, step);
        tp.trans(u, rz)
    })?;

    h.nat_mul_suc_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let ny = mk_nat_add(tp.arena_mut(), vn, vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], ny);
        let u1 = ref_mul_unfold(tp, sm, vn);
        let rs = nat_rec_suc_step(tp, nat, nz, step, vm);
        let rec_mn = mk_nat_rec(tp.arena_mut(), nat, nz, step, vm);
        let b = tp.beta_n(step, &[vm, rec_mn]);
        let u0 = ref_mul_unfold(tp, vm, vn);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_vn = tp.refl(vn);
        let __sw_t116 = tp.sym(u0);
        let a_u0 = tp.app2_eq(add_c, r_vn, __sw_t116);
        tp.trans_chain(&[u1, rs, b, a_u0])
    })?;

    let ref_mul_zl = |tp: &mut TheoryProof<'_>, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_mul(tp.arena_mut(), nz, v1);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
        let __sw_t117 = tp.ref_thm_concl(h.nat_mul_zero_l, schema);
        tp.inst_term(__sw_t117, vec![(1, nat, n)])
    };
    let ref_mul_sl = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let s0 = mk_nat_suc(tp.arena_mut(), v0);
        let lhs = mk_nat_mul(tp.arena_mut(), s0, v1);
        let m01 = mk_nat_mul(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_add(tp.arena_mut(), v1, m01);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t118 = tp.ref_thm_concl(h.nat_mul_suc_l, schema);
        tp.inst_term(__sw_t118, vec![(0, nat, m), (1, nat, n)])
    };
    let ref_add_comm = |tp: &mut TheoryProof<'_>, a: TermId, b_tm: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let lhs = mk_nat_add(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_add(tp.arena_mut(), v1, v0);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t119 = tp.ref_thm_concl(h.nat_add_comm, schema);
        let __sw_a14 = (0, nat, a);
        tp.inst_term(__sw_t119, vec![__sw_a14, (1, nat, b_tm)])
    };
    let ref_add_assoc = |tp: &mut TheoryProof<'_>, a: TermId, b_tm: TermId, c: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let v2 = tp.arena_mut().mk_fvar(2, nat);
        let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
        let lhs = mk_nat_add(tp.arena_mut(), a01, v2);
        let a12 = mk_nat_add(tp.arena_mut(), v1, v2);
        let rhs = mk_nat_add(tp.arena_mut(), v0, a12);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t120 = tp.ref_thm_concl(h.nat_add_assoc, schema);
        let __sw_a15 = (0, nat, a);
        tp.inst_term(__sw_t120, vec![__sw_a15, (1, nat, b_tm), (2, nat, c)],)
    };

    h.nat_mul_zero_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_mul(tp.arena_mut(), vm, nz);
        let __sw_t121 = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t121);
        let base = ref_mul_zl(tp, nz);
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t122 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t122, a_pk);
        let t1 = ref_mul_sl(tp, vk, nz);
        let kz = mk_nat_mul(tp.arena_mut(), vk, nz);
        let t2 = ref_add_zl(tp, kz);
        let res = tp.trans_chain(&[t1, t2, ih]);
        let __sw_t123 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t123, res);
        let __sw_t124 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t124);
        let __sw_t125 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t125, vm)
    })?;

    h.nat_mul_suc_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let lhs = mk_nat_mul(tp.arena_mut(), vm, sn);
        let mmn = mk_nat_mul(tp.arena_mut(), vm, vn);
        let rhs = mk_nat_add(tp.arena_mut(), vm, mmn);
        let __sw_t126 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t126);
        let nz = mk_nat_zero(tp.arena_mut());
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let base = {
            let t1 = ref_mul_zl(tp, sn);
            let __sw_t127 = ref_mul_zl(tp, vn);
            let t2 = tp.sym(__sw_t127);
            let r_nz = tp.refl(nz);
            let __sw_t128 = ref_add_zl(tp, nz);
            let t3 = tp.sym(__sw_t128);
            let t4 = tp.app2_eq(add_c, r_nz, t2);
            tp.trans_chain(&[t1, t3, t4])
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t129 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t129, a_pk);
        // (S k) * (S n) = S n + k * S n = S (n + (k + k*n)) = S (k + (n + k*n)) = S k + (S k)*n
        let t1 = ref_mul_sl(tp, vk, sn);
        let r_sn = tp.refl(sn);
        let t2 = tp.app2_eq(add_c, r_sn, ih);
        let __sw_t130 = mk_nat_mul(tp.arena_mut(), vk, vn);
        let k_kn = mk_nat_add(tp.arena_mut(), vk, __sw_t130);
        let t3 = ref_add_sl(tp, vn, k_kn);
        let mkn = mk_nat_mul(tp.arena_mut(), vk, vn);
        let __sw_t131 = ref_add_assoc(tp, vn, vk, mkn);
        let i1 = tp.sym(__sw_t131);
        let r_mkn = tp.refl(mkn);
        let __sw_t132 = ref_add_comm(tp, vn, vk);
        let i2 = tp.app2_eq(add_c, __sw_t132, r_mkn);
        let i3 = ref_add_assoc(tp, vk, vn, mkn);
        let __sw_t133 = tp.trans_chain(&[i1, i2, i3]);
        let t4 = tp.app_eq(suc_c, __sw_t133);
        let n_kn = mk_nat_add(tp.arena_mut(), vn, mkn);
        let __sw_t134 = ref_add_sl(tp, vk, n_kn);
        let t5 = tp.sym(__sw_t134);
        let r_sk = tp.refl(sk);
        let __sw_t135 = ref_mul_sl(tp, vk, vn);
        let __sw_t136 = tp.sym(__sw_t135);
        let t6 = tp.app2_eq(add_c, r_sk, __sw_t136);
        let res = tp.trans_chain(&[t1, t2, t3, t4, t5, t6]);
        let __sw_t137 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t137, res);
        let __sw_t138 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t138);
        let __sw_t139 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t139, vm)
    })?;

    let ref_mul_zr = |tp: &mut TheoryProof<'_>, m: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_mul(tp.arena_mut(), v0, nz);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
        let __sw_t140 = tp.ref_thm_concl(h.nat_mul_zero_r, schema);
        tp.inst_term(__sw_t140, vec![(0, nat, m)])
    };
    let ref_mul_sr = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let s1 = mk_nat_suc(tp.arena_mut(), v1);
        let lhs = mk_nat_mul(tp.arena_mut(), v0, s1);
        let m01 = mk_nat_mul(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_add(tp.arena_mut(), v0, m01);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t141 = tp.ref_thm_concl(h.nat_mul_suc_r, schema);
        tp.inst_term(__sw_t141, vec![(0, nat, m), (1, nat, n)])
    };

    h.nat_mul_comm = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let lhs = mk_nat_mul(tp.arena_mut(), vm, vn);
        let rhs = mk_nat_mul(tp.arena_mut(), vn, vm);
        let __sw_t142 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t142);
        let __sw_t143 = ref_mul_zr(tp, vn);
        let __sw_t144 = ref_mul_zl(tp, vn);
        let __sw_t145 = tp.sym(__sw_t143);
        let base = tp.trans(__sw_t144, __sw_t145);
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t146 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t146, a_pk);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_vn = tp.refl(vn);
        let t1 = ref_mul_sl(tp, vk, vn);
        let t2 = tp.app2_eq(add_c, r_vn, ih);
        let __sw_t147 = ref_mul_sr(tp, vn, vk);
        let t3 = tp.sym(__sw_t147);
        let res = tp.trans_chain(&[t1, t2, t3]);
        let __sw_t148 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t148, res);
        let __sw_t149 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t149);
        let __sw_t150 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t150, vm)
    })?;

    // nat_mul_distrib_l: (m + n) * d = m * d + n * d
    h.nat_mul_distrib_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let vd = tp.arena_mut().mk_fvar(2, nat);
        let amn = mk_nat_add(tp.arena_mut(), vm, vn);
        let lhs = mk_nat_mul(tp.arena_mut(), amn, vd);
        let mmd = mk_nat_mul(tp.arena_mut(), vm, vd);
        let mnd = mk_nat_mul(tp.arena_mut(), vn, vd);
        let rhs = mk_nat_add(tp.arena_mut(), mmd, mnd);
        let __sw_t151 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t151);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let base = {
            let r_vd = tp.refl(vd);
            let __sw_t152 = ref_add_zl(tp, vn);
            let t1 = tp.app2_eq(mul_c, __sw_t152, r_vd);
            let __sw_t153 = ref_add_zl(tp, mnd);
            let t2 = tp.sym(__sw_t153);
            let r_mnd = tp.refl(mnd);
            let __sw_t154 = ref_mul_zl(tp, vd);
            let __sw_t155 = tp.sym(__sw_t154);
            let t3 = tp.app2_eq(add_c, __sw_t155, r_mnd);
            tp.trans_chain(&[t1, t2, t3])
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t156 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t156, a_pk);
        let akn = mk_nat_add(tp.arena_mut(), vk, vn);
        let r_vd = tp.refl(vd);
        let __sw_t157 = ref_add_sl(tp, vk, vn);
        let t1 = tp.app2_eq(mul_c, __sw_t157, r_vd);
        let t2 = ref_mul_sl(tp, akn, vd);
        let t3 = tp.app2_eq(add_c, r_vd, ih);
        let mkd = mk_nat_mul(tp.arena_mut(), vk, vd);
        let __sw_t158 = ref_add_assoc(tp, vd, mkd, mnd);
        let t4 = tp.sym(__sw_t158);
        let r_mnd = tp.refl(mnd);
        let __sw_t159 = ref_mul_sl(tp, vk, vd);
        let __sw_t160 = tp.sym(__sw_t159);
        let t5 = tp.app2_eq(add_c, __sw_t160, r_mnd);
        let res = tp.trans_chain(&[t1, t2, t3, t4, t5]);
        let __sw_t161 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t161, res);
        let __sw_t162 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t162);
        let __sw_t163 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t163, vm)
    })?;

    h.nat_mul_assoc = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let vd = tp.arena_mut().mk_fvar(2, nat);
        let mmn = mk_nat_mul(tp.arena_mut(), vm, vn);
        let lhs = mk_nat_mul(tp.arena_mut(), mmn, vd);
        let mnd = mk_nat_mul(tp.arena_mut(), vn, vd);
        let rhs = mk_nat_mul(tp.arena_mut(), vm, mnd);
        let __sw_t164 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t164);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let base = {
            let r_vd = tp.refl(vd);
            let __sw_t165 = ref_mul_zl(tp, vn);
            let t1 = tp.app2_eq(mul_c, __sw_t165, r_vd);
            let t2 = ref_mul_zl(tp, vd);
            let __sw_t166 = ref_mul_zl(tp, mnd);
            let t3 = tp.sym(__sw_t166);
            tp.trans_chain(&[t1, t2, t3])
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t167 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t167, a_pk);
        let r_vd = tp.refl(vd);
        let __sw_t168 = ref_mul_sl(tp, vk, vn);
        let t1 = tp.app2_eq(mul_c, __sw_t168, r_vd);
        let dist_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
            let l_tm = mk_nat_mul(tp.arena_mut(), a01, v2);
            let m02 = mk_nat_mul(tp.arena_mut(), v0, v2);
            let m12 = mk_nat_mul(tp.arena_mut(), v1, v2);
            let r_tm = mk_nat_add(tp.arena_mut(), m02, m12);
            tp.arena_mut().mk_eq_typed(nat, l_tm, r_tm)
        };
        let mkn = mk_nat_mul(tp.arena_mut(), vk, vn);
        let __sw_t169 = tp.ref_thm_concl(h.nat_mul_distrib_l, dist_s);
        let t2 = tp.inst_term(__sw_t169, vec![(0, nat, vn), (1, nat, mkn), (2, nat, vd)],);
        let r_mnd = tp.refl(mnd);
        let t3 = tp.app2_eq(add_c, r_mnd, ih);
        let __sw_t170 = ref_mul_sl(tp, vk, mnd);
        let t4 = tp.sym(__sw_t170);
        let res = tp.trans_chain(&[t1, t2, t3, t4]);
        let __sw_t171 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t171, res);
        let __sw_t172 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t172);
        let __sw_t173 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t173, vm)
    })?;

    h.nat_mul_one_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let t1 = ref_mul_sr(tp, vm, nz);
        let r_vm = tp.refl(vm);
        let __sw_t174 = ref_mul_zr(tp, vm);
        let t2 = tp.app2_eq(add_c, r_vm, __sw_t174);
        let t3 = ref_add_zr(tp, vm);
        tp.trans_chain(&[t1, t2, t3])
    })?;

    // ---- 6. NAT_SUB ----
    let mk_nat_sub_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let _vk = a.mk_fvar(2, nat);
        let vy = a.mk_fvar(3, nat);
        let py = mk_nat_pred0(a, vy);
        let step = mk_lam_many(a, &[(2, nat), (3, nat)], py);
        let body = mk_nat_rec(a, nat, vm, step, vn);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    h.nat_sub_def =
        admit_or_reuse_def_const(core, C_NAT_SUB, 0, register_nat_arith_sigs, mk_nat_sub_rhs)?;
    h.nat_sub_unfold = admit_unfold_eq(
        core,
        C_NAT_SUB,
        0,
        h.nat_sub_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_nat_arith_sigs,
        mk_nat_sub_rhs,
    )?;

    let ref_sub_unfold = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let py = mk_nat_pred0(tp.arena_mut(), vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], py);
        let lhs = mk_nat_sub(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_rec(tp.arena_mut(), nat, v0, step, v1);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t175 = tp.ref_thm_concl(h.nat_sub_unfold, schema);
        tp.inst_term(__sw_t175, vec![(0, nat, m), (1, nat, n)])
    };

    h.nat_sub_zero_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let py = mk_nat_pred0(tp.arena_mut(), vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], py);
        let u = ref_sub_unfold(tp, vm, nz);
        let rz = nat_rec_zero_step(tp, nat, vm, step);
        tp.trans(u, rz)
    })?;

    h.nat_sub_suc_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let _vk = tp.arena_mut().mk_fvar(2, nat);
        let vy = tp.arena_mut().mk_fvar(3, nat);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let py = mk_nat_pred0(tp.arena_mut(), vy);
        let step = mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], py);
        let u1 = ref_sub_unfold(tp, vm, sn);
        let rs = nat_rec_suc_step(tp, nat, vm, step, vn);
        let rec_mn = mk_nat_rec(tp.arena_mut(), nat, vm, step, vn);
        let b = tp.beta_n(step, &[vn, rec_mn]);
        let u0 = ref_sub_unfold(tp, vm, vn);
        let p0_c = tp.arena_mut().mk_const0(C_NAT_PRED0);
        let __sw_t176 = tp.sym(u0);
        let p_u0 = tp.app_eq(p0_c, __sw_t176);
        tp.trans_chain(&[u1, rs, b, p_u0])
    })?;

    let ref_sub_zr = |tp: &mut TheoryProof<'_>, m: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_sub(tp.arena_mut(), v0, nz);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, v0);
        let __sw_t177 = tp.ref_thm_concl(h.nat_sub_zero_r, schema);
        tp.inst_term(__sw_t177, vec![(0, nat, m)])
    };
    let ref_sub_sr = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let s1 = mk_nat_suc(tp.arena_mut(), v1);
        let lhs = mk_nat_sub(tp.arena_mut(), v0, s1);
        let sub01 = mk_nat_sub(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_pred0(tp.arena_mut(), sub01);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let __sw_t178 = tp.ref_thm_concl(h.nat_sub_suc_r, schema);
        tp.inst_term(__sw_t178, vec![(0, nat, m), (1, nat, n)])
    };
    let ref_pred0_z = |tp: &mut TheoryProof<'_>| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_pred0(tp.arena_mut(), nz);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
        tp.ref_thm_concl(h.nat_pred0_zero, schema)
    };
    let ref_pred0_s = |tp: &mut TheoryProof<'_>, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let s0 = mk_nat_suc(tp.arena_mut(), v0);
        let lhs = mk_nat_pred0(tp.arena_mut(), s0);
        let schema = tp.arena_mut().mk_eq_typed(nat, lhs, v0);
        let __sw_t179 = tp.ref_thm_concl(h.nat_pred0_suc, schema);
        tp.inst_term(__sw_t179, vec![(0, nat, n)])
    };

    h.nat_sub_zero_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vn = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_sub(tp.arena_mut(), nz, vn);
        let __sw_t180 = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
        let pred = mk_lam(tp.arena_mut(), 0, nat, __sw_t180);
        let base = ref_sub_zr(tp, nz);
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t181 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t181, a_pk);
        let p0_c = tp.arena_mut().mk_const0(C_NAT_PRED0);
        let t1 = ref_sub_sr(tp, nz, vk);
        let t2 = tp.app_eq(p0_c, ih);
        let t3 = ref_pred0_z(tp);
        let res = tp.trans_chain(&[t1, t2, t3]);
        let __sw_t182 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t182, res);
        let __sw_t183 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t183);
        let __sw_t184 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t184, vn)
    })?;

    h.nat_sub_suc_suc = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let lhs = mk_nat_sub(tp.arena_mut(), sm, sn);
        let rhs = mk_nat_sub(tp.arena_mut(), vm, vn);
        let __sw_t185 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 1, nat, __sw_t185);
        let nz = mk_nat_zero(tp.arena_mut());
        let p0_c = tp.arena_mut().mk_const0(C_NAT_PRED0);
        let base = {
            let t1 = ref_sub_sr(tp, sm, nz);
            let __sw_t186 = ref_sub_zr(tp, sm);
            let t2 = tp.app_eq(p0_c, __sw_t186);
            let t3 = ref_pred0_s(tp, vm);
            let __sw_t187 = ref_sub_zr(tp, vm);
            let t4 = tp.sym(__sw_t187);
            tp.trans_chain(&[t1, t2, t3, t4])
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t188 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t188, a_pk);
        let t1 = ref_sub_sr(tp, sm, sk);
        let t2 = tp.app_eq(p0_c, ih);
        let __sw_t189 = ref_sub_sr(tp, vm, vk);
        let t3 = tp.sym(__sw_t189);
        let res = tp.trans_chain(&[t1, t2, t3]);
        let __sw_t190 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t190, res);
        let __sw_t191 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t191);
        let __sw_t192 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t192, vn)
    })?;

    // nat_sub_add_cancel: (a + d = b) -> (b - a = d)
    h.nat_sub_add_cancel = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vd = tp.arena_mut().mk_fvar(1, nat);
        let vb = tp.arena_mut().mk_fvar(2, nat);
        // First prove ∀a. (a + d) - a = d, then substitute a + d = b!
        let pred = {
            let ad = mk_nat_add(tp.arena_mut(), va, vd);
            let sub_ad_a = mk_nat_sub(tp.arena_mut(), ad, va);
            let __sw_t193 = tp.arena_mut().mk_eq_typed(nat, sub_ad_a, vd);
            mk_lam(tp.arena_mut(), 0, nat, __sw_t193)
        };
        let nz = mk_nat_zero(tp.arena_mut());
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let base = {
            let r_nz = tp.refl(nz);
            let __sw_t194 = ref_add_zl(tp, vd);
            let t1 = tp.app2_eq(sub_c, __sw_t194, r_nz);
            let t2 = ref_sub_zr(tp, vd);
            tp.trans(t1, t2)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t195 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t195, a_pk);
        let r_sk = tp.refl(sk);
        let __sw_t196 = ref_add_sl(tp, vk, vd);
        let t1 = tp.app2_eq(sub_c, __sw_t196, r_sk);
        let sss_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let s0 = mk_nat_suc(tp.arena_mut(), v0);
            let s1 = mk_nat_suc(tp.arena_mut(), v1);
            let l_tm = mk_nat_sub(tp.arena_mut(), s0, s1);
            let r_tm = mk_nat_sub(tp.arena_mut(), v0, v1);
            tp.arena_mut().mk_eq_typed(nat, l_tm, r_tm)
        };
        let akd = mk_nat_add(tp.arena_mut(), vk, vd);
        let __sw_t197 = tp.ref_thm_concl(h.nat_sub_suc_suc, sss_s);
        let t2 = tp.inst_term(__sw_t197, vec![(0, nat, akd), (1, nat, vk)],);
        let res = tp.trans_chain(&[t1, t2, ih]);
        let __sw_t198 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t198, res);
        let __sw_t199 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t199);
        let all_a = nat_ind_step(tp, &nl, pred, base, step);
        let cancel_a = tp.forall_elim(&l, all_a, va);
        let aad = mk_nat_add(tp.arena_mut(), va, vd);
        let hyp = tp.arena_mut().mk_eq_typed(nat, aad, vb);
        let a_h = tp.assume(hyp);
        let r_va = tp.refl(va);
        let __sw_t200 = tp.sym(a_h);
        let eq_sub = tp.app2_eq(sub_c, __sw_t200, r_va);
        let fin = tp.trans(eq_sub, cancel_a);
        tp.disch(&l, hyp, fin)
    })?;

    // nat_sub_sub: (a - b) - c = a - (b + c)
    h.nat_sub_sub = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let sab = mk_nat_sub(tp.arena_mut(), va, vb);
        let lhs = mk_nat_sub(tp.arena_mut(), sab, vc);
        let abc = mk_nat_add(tp.arena_mut(), vb, vc);
        let rhs = mk_nat_sub(tp.arena_mut(), va, abc);
        let __sw_t201 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 2, nat, __sw_t201);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let p0_c = tp.arena_mut().mk_const0(C_NAT_PRED0);
        let base = {
            let t1 = ref_sub_zr(tp, sab);
            let r_va = tp.refl(va);
            let __sw_t202 = ref_add_zr(tp, vb);
            let __sw_t203 = tp.sym(__sw_t202);
            let t2 = tp.app2_eq(sub_c, r_va, __sw_t203);
            tp.trans(t1, t2)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t204 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t204, a_pk);
        let t1 = ref_sub_sr(tp, sab, vk);
        let t2 = tp.app_eq(p0_c, ih);
        let abk = mk_nat_add(tp.arena_mut(), vb, vk);
        let __sw_t205 = ref_sub_sr(tp, va, abk);
        let t3 = tp.sym(__sw_t205);
        let r_va = tp.refl(va);
        let __sw_t206 = ref_add_sr(tp, vb, vk);
        let __sw_t207 = tp.sym(__sw_t206);
        let t4 = tp.app2_eq(sub_c, r_va, __sw_t207);
        let res = tp.trans_chain(&[t1, t2, t3, t4]);
        let __sw_t208 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t208, res);
        let __sw_t209 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t209);
        let __sw_t210 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t210, vc)
    })?;

    // ---- 7. NAT_LE, NAT_LT, Order Lemmas, Strong Induction ----
    let mk_nat_le_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vd = a.mk_fvar(2, nat);
        let amd = mk_nat_add(a, vm, vd);
        let eq = a.mk_eq_typed(nat, amd, vn);
        let body = mk_c_exists(a, 2, nat, eq);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let mk_nat_lt_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let sm = mk_nat_suc(a, vm);
        let body = mk_nat_le(a, sm, vn);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    h.nat_le_def =
        admit_or_reuse_def_const(core, C_NAT_LE, 0, register_nat_arith_sigs, mk_nat_le_rhs)?;
    h.nat_le_unfold = admit_unfold_eq(
        core,
        C_NAT_LE,
        0,
        h.nat_le_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_nat_arith_sigs,
        mk_nat_le_rhs,
    )?;
    h.nat_lt_def =
        admit_or_reuse_def_const(core, C_NAT_LT, 0, register_nat_arith_sigs, mk_nat_lt_rhs)?;
    h.nat_lt_unfold = admit_unfold_eq(
        core,
        C_NAT_LT,
        0,
        h.nat_lt_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_nat_arith_sigs,
        mk_nat_lt_rhs,
    )?;

    let ref_le_unf = |tp: &mut TheoryProof<'_>, a_tm: TermId, b_tm: TermId| -> Step {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let v2 = tp.arena_mut().mk_fvar(2, nat);
        let lhs = mk_nat_le(tp.arena_mut(), v0, v1);
        let a02 = mk_nat_add(tp.arena_mut(), v0, v2);
        let eq = tp.arena_mut().mk_eq_typed(nat, a02, v1);
        let rhs = mk_c_exists(tp.arena_mut(), 2, nat, eq);
        let schema = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let __sw_t211 = tp.ref_thm_concl(h.nat_le_unfold, schema);
        tp.inst_term(__sw_t211, vec![(0, nat, a_tm), (1, nat, b_tm)])
    };
    let ref_lt_unf = |tp: &mut TheoryProof<'_>, a_tm: TermId, b_tm: TermId| -> Step {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let lhs = mk_nat_lt(tp.arena_mut(), v0, v1);
        let s0 = mk_nat_suc(tp.arena_mut(), v0);
        let rhs = mk_nat_le(tp.arena_mut(), s0, v1);
        let schema = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let __sw_t212 = tp.ref_thm_concl(h.nat_lt_unfold, schema);
        tp.inst_term(__sw_t212, vec![(0, nat, a_tm), (1, nat, b_tm)])
    };

    h.nat_le_from_add = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let vd = tp.arena_mut().mk_fvar(2, nat);
        let amd = mk_nat_add(tp.arena_mut(), vm, vd);
        let hyp = tp.arena_mut().mk_eq_typed(nat, amd, vn);
        let a_h = tp.assume(hyp);
        let pred = mk_lam(tp.arena_mut(), 2, nat, hyp);
        let ex = tp.exists_intro(&l, nat, pred, vd, a_h);
        let __sw_t213 = ref_le_unf(tp, vm, vn);
        let le = tp.eq_mp_rev(__sw_t213, ex);
        tp.disch(&l, hyp, le)
    })?;

    let ref_le_from_add = |tp: &mut TheoryProof<'_>, a_tm: TermId, b_tm: TermId, d_tm: TermId, eq: Step| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let v2 = tp.arena_mut().mk_fvar(2, nat);
        let a02 = mk_nat_add(tp.arena_mut(), v0, v2);
        let hyp = tp.arena_mut().mk_eq_typed(nat, a02, v1);
        let le = mk_nat_le(tp.arena_mut(), v0, v1);
        let schema = mk_c_imp(tp.arena_mut(), hyp, le);
        let __sw_t214 = tp.ref_thm_concl(h.nat_le_from_add, schema);
        let i = tp.inst_term(__sw_t214, vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, d_tm)],);
        tp.mp(&l, i, eq)
    };

    h.nat_lt_from_add_suc = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let vd = tp.arena_mut().mk_fvar(2, nat);
        let sd = mk_nat_suc(tp.arena_mut(), vd);
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let amsd = mk_nat_add(tp.arena_mut(), vm, sd);
        let hyp = tp.arena_mut().mk_eq_typed(nat, amsd, vn);
        let a_h = tp.assume(hyp);
        let __sw_t215 = ref_add_sl(tp, vm, vd);
        let __sw_t216 = ref_add_sr(tp, vm, vd);
        let __sw_t217 = tp.sym(__sw_t216);
        let eq = tp.trans_chain(&[__sw_t215, __sw_t217, a_h]);
        let th_le = ref_le_from_add(tp, sm, vn, vd, eq);
        let __sw_t218 = ref_lt_unf(tp, vm, vn);
        let th_lt = tp.eq_mp_rev(__sw_t218, th_le);
        tp.disch(&l, hyp, th_lt)
    })?;

    h.nat_le_refl = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let eq = ref_add_zr(tp, vm);
        ref_le_from_add(tp, vm, vm, nz, eq)
    })?;

    h.nat_le_trans = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let hab = mk_nat_le(tp.arena_mut(), va, vb);
        let hbc = mk_nat_le(tp.arena_mut(), vb, vc);
        let a_ab = tp.assume(hab);
        let a_bc = tp.assume(hbc);
        let __sw_t219 = ref_le_unf(tp, va, vb);
        let ex1 = tp.eq_mp(__sw_t219, a_ab);
        let __sw_t220 = ref_le_unf(tp, vb, vc);
        let ex2 = tp.eq_mp(__sw_t220, a_bc);
        let vd1 = tp.arena_mut().mk_fvar(10, nat);
        let vd2 = tp.arena_mut().mk_fvar(11, nat);
        let __sw_t221 = mk_nat_add(tp.arena_mut(), va, vd1);
        let eq1 = tp.arena_mut().mk_eq_typed(nat, __sw_t221, vb);
        let __sw_t222 = mk_nat_add(tp.arena_mut(), vb, vd2);
        let eq2 = tp.arena_mut().mk_eq_typed(nat, __sw_t222, vc);
        let a1 = tp.assume(eq1);
        let a2 = tp.assume(eq2);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_d2 = tp.refl(vd2);
        let __sw_t223 = ref_add_assoc(tp, va, vd1, vd2);
        let t1 = tp.sym(__sw_t223);
        let t2 = tp.app2_eq(add_c, a1, r_d2);
        let full = tp.trans_chain(&[t1, t2, a2]);
        let d12 = mk_nat_add(tp.arena_mut(), vd1, vd2);
        let th_le = ref_le_from_add(tp, va, vc, d12, full);
        let e2 = tp.exists_elim(&l, ex2, 11, nat, th_le);
        let e1 = tp.exists_elim(&l, ex1, 10, nat, e2);
        tp.disch_many(&l, &[hab, hbc], e1)
    })?;

    h.nat_le_antisym = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let hab = mk_nat_le(tp.arena_mut(), va, vb);
        let hba = mk_nat_le(tp.arena_mut(), vb, va);
        let a_ab = tp.assume(hab);
        let a_ba = tp.assume(hba);
        let __sw_t224 = ref_le_unf(tp, va, vb);
        let ex1 = tp.eq_mp(__sw_t224, a_ab);
        let __sw_t225 = ref_le_unf(tp, vb, va);
        let ex2 = tp.eq_mp(__sw_t225, a_ba);
        let vd1 = tp.arena_mut().mk_fvar(10, nat);
        let vd2 = tp.arena_mut().mk_fvar(11, nat);
        let __sw_t226 = mk_nat_add(tp.arena_mut(), va, vd1);
        let eq1 = tp.arena_mut().mk_eq_typed(nat, __sw_t226, vb);
        let __sw_t227 = mk_nat_add(tp.arena_mut(), vb, vd2);
        let eq2 = tp.arena_mut().mk_eq_typed(nat, __sw_t227, va);
        let a1 = tp.assume(eq1);
        let a2 = tp.assume(eq2);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_d2 = tp.refl(vd2);
        let nz = mk_nat_zero(tp.arena_mut());
        let d12 = mk_nat_add(tp.arena_mut(), vd1, vd2);
        let __sw_t228 = ref_add_assoc(tp, va, vd1, vd2);
        let __sw_t229 = tp.sym(__sw_t228);
        let __sw_t230 = tp.app2_eq(add_c, a1, r_d2);
        let __sw_t231 = ref_add_zr(tp, va);
        let __sw_t232 = tp.sym(__sw_t231);
        let a_d12_eq_a = tp.trans_chain(&[__sw_t229, __sw_t230, a2, __sw_t232]);
        let cancel_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t233 = mk_nat_add(tp.arena_mut(), v0, v1);
            let __sw_t234 = mk_nat_add(tp.arena_mut(), v0, v2);
            let hyp = tp.arena_mut().mk_eq_typed(nat, __sw_t233, __sw_t234);
            let __sw_t235 = tp.arena_mut().mk_eq_typed(nat, v1, v2);
            mk_c_imp(tp.arena_mut(), hyp, __sw_t235)
        };
        let __sw_t236 = tp.ref_thm_concl(h.nat_add_cancel_l, cancel_s);
        let c_i = tp.inst_term(__sw_t236, vec![(0, nat, va), (1, nat, d12), (2, nat, nz)],);
        let d12_z = tp.mp(&l, c_i, a_d12_eq_a);
        let ez_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t237 = mk_nat_add(tp.arena_mut(), v0, v1);
            let hyp = tp.arena_mut().mk_eq_typed(nat, __sw_t237, nz);
            let __sw_t238 = tp.arena_mut().mk_eq_typed(nat, v0, nz);
            let __sw_t239 = tp.arena_mut().mk_eq_typed(nat, v1, nz);
            let g = mk_c_and(tp.arena_mut(), __sw_t238, __sw_t239,);
            mk_c_imp(tp.arena_mut(), hyp, g)
        };
        let __sw_t240 = tp.ref_thm_concl(h.nat_add_eq_zero, ez_s);
        let ez_i = tp.inst_term(__sw_t240, vec![(0, nat, vd1), (1, nat, vd2)],);
        let __sw_t241 = tp.mp(&l, ez_i, d12_z);
        let d1_z = tp.conj_l(&l, __sw_t241);
        let r_va = tp.refl(va);
        let __sw_t242 = ref_add_zr(tp, va);
        let __sw_t243 = tp.sym(__sw_t242);
        let __sw_t244 = tp.sym(d1_z);
        let __sw_t245 = tp.app2_eq(add_c, r_va, __sw_t244);
        let a_eq_b = tp.trans_chain(&[__sw_t243, __sw_t245, a1]);
        let e2 = tp.exists_elim(&l, ex2, 11, nat, a_eq_b);
        let e1 = tp.exists_elim(&l, ex1, 10, nat, e2);
        tp.disch_many(&l, &[hab, hba], e1)
    })?;

    h.nat_le_zero_iff = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let le_az = mk_nat_le(tp.arena_mut(), va, nz);
        let a_eq_z = tp.arena_mut().mk_eq_typed(nat, va, nz);
        let a_le = tp.assume(le_az);
        let __sw_t246 = ref_le_unf(tp, va, nz);
        let ex = tp.eq_mp(__sw_t246, a_le);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t247 = mk_nat_add(tp.arena_mut(), va, vd);
        let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t247, nz);
        let a_eq = tp.assume(eq_tm);
        let ez_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t248 = mk_nat_add(tp.arena_mut(), v0, v1);
            let hyp = tp.arena_mut().mk_eq_typed(nat, __sw_t248, nz);
            let __sw_t249 = tp.arena_mut().mk_eq_typed(nat, v0, nz);
            let __sw_t250 = tp.arena_mut().mk_eq_typed(nat, v1, nz);
            let g = mk_c_and(tp.arena_mut(), __sw_t249, __sw_t250,);
            mk_c_imp(tp.arena_mut(), hyp, g)
        };
        let __sw_t251 = tp.ref_thm_concl(h.nat_add_eq_zero, ez_s);
        let ez_i = tp.inst_term(__sw_t251, vec![(0, nat, va), (1, nat, vd)]);
        let __sw_t252 = tp.mp(&l, ez_i, a_eq);
        let az = tp.conj_l(&l, __sw_t252);
        let az_from_le = tp.exists_elim(&l, ex, 10, nat, az);

        let a_az = tp.assume(a_eq_z);
        let le_zz = {
            let schema = mk_nat_le(tp.arena_mut(), va, va);
            let __sw_t253 = tp.ref_thm_concl(h.nat_le_refl, schema);
            tp.inst_term(__sw_t253, vec![(0, nat, nz)])
        };
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let r_nz = tp.refl(nz);
        let __sw_t254 = tp.app2_eq(le_c, a_az, r_nz);
        let le_from_az = tp.eq_mp_rev(__sw_t254, le_zz);
        tp.deduct(le_from_az, az_from_le)
    })?;

    h.nat_le_suc_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let sb = mk_nat_suc(tp.arena_mut(), vb);
        let hab = mk_nat_le(tp.arena_mut(), va, vb);
        let a_ab = tp.assume(hab);
        let __sw_t255 = ref_le_unf(tp, va, vb);
        let ex = tp.eq_mp(__sw_t255, a_ab);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t256 = mk_nat_add(tp.arena_mut(), va, vd);
        let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t256, vb);
        let a_eq = tp.assume(eq_tm);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let sd = mk_nat_suc(tp.arena_mut(), vd);
        let __sw_t257 = ref_add_sr(tp, va, vd);
        let __sw_t258 = tp.app_eq(suc_c, a_eq);
        let full = tp.trans(__sw_t257, __sw_t258);
        let th_le = ref_le_from_add(tp, va, sb, sd, full);
        let el = tp.exists_elim(&l, ex, 10, nat, th_le);
        tp.disch(&l, hab, el)
    })?;

    h.nat_le_add_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let ab = mk_nat_add(tp.arena_mut(), va, vb);
        let r = tp.refl(ab);
        ref_le_from_add(tp, va, ab, vb, r)
    })?;

    h.nat_le_total = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let mk_p = |a: &mut HolArena, x: TermId| -> TermId {
            let l1 = mk_nat_le(a, x, vb);
            let l2 = mk_nat_le(a, vb, x);
            mk_c_or(a, l1, l2)
        };
        let pred = {
            let body = mk_p(tp.arena_mut(), va);
            mk_lam(tp.arena_mut(), 0, nat, body)
        };
        let base = {
            let __sw_t259 = ref_add_zl(tp, vb);
            let z_le_b = ref_le_from_add(tp, nz, vb, vb, __sw_t259);
            let b_le_z = mk_nat_le(tp.arena_mut(), vb, nz);
            tp.or_intro_l(&l, z_le_b, b_le_z)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk);
        let __sw_t260 = tp.beta(pred, vk);
        let ih = tp.eq_mp(__sw_t260, a_pk);
        let sk_le_b = mk_nat_le(tp.arena_mut(), sk, vb);
        let b_le_sk = mk_nat_le(tp.arena_mut(), vb, sk);
        let goal_sk = mk_c_or(tp.arena_mut(), sk_le_b, b_le_sk);

        // Case k <= b: either d = 0 (so b = k <= S k) or d = S d' (so S k + d' = b, S k <= b)
        let k_le_b = mk_nat_le(tp.arena_mut(), vk, vb);
        let c1 = {
            let a_kb = tp.assume(k_le_b);
            let __sw_t261 = ref_le_unf(tp, vk, vb);
            let ex = tp.eq_mp(__sw_t261, a_kb);
            let vd = tp.arena_mut().mk_fvar(11, nat);
            let __sw_t262 = mk_nat_add(tp.arena_mut(), vk, vd);
            let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t262, vb);
            let a_eq = tp.assume(eq_tm);
            let cases_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let s1 = mk_nat_suc(tp.arena_mut(), v1);
                let __sw_t263 = tp.arena_mut().mk_eq_typed(nat, v0, s1);
                let __sw_t264 = tp.arena_mut().mk_eq_typed(nat, v0, nz);
                let __sw_t265 = mk_c_exists(tp.arena_mut(), 1, nat, __sw_t263);
                mk_c_or(tp.arena_mut(), __sw_t264, __sw_t265,)
            };
            let __sw_t266 = tp.ref_thm_concl(h.nat_cases_zero_or_suc, cases_s);
            let cases_d = tp.inst_term(__sw_t266, vec![(0, nat, vd)]);
            let d_eq_z = tp.arena_mut().mk_eq_typed(nat, vd, nz);
            let cd0 = {
                let a_dz = tp.assume(d_eq_z);
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let r_vk = tp.refl(vk);
                let __sw_t267 = tp.sym(a_eq);
                let __sw_t268 = tp.app2_eq(add_c, r_vk, a_dz);
                let __sw_t269 = ref_add_zr(tp, vk);
                let b_eq_k = tp.trans_chain(&[__sw_t267, __sw_t268, __sw_t269]);
                let s0 = mk_nat_suc(tp.arena_mut(), nz);
                let __sw_t270 = ref_add_sr(tp, vb, nz);
                let __sw_t271 = tp.arena_mut().mk_const0(C_NAT_SUC);
                let __sw_t272 = ref_add_zr(tp, vb);
                let __sw_t273 = tp.app_eq(__sw_t271, __sw_t272);
                let __sw_t274 = tp.arena_mut().mk_const0(C_NAT_SUC);
                let __sw_t275 = tp.app_eq(__sw_t274, b_eq_k);
                let b_p1 = tp.trans_chain(&[__sw_t270, __sw_t273, __sw_t275]);
                let th_b_le_sk = ref_le_from_add(tp, vb, sk, s0, b_p1);
                let __sw_t276 = tp.or_intro_r(&l, sk_le_b, th_b_le_sk);
                tp.disch(&l, d_eq_z, __sw_t276)
            };
            let vdp = tp.arena_mut().mk_fvar(12, nat);
            let ex_d = {
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let s1 = mk_nat_suc(tp.arena_mut(), v1);
                let __sw_t277 = tp.arena_mut().mk_eq_typed(nat, vd, s1);
                mk_c_exists(tp.arena_mut(), 1, nat, __sw_t277)
            };
            let cds = {
                let a_ex = tp.assume(ex_d);
                let sdp = mk_nat_suc(tp.arena_mut(), vdp);
                let d_sdp = tp.arena_mut().mk_eq_typed(nat, vd, sdp);
                let a_ds = tp.assume(d_sdp);
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let r_vk = tp.refl(vk);
                let __sw_t278 = ref_add_sl(tp, vk, vdp);
                let __sw_t279 = ref_add_sr(tp, vk, vdp);
                let __sw_t280 = tp.sym(__sw_t279);
                let __sw_t281 = tp.sym(a_ds);
                let __sw_t282 = tp.app2_eq(add_c, r_vk, __sw_t281);
                let eq_sk = tp.trans_chain(&[__sw_t278, __sw_t280, __sw_t282, a_eq]);
                let th_sk_le_b = ref_le_from_add(tp, sk, vb, vdp, eq_sk);
                let or_th = tp.or_intro_l(&l, th_sk_le_b, b_le_sk);
                let __sw_t283 = tp.exists_elim(&l, a_ex, 12, nat, or_th);
                tp.disch(&l, ex_d, __sw_t283)
            };
            let __sw_t284 = tp.or_elim(&l, cases_d, cd0, cds);
            let el = tp.exists_elim(&l, ex, 11, nat, __sw_t284);
            tp.disch(&l, k_le_b, el)
        };
        // Case b <= k -> b <= S k
        let b_le_k = mk_nat_le(tp.arena_mut(), vb, vk);
        let c2 = {
            let a_bk = tp.assume(b_le_k);
            let lsr_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let s1 = mk_nat_suc(tp.arena_mut(), v1);
                let __sw_t285 = mk_nat_le(tp.arena_mut(), v0, v1);
                let __sw_t286 = mk_nat_le(tp.arena_mut(), v0, s1);
                mk_c_imp(tp.arena_mut(), __sw_t285, __sw_t286)
            };
            let __sw_t287 = tp.ref_thm_concl(h.nat_le_suc_r, lsr_s);
            let i = tp.inst_term(__sw_t287, vec![(0, nat, vb), (1, nat, vk)]);
            let th_bsk = tp.mp(&l, i, a_bk);
            let __sw_t288 = tp.or_intro_r(&l, sk_le_b, th_bsk);
            tp.disch(&l, b_le_k, __sw_t288)
        };
        let res = tp.or_elim(&l, ih, c1, c2);
        let _ = goal_sk;
        let __sw_t289 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t289, res);
        let __sw_t290 = tp.disch(&l, pk, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t290);
        let __sw_t291 = nat_ind_step(tp, &nl, pred, base, step);
        tp.forall_elim(&l, __sw_t291, va)
    })?;

    h.nat_lt_irrefl = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let hyp = mk_nat_lt(tp.arena_mut(), va, va);
        let a_h = tp.assume(hyp);
        let __sw_t292 = ref_lt_unf(tp, va, va);
        let le_saa = tp.eq_mp(__sw_t292, a_h);
        let __sw_t293 = ref_le_unf(tp, sa, va);
        let ex = tp.eq_mp(__sw_t293, le_saa);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t294 = mk_nat_add(tp.arena_mut(), sa, vd);
        let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t294, va);
        let a_eq = tp.assume(eq_tm);
        let sd = mk_nat_suc(tp.arena_mut(), vd);
        let nz = mk_nat_zero(tp.arena_mut());
        let __sw_t295 = ref_add_sr(tp, va, vd);
        let __sw_t296 = ref_add_sl(tp, va, vd);
        let __sw_t297 = tp.sym(__sw_t296);
        let __sw_t298 = ref_add_zr(tp, va);
        let __sw_t299 = tp.sym(__sw_t298);
        let a_sd_eq_az = tp.trans_chain(&[__sw_t295, __sw_t297, a_eq, __sw_t299]);
        let cancel_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t300 = mk_nat_add(tp.arena_mut(), v0, v1);
            let __sw_t301 = mk_nat_add(tp.arena_mut(), v0, v2);
            let h_c = tp.arena_mut().mk_eq_typed(nat, __sw_t300, __sw_t301);
            let __sw_t302 = tp.arena_mut().mk_eq_typed(nat, v1, v2);
            mk_c_imp(tp.arena_mut(), h_c, __sw_t302)
        };
        let __sw_t303 = tp.ref_thm_concl(h.nat_add_cancel_l, cancel_s);
        let c_i = tp.inst_term(__sw_t303, vec![(0, nat, va), (1, nat, sd), (2, nat, nz)],);
        let sd_eq_z = tp.mp(&l, c_i, a_sd_eq_az);
        let neq = nat_suc_neq_zero_step(tp, &nl, vd);
        let f = tp.not_elim(&l, neq, sd_eq_z);
        let f_el = tp.exists_elim(&l, ex, 10, nat, f);
        tp.not_intro(&l, hyp, f_el)
    })?;

    h.nat_le_lt_trans = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let hab = mk_nat_le(tp.arena_mut(), va, vb);
        let hbc = mk_nat_lt(tp.arena_mut(), vb, vc);
        let a_ab = tp.assume(hab);
        let a_bc = tp.assume(hbc);
        let __sw_t304 = ref_le_unf(tp, va, vb);
        let ex1 = tp.eq_mp(__sw_t304, a_ab);
        let sb = mk_nat_suc(tp.arena_mut(), vb);
        let __sw_t305 = ref_lt_unf(tp, vb, vc);
        let __sw_t306 = ref_le_unf(tp, sb, vc);
        let __sw_t307 = tp.eq_mp(__sw_t305, a_bc);
        let ex2 = tp.eq_mp(__sw_t306, __sw_t307);
        let vd1 = tp.arena_mut().mk_fvar(10, nat);
        let vd2 = tp.arena_mut().mk_fvar(11, nat);
        let __sw_t308 = mk_nat_add(tp.arena_mut(), va, vd1);
        let eq1 = tp.arena_mut().mk_eq_typed(nat, __sw_t308, vb);
        let __sw_t309 = mk_nat_add(tp.arena_mut(), sb, vd2);
        let eq2 = tp.arena_mut().mk_eq_typed(nat, __sw_t309, vc);
        let a1 = tp.assume(eq1);
        let a2 = tp.assume(eq2);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let r_d2 = tp.refl(vd2);
        let __sw_t310 = ref_add_assoc(tp, sa, vd1, vd2);
        let __sw_t311 = tp.sym(__sw_t310);
        let __sw_t312 = ref_add_sl(tp, va, vd1);
        let __sw_t313 = tp.app2_eq(add_c, __sw_t312, r_d2);
        let __sw_t314 = tp.app_eq(suc_c, a1);
        let __sw_t315 = tp.app2_eq(add_c, __sw_t314, r_d2);
        let full = tp.trans_chain(&[__sw_t311, __sw_t313, __sw_t315, a2]);
        let d12 = mk_nat_add(tp.arena_mut(), vd1, vd2);
        let th_le = ref_le_from_add(tp, sa, vc, d12, full);
        let __sw_t316 = ref_lt_unf(tp, va, vc);
        let th_lt = tp.eq_mp_rev(__sw_t316, th_le);
        let e2 = tp.exists_elim(&l, ex2, 11, nat, th_lt);
        let e1 = tp.exists_elim(&l, ex1, 10, nat, e2);
        tp.disch_many(&l, &[hab, hbc], e1)
    })?;

    h.nat_lt_le_trans = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let hab = mk_nat_lt(tp.arena_mut(), va, vb);
        let hbc = mk_nat_le(tp.arena_mut(), vb, vc);
        let a_ab = tp.assume(hab);
        let a_bc = tp.assume(hbc);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let __sw_t317 = ref_lt_unf(tp, va, vb);
        let le_sab = tp.eq_mp(__sw_t317, a_ab);
        let lt_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let h1 = mk_nat_le(tp.arena_mut(), v0, v1);
            let h2 = mk_nat_le(tp.arena_mut(), v1, v2);
            let c = mk_nat_le(tp.arena_mut(), v0, v2);
            let __sw_t318 = mk_c_imp(tp.arena_mut(), h2, c);
            mk_c_imp(tp.arena_mut(), h1, __sw_t318)
        };
        let __sw_t319 = tp.ref_thm_concl(h.nat_le_trans, lt_s);
        let tr = tp.inst_term(__sw_t319, vec![(0, nat, sa), (1, nat, vb), (2, nat, vc)],);
        let th_le = tp.mp_many(&l, tr, &[le_sab, a_bc]);
        let __sw_t320 = ref_lt_unf(tp, va, vc);
        let th_lt = tp.eq_mp_rev(__sw_t320, th_le);
        tp.disch_many(&l, &[hab, hbc], th_lt)
    })?;

    h.nat_lt_trans = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let hab = mk_nat_lt(tp.arena_mut(), va, vb);
        let hbc = mk_nat_lt(tp.arena_mut(), vb, vc);
        let a_ab = tp.assume(hab);
        let a_bc = tp.assume(hbc);
        // a < b -> a <= b: S a + d = b -> a + S d = b
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let __sw_t321 = ref_lt_unf(tp, va, vb);
        let __sw_t322 = ref_le_unf(tp, sa, vb);
        let __sw_t323 = tp.eq_mp(__sw_t321, a_ab);
        let ex1 = tp.eq_mp(__sw_t322, __sw_t323);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t324 = mk_nat_add(tp.arena_mut(), sa, vd);
        let eq1 = tp.arena_mut().mk_eq_typed(nat, __sw_t324, vb);
        let a1 = tp.assume(eq1);
        let __sw_t325 = ref_add_sr(tp, va, vd);
        let __sw_t326 = ref_add_sl(tp, va, vd);
        let __sw_t327 = tp.sym(__sw_t326);
        let eq_ab = tp.trans_chain(&[__sw_t325, __sw_t327, a1]);
        let sd = mk_nat_suc(tp.arena_mut(), vd);
        let __sw_t328 = ref_le_from_add(tp, va, vb, sd, eq_ab);
        let le_ab = tp.exists_elim(&l, ex1, 10, nat, __sw_t328);
        let tr_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t329 = mk_nat_lt(tp.arena_mut(), v1, v2);
            let __sw_t330 = mk_nat_lt(tp.arena_mut(), v0, v2);
            let __sw_t331 = mk_nat_le(tp.arena_mut(), v0, v1);
            let __sw_t332 = mk_c_imp(tp.arena_mut(), __sw_t329, __sw_t330);
            mk_c_imp(tp.arena_mut(), __sw_t331, __sw_t332,)
        };
        let tr = tp.ref_thm_concl(h.nat_le_lt_trans, tr_s);
        let res = tp.mp_many(&l, tr, &[le_ab, a_bc]);
        tp.disch_many(&l, &[hab, hbc], res)
    })?;

    h.nat_lt_neq = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let h_lt = mk_nat_lt(tp.arena_mut(), va, vb);
        let eq_ab = tp.arena_mut().mk_eq_typed(nat, va, vb);
        let a_lt = tp.assume(h_lt);
        let a_eq = tp.assume(eq_ab);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let r_va = tp.refl(va);
        let __sw_t333 = tp.app2_eq(lt_c, r_va, a_eq);
        let lt_aa = tp.eq_mp_rev(__sw_t333, a_lt);
        let __sw_t334 = mk_nat_lt(tp.arena_mut(), va, va);
        let irr_s = mk_c_not(tp.arena_mut(), __sw_t334);
        let irr = tp.ref_thm_concl(h.nat_lt_irrefl, irr_s);
        let f = tp.not_elim(&l, irr, lt_aa);
        let __sw_t335 = tp.not_intro(&l, eq_ab, f);
        tp.disch(&l, h_lt, __sw_t335)
    })?;

    // nat_lt_succ_le: (a < S b) = (a <= b)
    h.nat_lt_succ_le = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let sb = mk_nat_suc(tp.arena_mut(), vb);
        let lt_asb = mk_nat_lt(tp.arena_mut(), va, sb);
        let le_ab = mk_nat_le(tp.arena_mut(), va, vb);
        // -> direction: S a + d = S b -> S (a + d) = S b -> a + d = b -> a <= b
        let a_lt = tp.assume(lt_asb);
        let __sw_t336 = ref_lt_unf(tp, va, sb);
        let __sw_t337 = ref_le_unf(tp, sa, sb);
        let __sw_t338 = tp.eq_mp(__sw_t336, a_lt);
        let ex1 = tp.eq_mp(__sw_t337, __sw_t338);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t339 = mk_nat_add(tp.arena_mut(), sa, vd);
        let eq1 = tp.arena_mut().mk_eq_typed(nat, __sw_t339, sb);
        let a1 = tp.assume(eq1);
        let __sw_t340 = ref_add_sl(tp, va, vd);
        let __sw_t341 = tp.sym(__sw_t340);
        let s_eq = tp.trans(__sw_t341, a1);
        let ad_eq_b = nat_suc_inj_step(tp, &nl, s_eq);
        let __sw_t342 = ref_le_from_add(tp, va, vb, vd, ad_eq_b);
        let le_from_lt = tp.exists_elim(&l, ex1, 10, nat, __sw_t342);
        // <- direction: a + d = b -> S a + d = S b -> a < S b
        let a_le = tp.assume(le_ab);
        let __sw_t343 = ref_le_unf(tp, va, vb);
        let ex2 = tp.eq_mp(__sw_t343, a_le);
        let __sw_t344 = mk_nat_add(tp.arena_mut(), va, vd);
        let eq2 = tp.arena_mut().mk_eq_typed(nat, __sw_t344, vb);
        let a2 = tp.assume(eq2);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t345 = ref_add_sl(tp, va, vd);
        let __sw_t346 = tp.app_eq(suc_c, a2);
        let sa_d_eq_sb = tp.trans(__sw_t345, __sw_t346);
        let le_sasb = ref_le_from_add(tp, sa, sb, vd, sa_d_eq_sb);
        let __sw_t347 = ref_lt_unf(tp, va, sb);
        let __sw_t348 = tp.eq_mp_rev(__sw_t347, le_sasb);
        let lt_from_le = tp.exists_elim(&l, ex2, 10, nat, __sw_t348);
        tp.deduct(lt_from_le, le_from_lt)
    })?;

    // nat_not_le_iff_lt: (NOT (a <= b)) = (b < a)
    h.nat_not_le_iff_lt = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let le_ab = mk_nat_le(tp.arena_mut(), va, vb);
        let not_le = mk_c_not(tp.arena_mut(), le_ab);
        let lt_ba = mk_nat_lt(tp.arena_mut(), vb, va);
        // ->: from NOT (a <= b) and total(a <= b \/ b <= a), get b <= a; if a = b contradict le_refl, else S b <= a
        let a_nle = tp.assume(not_le);
        let __sw_t349 = mk_nat_le(tp.arena_mut(), vb, va);
        let tot_s = mk_c_or(tp.arena_mut(), le_ab, __sw_t349);
        let tot = tp.ref_thm_concl(h.nat_le_total, tot_s);
        let c1 = {
            let a_le = tp.assume(le_ab);
            let f = tp.not_elim(&l, a_nle, a_le);
            let __sw_t350 = tp.false_elim(&l, f, lt_ba);
            tp.disch(&l, le_ab, __sw_t350)
        };
        let le_ba = mk_nat_le(tp.arena_mut(), vb, va);
        let c2 = {
            let a_ba = tp.assume(le_ba);
            let __sw_t351 = ref_le_unf(tp, vb, va);
            let ex = tp.eq_mp(__sw_t351, a_ba);
            let vd = tp.arena_mut().mk_fvar(10, nat);
            let __sw_t352 = mk_nat_add(tp.arena_mut(), vb, vd);
            let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t352, va);
            let a_eq = tp.assume(eq_tm);
            let nz = mk_nat_zero(tp.arena_mut());
            let cases_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let s1 = mk_nat_suc(tp.arena_mut(), v1);
                let __sw_t353 = tp.arena_mut().mk_eq_typed(nat, v0, s1);
                let __sw_t354 = tp.arena_mut().mk_eq_typed(nat, v0, nz);
                let __sw_t355 = mk_c_exists(tp.arena_mut(), 1, nat, __sw_t353);
                mk_c_or(tp.arena_mut(), __sw_t354, __sw_t355,)
            };
            let __sw_t356 = tp.ref_thm_concl(h.nat_cases_zero_or_suc, cases_s);
            let cases_d = tp.inst_term(__sw_t356, vec![(0, nat, vd)]);
            let d_z = tp.arena_mut().mk_eq_typed(nat, vd, nz);
            let cd0 = {
                let a_dz = tp.assume(d_z);
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let r_vb = tp.refl(vb);
                let __sw_t357 = ref_add_zr(tp, vb);
                let __sw_t358 = tp.sym(__sw_t357);
                let __sw_t359 = tp.sym(a_dz);
                let __sw_t360 = tp.app2_eq(add_c, r_vb, __sw_t359);
                let b_eq_a = tp.trans_chain(&[__sw_t358, __sw_t360, a_eq]);
                let le_bb = {
                    let s = mk_nat_le(tp.arena_mut(), va, va);
                    let __sw_t361 = tp.ref_thm_concl(h.nat_le_refl, s);
                    tp.inst_term(__sw_t361, vec![(0, nat, vb)])
                };
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let __sw_t362 = tp.app2_eq(le_c, b_eq_a, r_vb);
                let le_ab_th = tp.eq_mp(__sw_t362, le_bb);
                let f = tp.not_elim(&l, a_nle, le_ab_th);
                let __sw_t363 = tp.false_elim(&l, f, lt_ba);
                tp.disch(&l, d_z, __sw_t363)
            };
            let ex_d = {
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let s1 = mk_nat_suc(tp.arena_mut(), v1);
                let __sw_t364 = tp.arena_mut().mk_eq_typed(nat, vd, s1);
                mk_c_exists(tp.arena_mut(), 1, nat, __sw_t364)
            };
            let vdp = tp.arena_mut().mk_fvar(11, nat);
            let cds = {
                let a_ex = tp.assume(ex_d);
                let sdp = mk_nat_suc(tp.arena_mut(), vdp);
                let d_sdp = tp.arena_mut().mk_eq_typed(nat, vd, sdp);
                let a_ds = tp.assume(d_sdp);
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let r_vb = tp.refl(vb);
                let __sw_t365 = tp.sym(a_ds);
                let __sw_t366 = tp.app2_eq(add_c, r_vb, __sw_t365);
                let b_sdp_a = tp.trans(__sw_t366, a_eq);
                let lts = {
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let v2 = tp.arena_mut().mk_fvar(2, nat);
                    let s2 = mk_nat_suc(tp.arena_mut(), v2);
                    let __sw_t367 = mk_nat_add(tp.arena_mut(), v0, s2);
                    let h_l = tp.arena_mut().mk_eq_typed(nat, __sw_t367, v1);
                    let __sw_t368 = mk_nat_lt(tp.arena_mut(), v0, v1);
                    mk_c_imp(tp.arena_mut(), h_l, __sw_t368)
                };
                let __sw_t369 = tp.ref_thm_concl(h.nat_lt_from_add_suc, lts);
                let i = tp.inst_term(__sw_t369, vec![(0, nat, vb), (1, nat, va), (2, nat, vdp)],);
                let th = tp.mp(&l, i, b_sdp_a);
                let __sw_t370 = tp.exists_elim(&l, a_ex, 11, nat, th);
                tp.disch(&l, ex_d, __sw_t370)
            };
            let __sw_t371 = tp.or_elim(&l, cases_d, cd0, cds);
            let el = tp.exists_elim(&l, ex, 10, nat, __sw_t371);
            tp.disch(&l, le_ba, el)
        };
        let lt_from_nle = tp.or_elim(&l, tot, c1, c2);

        // <-: from b < a and a <= b, get b < b, contradict lt_irrefl
        let a_lt = tp.assume(lt_ba);
        let a_le = tp.assume(le_ab);
        let tr_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t372 = mk_nat_le(tp.arena_mut(), v1, v2);
            let __sw_t373 = mk_nat_lt(tp.arena_mut(), v0, v2);
            let __sw_t374 = mk_nat_lt(tp.arena_mut(), v0, v1);
            let __sw_t375 = mk_c_imp(tp.arena_mut(), __sw_t372, __sw_t373);
            mk_c_imp(tp.arena_mut(), __sw_t374, __sw_t375,)
        };
        let __sw_t376 = tp.ref_thm_concl(h.nat_lt_le_trans, tr_s);
        let tr = tp.inst_term(__sw_t376, vec![(0, nat, vb), (1, nat, va), (2, nat, vb)],);
        let lt_bb = tp.mp_many(&l, tr, &[a_lt, a_le]);
        let __sw_t377 = mk_nat_lt(tp.arena_mut(), va, va);
        let irr_s = mk_c_not(tp.arena_mut(), __sw_t377);
        let __sw_t378 = tp.ref_thm_concl(h.nat_lt_irrefl, irr_s);
        let irr_b = tp.inst_term(__sw_t378, vec![(0, nat, vb)]);
        let f = tp.not_elim(&l, irr_b, lt_bb);
        let nle_from_lt = tp.not_intro(&l, le_ab, f);
        tp.deduct(nle_from_lt, lt_from_nle)
    })?;

    // nat_sub_add_right: (b <= a) -> ((a - b) + b = a)
    h.nat_sub_add_right = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let h_le = mk_nat_le(tp.arena_mut(), vb, va);
        let a_le = tp.assume(h_le);
        let __sw_t379 = ref_le_unf(tp, vb, va);
        let ex = tp.eq_mp(__sw_t379, a_le);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t380 = mk_nat_add(tp.arena_mut(), vb, vd);
        let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t380, va);
        let a_eq = tp.assume(eq_tm);
        let sac_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t381 = mk_nat_add(tp.arena_mut(), v0, v1);
            let h_c = tp.arena_mut().mk_eq_typed(nat, __sw_t381, v2);
            let __sw_t382 = mk_nat_sub(tp.arena_mut(), v2, v0);
            let r_c = tp.arena_mut().mk_eq_typed(nat, __sw_t382, v1);
            mk_c_imp(tp.arena_mut(), h_c, r_c)
        };
        let __sw_t383 = tp.ref_thm_concl(h.nat_sub_add_cancel, sac_s);
        let sac = tp.inst_term(__sw_t383, vec![(0, nat, vb), (1, nat, vd), (2, nat, va)],);
        let sub_eq_d = tp.mp(&l, sac, a_eq);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_vb = tp.refl(vb);
        let __sw_t384 = tp.app2_eq(add_c, sub_eq_d, r_vb);
        let __sw_t385 = ref_add_comm(tp, vd, vb);
        let full = tp.trans_chain(&[__sw_t384, __sw_t385, a_eq]);
        let el = tp.exists_elim(&l, ex, 10, nat, full);
        tp.disch(&l, h_le, el)
    })?;

    // nat_sub_le: (a - b) <= a
    h.nat_sub_le = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let sab = mk_nat_sub(tp.arena_mut(), va, vb);
        let goal = mk_nat_le(tp.arena_mut(), sab, va);
        let le_ba = mk_nat_le(tp.arena_mut(), vb, va);
        let le_ab = mk_nat_le(tp.arena_mut(), va, vb);
        let __sw_t386 = mk_nat_le(tp.arena_mut(), va, vb);
        let __sw_t387 = mk_nat_le(tp.arena_mut(), vb, va);
        let tot_s = mk_c_or(tp.arena_mut(), __sw_t386, __sw_t387);
        let tot = tp.ref_thm_concl(h.nat_le_total, tot_s);
        // Case a <= b: a + d = b => a - b = a - (a + d) = (a - a) - d = 0 - d = 0 <= a
        let c1 = {
            let a_ab = tp.assume(le_ab);
            let __sw_t388 = ref_le_unf(tp, va, vb);
            let ex = tp.eq_mp(__sw_t388, a_ab);
            let vd = tp.arena_mut().mk_fvar(10, nat);
            let __sw_t389 = mk_nat_add(tp.arena_mut(), va, vd);
            let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t389, vb);
            let a_eq = tp.assume(eq_tm);
            let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
            let r_va = tp.refl(va);
            let nz = mk_nat_zero(tp.arena_mut());
            let sac_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let __sw_t390 = mk_nat_add(tp.arena_mut(), v0, v1);
                let h_c = tp.arena_mut().mk_eq_typed(nat, __sw_t390, v2);
                let __sw_t391 = mk_nat_sub(tp.arena_mut(), v2, v0);
                let r_c = tp.arena_mut().mk_eq_typed(nat, __sw_t391, v1);
                mk_c_imp(tp.arena_mut(), h_c, r_c)
            };
            let __sw_t392 = tp.ref_thm_concl(h.nat_sub_add_cancel, sac_s);
            let __sw_t393 = tp.inst_term(__sw_t392, vec![(0, nat, va), (1, nat, nz), (2, nat, va)],);
            let __sw_t394 = ref_add_zr(tp, va);
            let aa_z = tp.mp(&l, __sw_t393, __sw_t394,);
            let ss_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let __sw_t395 = mk_nat_sub(tp.arena_mut(), v0, v1);
                let l_tm = mk_nat_sub(tp.arena_mut(), __sw_t395, v2);
                let __sw_t396 = mk_nat_add(tp.arena_mut(), v1, v2);
                let r_tm = mk_nat_sub(tp.arena_mut(), v0, __sw_t396);
                tp.arena_mut().mk_eq_typed(nat, l_tm, r_tm)
            };
            let __sw_t397 = tp.ref_thm_concl(h.nat_sub_sub, ss_s);
            let ss_i = tp.inst_term(__sw_t397, vec![(0, nat, va), (1, nat, va), (2, nat, vd)]);
            let szl_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let __sw_t398 = mk_nat_sub(tp.arena_mut(), nz, v0);
                tp.arena_mut().mk_eq_typed(nat, __sw_t398, nz)
            };
            let __sw_t399 = tp.ref_thm_concl(h.nat_sub_zero_l, szl_s);
            let szl_d = tp.inst_term(__sw_t399, vec![(0, nat, vd)]);
            let r_vd = tp.refl(vd);
            let __sw_t400 = tp.sym(a_eq);
            let __sw_t401 = tp.app2_eq(sub_c, r_va, __sw_t400);
            let __sw_t402 = tp.sym(ss_i);
            let __sw_t403 = tp.app2_eq(sub_c, aa_z, r_vd);
            let sab_eq_z = tp.trans_chain(&[__sw_t401, __sw_t402, __sw_t403, szl_d]);
            let __sw_t404 = ref_add_zl(tp, va);
            let z_le_a = ref_le_from_add(tp, nz, va, va, __sw_t404);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let __sw_t405 = tp.app2_eq(le_c, sab_eq_z, r_va);
            let th = tp.eq_mp_rev(__sw_t405, z_le_a);
            let __sw_t406 = tp.exists_elim(&l, ex, 10, nat, th);
            tp.disch(&l, le_ab, __sw_t406)
        };
        // Case b <= a: (a - b) + b = a => (a - b) <= a
        let c2 = {
            let a_ba = tp.assume(le_ba);
            let sar_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let h_c = mk_nat_le(tp.arena_mut(), v1, v0);
                let __sw_t407 = mk_nat_sub(tp.arena_mut(), v0, v1);
                let __sw_t408 = mk_nat_add(tp.arena_mut(), __sw_t407, v1);
                let r_c = tp.arena_mut().mk_eq_typed(nat, __sw_t408, v0);
                mk_c_imp(tp.arena_mut(), h_c, r_c)
            };
            let sar = tp.ref_thm_concl(h.nat_sub_add_right, sar_s);
            let eq = tp.mp(&l, sar, a_ba);
            let __sw_t409 = ref_le_from_add(tp, sab, va, vb, eq);
            tp.disch(&l, le_ba, __sw_t409)
        };
        let _ = goal;
        tp.or_elim(&l, tot, c1, c2)
    })?;

    // nat_sub_lt_of_pos_le: (0 < b) -> (b <= a) -> (a - b < a)
    h.nat_sub_lt_of_pos_le = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_pos = mk_nat_lt(tp.arena_mut(), nz, vb);
        let h_le = mk_nat_le(tp.arena_mut(), vb, va);
        let a_pos = tp.assume(h_pos);
        let a_le = tp.assume(h_le);
        let sar_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let hc = mk_nat_le(tp.arena_mut(), v1, v0);
            let __sw_t410 = mk_nat_sub(tp.arena_mut(), v0, v1);
            let __sw_t411 = mk_nat_add(tp.arena_mut(), __sw_t410, v1);
            let rc = tp.arena_mut().mk_eq_typed(nat, __sw_t411, v0);
            mk_c_imp(tp.arena_mut(), hc, rc)
        };
        let __sw_t412 = tp.ref_thm_concl(h.nat_sub_add_right, sar_s);
        let eq_sab = tp.mp(&l, __sw_t412, a_le);
        // 0 < b => S 0 <= b => S 0 + d = b => S d = b
        let s0 = mk_nat_suc(tp.arena_mut(), nz);
        let __sw_t413 = ref_lt_unf(tp, nz, vb);
        let __sw_t414 = ref_le_unf(tp, s0, vb);
        let __sw_t415 = tp.eq_mp(__sw_t413, a_pos);
        let ex = tp.eq_mp(__sw_t414, __sw_t415);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t416 = mk_nat_add(tp.arena_mut(), s0, vd);
        let eq_d = tp.arena_mut().mk_eq_typed(nat, __sw_t416, vb);
        let a_eqd = tp.assume(eq_d);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t417 = ref_add_zl(tp, vd);
        let __sw_t418 = tp.app_eq(suc_c, __sw_t417);
        let __sw_t419 = tp.sym(__sw_t418);
        let __sw_t420 = ref_add_sl(tp, nz, vd);
        let __sw_t421 = tp.sym(__sw_t420);
        let sd_eq_b = tp.trans_chain(&[__sw_t419, __sw_t421, a_eqd]);
        let sab = mk_nat_sub(tp.arena_mut(), va, vb);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_sab = tp.refl(sab);
        let __sw_t422 = tp.app2_eq(add_c, r_sab, sd_eq_b);
        let eq_sd = tp.trans(__sw_t422, eq_sab);
        let lts = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let s2 = mk_nat_suc(tp.arena_mut(), v2);
            let __sw_t423 = mk_nat_add(tp.arena_mut(), v0, s2);
            let hc = tp.arena_mut().mk_eq_typed(nat, __sw_t423, v1);
            let __sw_t424 = mk_nat_lt(tp.arena_mut(), v0, v1);
            mk_c_imp(tp.arena_mut(), hc, __sw_t424)
        };
        let __sw_t425 = tp.ref_thm_concl(h.nat_lt_from_add_suc, lts);
        let __sw_t426 = tp.inst_term(__sw_t425, vec![(0, nat, sab), (1, nat, va), (2, nat, vd)],);
        let th_lt = tp.mp(&l, __sw_t426, eq_sd,);
        let el = tp.exists_elim(&l, ex, 10, nat, th_lt);
        tp.disch_many(&l, &[h_pos, h_le], el)
    })?;

    // nat_add_le_add_r: (a <= b) -> (a + c <= b + c)
    h.nat_add_le_add_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let hab = mk_nat_le(tp.arena_mut(), va, vb);
        let a_ab = tp.assume(hab);
        let __sw_t427 = ref_le_unf(tp, va, vb);
        let ex = tp.eq_mp(__sw_t427, a_ab);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t428 = mk_nat_add(tp.arena_mut(), va, vd);
        let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t428, vb);
        let a_eq = tp.assume(eq_tm);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let ac = mk_nat_add(tp.arena_mut(), va, vc);
        let bc = mk_nat_add(tp.arena_mut(), vb, vc);
        let r_va = tp.refl(va);
        let r_vc = tp.refl(vc);
        // (a + c) + d = a + (c + d) = a + (d + c) = (a + d) + c = b + c
        let __sw_t429 = ref_add_assoc(tp, va, vc, vd);
        let __sw_t430 = ref_add_comm(tp, vc, vd);
        let __sw_t431 = tp.app2_eq(add_c, r_va, __sw_t430);
        let __sw_t432 = ref_add_assoc(tp, va, vd, vc);
        let __sw_t433 = tp.sym(__sw_t432);
        let __sw_t434 = tp.app2_eq(add_c, a_eq, r_vc);
        let full = tp.trans_chain(&[__sw_t429, __sw_t431, __sw_t433, __sw_t434]);
        let th = ref_le_from_add(tp, ac, bc, vd, full);
        let __sw_t435 = tp.exists_elim(&l, ex, 10, nat, th);
        tp.disch(&l, hab, __sw_t435)
    })?;

    // nat_mul_le_mul_r: (a <= b) -> (a * c <= b * c)
    h.nat_mul_le_mul_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let hab = mk_nat_le(tp.arena_mut(), va, vb);
        let a_ab = tp.assume(hab);
        let __sw_t436 = ref_le_unf(tp, va, vb);
        let ex = tp.eq_mp(__sw_t436, a_ab);
        let vd = tp.arena_mut().mk_fvar(10, nat);
        let __sw_t437 = mk_nat_add(tp.arena_mut(), va, vd);
        let eq_tm = tp.arena_mut().mk_eq_typed(nat, __sw_t437, vb);
        let a_eq = tp.assume(eq_tm);
        let dist_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t438 = mk_nat_add(tp.arena_mut(), v0, v1);
            let l_tm = mk_nat_mul(tp.arena_mut(), __sw_t438, v2);
            let __sw_t439 = mk_nat_mul(tp.arena_mut(), v0, v2);
            let __sw_t440 = mk_nat_mul(tp.arena_mut(), v1, v2);
            let r_tm = mk_nat_add(tp.arena_mut(), __sw_t439, __sw_t440);
            tp.arena_mut().mk_eq_typed(nat, l_tm, r_tm)
        };
        let __sw_t441 = tp.ref_thm_concl(h.nat_mul_distrib_l, dist_s);
        let dist = tp.inst_term(__sw_t441, vec![(0, nat, va), (1, nat, vd), (2, nat, vc)],);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let r_vc = tp.refl(vc);
        let __sw_t442 = tp.sym(dist);
        let __sw_t443 = tp.app2_eq(mul_c, a_eq, r_vc);
        let full = tp.trans(__sw_t442, __sw_t443);
        let mac = mk_nat_mul(tp.arena_mut(), va, vc);
        let mbc = mk_nat_mul(tp.arena_mut(), vb, vc);
        let mdc = mk_nat_mul(tp.arena_mut(), vd, vc);
        let th = ref_le_from_add(tp, mac, mbc, mdc, full);
        let __sw_t444 = tp.exists_elim(&l, ex, 10, nat, th);
        tp.disch(&l, hab, __sw_t444)
    })?;

    // nat_strong_ind: (∀n. (∀m. m < n -> P m) -> P n) -> (∀n. P n)
    h.nat_strong_ind = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let pty = tp.arena_mut().ty_fun(nat, b);
        let vp = tp.arena_mut().mk_fvar(0, pty);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let vm = tp.arena_mut().mk_fvar(2, nat);
        let hyp = {
            let a = tp.arena_mut();
            let lt_mn = mk_nat_lt(a, vm, vn);
            let pm = a.mk_app(vp, vm);
            let __sw_a16 = mk_c_imp(a, lt_mn, pm);
            let ih = mk_c_forall(a, 2, nat, __sw_a16);
            let pn = a.mk_app(vp, vn);
            let __sw_a17 = mk_c_imp(a, ih, pn);
            mk_c_forall(a, 1, nat, __sw_a17)
        };
        let a_h = tp.assume(hyp);
        // Q(n) := ∀m. m < n -> P m
        let q_pred = {
            let a = tp.arena_mut();
            let lt_mn = mk_nat_lt(a, vm, vn);
            let pm = a.mk_app(vp, vm);
            let __sw_a18 = mk_c_imp(a, lt_mn, pm);
            let body = mk_c_forall(a, 2, nat, __sw_a18);
            mk_lam(a, 1, nat, body)
        };
        let nz = mk_nat_zero(tp.arena_mut());
        let q_base = {
            let lt_m0 = mk_nat_lt(tp.arena_mut(), vm, nz);
            let a_lt = tp.assume(lt_m0);
            let sm = mk_nat_suc(tp.arena_mut(), vm);
            let __sw_t445 = ref_lt_unf(tp, vm, nz);
            let le_sm0 = tp.eq_mp(__sw_t445, a_lt);
            let lz_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let __sw_t446 = mk_nat_le(tp.arena_mut(), v0, nz);
                let __sw_t447 = tp.arena_mut().mk_eq_typed(nat, v0, nz);
                tp.arena_mut().mk_eq_typed(b, __sw_t446, __sw_t447)
            };
            let __sw_t448 = tp.ref_thm_concl(h.nat_le_zero_iff, lz_s);
            let __sw_t449 = tp.inst_term(__sw_t448, vec![(0, nat, sm)]);
            let sm_z = tp.eq_mp(__sw_t449, le_sm0);
            let __sw_t450 = nat_suc_neq_zero_step(tp, &nl, vm);
            let f = tp.not_elim(&l, __sw_t450, sm_z);
            let pm = tp.arena_mut().mk_app(vp, vm);
            let __sw_t451 = tp.false_elim(&l, f, pm);
            let __sw_t452 = tp.disch(&l, lt_m0, __sw_t451);
            tp.forall_intro(&l, 2, nat, __sw_t452)
        };
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let qk_app = tp.arena_mut().mk_app(q_pred, vk);
        let a_qk = tp.assume(qk_app);
        let __sw_t453 = tp.beta(q_pred, vk);
        let ih_k = tp.eq_mp(__sw_t453, a_qk);
        let __sw_t454 = tp.forall_elim(&l, a_h, vk);
        let pk_th = tp.mp(&l, __sw_t454, ih_k);
        // For m < S k: m <= k => m = k \/ m < k!
        let lt_msk = mk_nat_lt(tp.arena_mut(), vm, sk);
        let a_lt = tp.assume(lt_msk);
        let lsl_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t455 = mk_nat_suc(tp.arena_mut(), v1);
            let __sw_t456 = mk_nat_lt(tp.arena_mut(), v0, __sw_t455);
            let __sw_t457 = mk_nat_le(tp.arena_mut(), v0, v1);
            tp.arena_mut().mk_eq_typed(b, __sw_t456, __sw_t457)
        };
        let __sw_t458 = tp.ref_thm_concl(h.nat_lt_succ_le, lsl_s);
        let __sw_t459 = tp.inst_term(__sw_t458, vec![(0, nat, vm), (1, nat, vk)]);
        let le_mk = tp.eq_mp(__sw_t459, a_lt,);
        let __sw_t460 = ref_le_unf(tp, vm, vk);
        let ex_d = tp.eq_mp(__sw_t460, le_mk);
        let vd = tp.arena_mut().mk_fvar(11, nat);
        let __sw_t461 = mk_nat_add(tp.arena_mut(), vm, vd);
        let eq_d = tp.arena_mut().mk_eq_typed(nat, __sw_t461, vk);
        let a_eqd = tp.assume(eq_d);
        let cases_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t462 = mk_nat_suc(tp.arena_mut(), v1);
            let __sw_t463 = tp.arena_mut().mk_eq_typed(nat, v0, __sw_t462);
            let __sw_t464 = tp.arena_mut().mk_eq_typed(nat, v0, nz);
            let __sw_t465 = mk_c_exists(tp.arena_mut(), 1, nat, __sw_t463);
            mk_c_or(tp.arena_mut(), __sw_t464, __sw_t465,)
        };
        let __sw_t466 = tp.ref_thm_concl(h.nat_cases_zero_or_suc, cases_s);
        let cases_d = tp.inst_term(__sw_t466, vec![(0, nat, vd)]);
        let d_z = tp.arena_mut().mk_eq_typed(nat, vd, nz);
        let cd0 = {
            let a_dz = tp.assume(d_z);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_vm = tp.refl(vm);
            let __sw_t467 = ref_add_zr(tp, vm);
            let __sw_t468 = tp.sym(__sw_t467);
            let __sw_t469 = tp.sym(a_dz);
            let __sw_t470 = tp.app2_eq(add_c, r_vm, __sw_t469);
            let m_eq_k = tp.trans_chain(&[__sw_t468, __sw_t470, a_eqd]);
            let __sw_t471 = tp.app_eq(vp, m_eq_k);
            let pm = tp.eq_mp_rev(__sw_t471, pk_th);
            tp.disch(&l, d_z, pm)
        };
        let ex_dp = {
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t472 = mk_nat_suc(tp.arena_mut(), v1);
            let __sw_t473 = tp.arena_mut().mk_eq_typed(nat, vd, __sw_t472);
            mk_c_exists(tp.arena_mut(), 1, nat, __sw_t473)
        };
        let vdp = tp.arena_mut().mk_fvar(12, nat);
        let cds = {
            let a_ex = tp.assume(ex_dp);
            let __sw_t474 = mk_nat_suc(tp.arena_mut(), vdp);
            let d_sdp = tp.arena_mut().mk_eq_typed(nat, vd, __sw_t474);
            let a_ds = tp.assume(d_sdp);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_vm = tp.refl(vm);
            let __sw_t475 = tp.sym(a_ds);
            let __sw_t476 = tp.app2_eq(add_c, r_vm, __sw_t475);
            let eq_ms = tp.trans(__sw_t476, a_eqd);
            let lts = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let __sw_t477 = mk_nat_suc(tp.arena_mut(), v2);
                let __sw_t478 = mk_nat_add(tp.arena_mut(), v0, __sw_t477);
                let __sw_t479 = tp.arena_mut().mk_eq_typed(nat, __sw_t478, v1);
                let __sw_t480 = mk_nat_lt(tp.arena_mut(), v0, v1);
                mk_c_imp(tp.arena_mut(), __sw_t479, __sw_t480,)
            };
            let __sw_t481 = tp.ref_thm_concl(h.nat_lt_from_add_suc, lts);
            let __sw_t482 = tp.inst_term(__sw_t481, vec![(0, nat, vm), (1, nat, vk), (2, nat, vdp)]);
            let lt_mk = tp.mp(&l, __sw_t482, eq_ms,);
            let __sw_t483 = tp.forall_elim(&l, ih_k, vm);
            let pm = tp.mp(&l, __sw_t483, lt_mk);
            let __sw_t484 = tp.exists_elim(&l, a_ex, 12, nat, pm);
            tp.disch(&l, ex_dp, __sw_t484)
        };
        let __sw_t485 = tp.or_elim(&l, cases_d, cd0, cds);
        let pm_th = tp.exists_elim(&l, ex_d, 11, nat, __sw_t485);
        let __sw_t486 = tp.disch(&l, lt_msk, pm_th);
        let q_sk_body = tp.forall_intro(&l, 2, nat, __sw_t486);
        let __sw_t487 = tp.beta(q_pred, sk);
        let q_sk_app = tp.eq_mp_rev(__sw_t487, q_sk_body);
        let __sw_t488 = tp.disch(&l, qk_app, q_sk_app);
        let q_step = tp.forall_intro(&l, 10, nat, __sw_t488);
        let all_q = nat_ind_step(tp, &nl, q_pred, q_base, q_step);
        let q_n = tp.forall_elim(&l, all_q, vn);
        let __sw_t489 = tp.forall_elim(&l, a_h, vn);
        let pn = tp.mp(&l, __sw_t489, q_n);
        let all_lam = tp.forall_intro(&l, 1, nat, pn);
        // eta reduce (\n. P n) = P
        let eta_s = {
            let a = tp.arena_mut();
            let ta = a.ty_var(0);
            let tb = a.ty_var(1);
            let ab = a.ty_fun(ta, tb);
            let vf = a.mk_fvar(0, ab);
            let bx = a.mk_bvar(0, ta);
            let fx = a.mk_app(vf, bx);
            let __sw_a19 = a.mk_abs(ta, fx);
            a.mk_eq_typed(ab, __sw_a19, vf)
        };
        let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_s);
        let __sw_t490 = tp.inst_type(eta, vec![(0, nat), (1, b)]);
        let eta_p = tp.inst_term(__sw_t490, vec![(0, pty, vp)]);
        let fa_c = tp.arena_mut().mk_const(C_FORALL, vec![nat]);
        let __sw_t491 = tp.app_eq(fa_c, eta_p);
        let all_p = tp.eq_mp(__sw_t491, all_lam);
        tp.disch(&l, hyp, all_p)
    })?;

    // ---- 8. NAT_MAX ----
    let mk_nat_max_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let le = mk_nat_le(a, vm, vn);
        let body = mk_c_cond(a, nat, le, vn, vm);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    h.nat_max_def =
        admit_or_reuse_def_const(core, C_NAT_MAX, 0, register_nat_arith_sigs, mk_nat_max_rhs)?;
    h.nat_max_unfold = admit_unfold_eq(
        core,
        C_NAT_MAX,
        0,
        h.nat_max_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_nat_arith_sigs,
        mk_nat_max_rhs,
    )?;

    h.nat_max_eq_r = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let h_le = mk_nat_le(tp.arena_mut(), vm, vn);
        let a_le = tp.assume(h_le);
        let u_s = {
            let lhs = mk_nat_max(tp.arena_mut(), vm, vn);
            let rhs = mk_c_cond(tp.arena_mut(), nat, h_le, vn, vm);
            tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let u = tp.ref_thm_concl(h.nat_max_unfold, u_s);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![nat]);
        let le_t = eq_to_true_step(tp, &l, a_le);
        let r_vn = tp.refl(vn);
        let r_vm = tp.refl(vm);
        let __sw_t492 = tp.app_many_eq(cond_c, &[le_t, r_vn, r_vm]);
        let __sw_t493 = tp.cond_true_step(&l, nat, vn, vm);
        let eq = tp.trans_chain(&[u, __sw_t492, __sw_t493]);
        tp.disch(&l, h_le, eq)
    })?;

    h.nat_max_eq_l = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let h_le = mk_nat_le(tp.arena_mut(), vn, vm);
        let a_le = tp.assume(h_le);
        let le_mn = mk_nat_le(tp.arena_mut(), vm, vn);
        let u_s = {
            let lhs = mk_nat_max(tp.arena_mut(), vm, vn);
            let rhs = mk_c_cond(tp.arena_mut(), nat, le_mn, vn, vm);
            tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let u = tp.ref_thm_concl(h.nat_max_unfold, u_s);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let bc = {
            let vb = tp.arena_mut().mk_fvar(0, b);
            let __sw_t494 = tp.arena_mut().mk_eq_typed(b, vb, ct);
            let __sw_t495 = tp.arena_mut().mk_eq_typed(b, vb, cf);
            let s = mk_c_or(tp.arena_mut(), __sw_t494, __sw_t495);
            let __sw_t496 = tp.ref_thm_concl(l.bool_cases, s);
            tp.inst_term(__sw_t496, vec![(0, b, le_mn)])
        };
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![nat]);
        let r_vn = tp.refl(vn);
        let r_vm = tp.refl(vm);
        let c_t_tm = tp.arena_mut().mk_eq_typed(b, le_mn, ct);
        let c1 = {
            let a_t = tp.assume(c_t_tm);
            let __sw_t497 = tp.truth(&l);
            let th_le_mn = tp.eq_mp_rev(a_t, __sw_t497);
            let anti_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let __sw_t498 = mk_nat_le(tp.arena_mut(), v1, v0);
                let __sw_t499 = tp.arena_mut().mk_eq_typed(nat, v0, v1);
                let __sw_t500 = mk_nat_le(tp.arena_mut(), v0, v1);
                let __sw_t501 = mk_c_imp(tp.arena_mut(), __sw_t498, __sw_t499);
                mk_c_imp(tp.arena_mut(), __sw_t500, __sw_t501)
            };
            let __sw_t502 = tp.ref_thm_concl(h.nat_le_antisym, anti_s);
            let __sw_t503 = tp.inst_term(__sw_t502, vec![(0, nat, vn), (1, nat, vm)]);
            let n_eq_m = tp.mp_many(&l, __sw_t503, &[a_le, th_le_mn]);
            let __sw_t504 = tp.app_many_eq(cond_c, &[a_t, r_vn, r_vm]);
            let __sw_t505 = tp.cond_true_step(&l, nat, vn, vm);
            let eq = tp.trans_chain(&[u, __sw_t504, __sw_t505, n_eq_m]);
            tp.disch(&l, c_t_tm, eq)
        };
        let c_f_tm = tp.arena_mut().mk_eq_typed(b, le_mn, cf);
        let c2 = {
            let a_f = tp.assume(c_f_tm);
            let __sw_t506 = tp.app_many_eq(cond_c, &[a_f, r_vn, r_vm]);
            let __sw_t507 = tp.cond_false_step(&l, nat, vn, vm);
            let eq = tp.trans_chain(&[u, __sw_t506, __sw_t507]);
            tp.disch(&l, c_f_tm, eq)
        };
        let __sw_t508 = tp.or_elim(&l, bc, c1, c2);
        tp.disch(&l, h_le, __sw_t508)
    })?;

    // nat_max_pos_l: 0 < max (S 0) x
    h.nat_max_pos_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vx = tp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let one = mk_nat_suc(tp.arena_mut(), nz);
        let le_1x = mk_nat_le(tp.arena_mut(), one, vx);
        let le_x1 = mk_nat_le(tp.arena_mut(), vx, one);
        let tot_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t509 = mk_nat_le(tp.arena_mut(), v0, v1);
            let __sw_t510 = mk_nat_le(tp.arena_mut(), v1, v0);
            mk_c_or(tp.arena_mut(), __sw_t509, __sw_t510)
        };
        let __sw_t511 = tp.ref_thm_concl(h.nat_le_total, tot_s);
        let tot = tp.inst_term(__sw_t511, vec![(0, nat, one), (1, nat, vx)]);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let r_nz = tp.refl(nz);
        let c1 = {
            let a1 = tp.assume(le_1x);
            let mr_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let __sw_t512 = mk_nat_max(tp.arena_mut(), v0, v1);
                let __sw_t513 = mk_nat_le(tp.arena_mut(), v0, v1);
                let __sw_t514 = tp.arena_mut().mk_eq_typed(nat, __sw_t512, v1);
                mk_c_imp(tp.arena_mut(), __sw_t513, __sw_t514)
            };
            let __sw_t515 = tp.ref_thm_concl(h.nat_max_eq_r, mr_s);
            let __sw_t516 = tp.inst_term(__sw_t515, vec![(0, nat, one), (1, nat, vx)]);
            let max_eq = tp.mp(&l, __sw_t516, a1);
            let __sw_t517 = ref_lt_unf(tp, nz, vx);
            let lt_0x = tp.eq_mp_rev(__sw_t517, a1);
            let __sw_t518 = tp.app2_eq(lt_c, r_nz, max_eq);
            let th = tp.eq_mp_rev(__sw_t518, lt_0x);
            tp.disch(&l, le_1x, th)
        };
        let c2 = {
            let a2 = tp.assume(le_x1);
            let ml_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let __sw_t519 = mk_nat_max(tp.arena_mut(), v0, v1);
                let __sw_t520 = mk_nat_le(tp.arena_mut(), v1, v0);
                let __sw_t521 = tp.arena_mut().mk_eq_typed(nat, __sw_t519, v0);
                mk_c_imp(tp.arena_mut(), __sw_t520, __sw_t521)
            };
            let __sw_t522 = tp.ref_thm_concl(h.nat_max_eq_l, ml_s);
            let __sw_t523 = tp.inst_term(__sw_t522, vec![(0, nat, one), (1, nat, vx)]);
            let max_eq = tp.mp(&l, __sw_t523, a2);
            let le_11 = {
                let s = mk_nat_le(tp.arena_mut(), vx, vx);
                let __sw_t524 = tp.ref_thm_concl(h.nat_le_refl, s);
                tp.inst_term(__sw_t524, vec![(0, nat, one)])
            };
            let __sw_t525 = ref_lt_unf(tp, nz, one);
            let lt_01 = tp.eq_mp_rev(__sw_t525, le_11);
            let __sw_t526 = tp.app2_eq(lt_c, r_nz, max_eq);
            let th = tp.eq_mp_rev(__sw_t526, lt_01);
            tp.disch(&l, le_x1, th)
        };
        tp.or_elim(&l, tot, c1, c2)
    })?;

    // ---- 9. NAT_DIV, NAT_MOD & Euclidean Division ----
    let mk_nat_div_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vq = a.mk_fvar(2, nat);
        let vr = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(a);
        let b_z = a.mk_eq_typed(nat, vb, nz);
        let r_lt_b = mk_nat_lt(a, vr, vb);
        let qb = mk_nat_mul(a, vq, vb);
        let qbr = mk_nat_add(a, qb, vr);
        let eq_a = a.mk_eq_typed(nat, va, qbr);
        let __sw_a20 = mk_c_and(a, r_lt_b, eq_a);
        let ex_r = mk_c_exists(a, 3, nat, __sw_a20);
        let pred = mk_lam(a, 2, nat, ex_r);
        let ch = a.mk_const(CONST_CHOICE, vec![nat]);
        let chosen = a.mk_app(ch, pred);
        let body = mk_c_cond(a, nat, b_z, nz, chosen);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let mk_nat_mod_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let d = mk_nat_div(a, va, vb);
        let db = mk_nat_mul(a, d, vb);
        let body = mk_nat_sub(a, va, db);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    h.nat_div_def =
        admit_or_reuse_def_const(core, C_NAT_DIV, 0, register_nat_arith_sigs, mk_nat_div_rhs)?;
    h.nat_div_unfold = admit_unfold_eq(
        core,
        C_NAT_DIV,
        0,
        h.nat_div_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_nat_arith_sigs,
        mk_nat_div_rhs,
    )?;
    h.nat_mod_def =
        admit_or_reuse_def_const(core, C_NAT_MOD, 0, register_nat_arith_sigs, mk_nat_mod_rhs)?;
    h.nat_mod_unfold = admit_unfold_eq(
        core,
        C_NAT_MOD,
        0,
        h.nat_mod_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_nat_arith_sigs,
        mk_nat_mod_rhs,
    )?;

    // nat_div_mod_ex: (0 < b) -> (∃q r. r < b ∧ a = q * b + r)
    h.nat_div_mod_ex = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vq = tp.arena_mut().mk_fvar(2, nat);
        let vr = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_pos = mk_nat_lt(tp.arena_mut(), nz, vb);
        let a_pos = tp.assume(h_pos);
        let mk_ex = |a: &mut HolArena, x: TermId| -> TermId {
            let r_lt_b = mk_nat_lt(a, vr, vb);
            let __sw_a21 = mk_nat_mul(a, vq, vb);
            let qbr = mk_nat_add(a, __sw_a21, vr);
            let eq = a.mk_eq_typed(nat, x, qbr);
            let __sw_a22 = mk_c_and(a, r_lt_b, eq);
            let ex_r = mk_c_exists(a, 3, nat, __sw_a22);
            mk_c_exists(a, 2, nat, ex_r)
        };
        let pred = {
            let body = mk_ex(tp.arena_mut(), va);
            mk_lam(tp.arena_mut(), 0, nat, body)
        };
        let intro_qr = |tp: &mut TheoryProof<'_>, x: TermId, q: TermId, r: TermId, th_lt: Step, th_eq: Step| -> Step {
            let conj = tp.conj(&l, th_lt, th_eq);
            let pr = {
                let a = tp.arena_mut();
                let r_lt = mk_nat_lt(a, vr, vb);
                let __sw_a23 = mk_nat_mul(a, q, vb);
                let qbr = mk_nat_add(a, __sw_a23, vr);
                let __sw_a24 = a.mk_eq_typed(nat, x, qbr);
                let __sw_a25 = mk_c_and(a, r_lt, __sw_a24);
                mk_lam(a, 3, nat, __sw_a25)
            };
            let ex_r = tp.exists_intro(&l, nat, pr, r, conj);
            let pq = {
                let a = tp.arena_mut();
                let r_lt = mk_nat_lt(a, vr, vb);
                let __sw_a26 = mk_nat_mul(a, vq, vb);
                let qbr = mk_nat_add(a, __sw_a26, vr);
                let __sw_a27 = a.mk_eq_typed(nat, x, qbr);
                let __sw_a28 = mk_c_and(a, r_lt, __sw_a27);
                let er = mk_c_exists(a, 3, nat, __sw_a28);
                mk_lam(a, 2, nat, er)
            };
            tp.exists_intro(&l, nat, pq, q, ex_r)
        };
        // Base a = 0: q = 0, r = 0
        let base = {
            let __sw_t527 = mk_nat_mul(tp.arena_mut(), nz, vb);
            let __sw_t528 = ref_add_zr(tp, __sw_t527);
            let __sw_t529 = ref_mul_zl(tp, vb);
            let __sw_t530 = tp.trans(__sw_t528, __sw_t529);
            let eq0 = tp.sym(__sw_t530);
            intro_qr(tp, nz, nz, nz, a_pos, eq0)
        };
        // Step k -> S k: given r < b ∧ k = q*b + r, test S r < b vs S r = b
        let vk = tp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let pk_app = tp.arena_mut().mk_app(pred, vk);
        let a_pk = tp.assume(pk_app);
        let __sw_t531 = tp.beta(pred, vk);
        let ex_k = tp.eq_mp(__sw_t531, a_pk);
        let ex_rk_tm = {
            let a = tp.arena_mut();
            let r_lt = mk_nat_lt(a, vr, vb);
            let __sw_a29 = mk_nat_mul(a, vq, vb);
            let qbr = mk_nat_add(a, __sw_a29, vr);
            let __sw_a30 = a.mk_eq_typed(nat, vk, qbr);
            let __sw_a31 = mk_c_and(a, r_lt, __sw_a30);
            mk_c_exists(a, 3, nat, __sw_a31)
        };
        let a_exr = tp.assume(ex_rk_tm);
        let conj_kr = {
            let a = tp.arena_mut();
            let r_lt = mk_nat_lt(a, vr, vb);
            let __sw_a32 = mk_nat_mul(a, vq, vb);
            let qbr = mk_nat_add(a, __sw_a32, vr);
            let __sw_a33 = a.mk_eq_typed(nat, vk, qbr);
            mk_c_and(a, r_lt, __sw_a33)
        };
        let a_ckr = tp.assume(conj_kr);
        let th_r_lt_b = tp.conj_l(&l, a_ckr);
        let th_k_eq = tp.conj_r(&l, a_ckr);
        let sr = mk_nat_suc(tp.arena_mut(), vr);
        let __sw_t532 = ref_lt_unf(tp, vr, vb);
        let le_srb = tp.eq_mp(__sw_t532, th_r_lt_b);
        // S r <= b -> either b <= S r (so S r = b, take q' = S q, r' = 0) or NOT(b <= S r) (so S r < b, take q' = q, r' = S r)
        let le_bsr = mk_nat_le(tp.arena_mut(), vb, sr);
        let em = {
            let v0 = tp.arena_mut().mk_fvar(0, b);
            let __sw_t533 = mk_c_not(tp.arena_mut(), v0);
            let s = mk_c_or(tp.arena_mut(), v0, __sw_t533);
            let __sw_t534 = tp.ref_thm_concl(l.excluded_middle, s);
            tp.inst_term(__sw_t534, vec![(0, b, le_bsr)])
        };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let case_eq = {
            let a_bsr = tp.assume(le_bsr);
            let anti_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let __sw_t535 = mk_nat_le(tp.arena_mut(), v1, v0);
                let __sw_t536 = tp.arena_mut().mk_eq_typed(nat, v0, v1);
                let __sw_t537 = mk_nat_le(tp.arena_mut(), v0, v1);
                let __sw_t538 = mk_c_imp(tp.arena_mut(), __sw_t535, __sw_t536);
                mk_c_imp(tp.arena_mut(), __sw_t537, __sw_t538)
            };
            let __sw_t539 = tp.ref_thm_concl(h.nat_le_antisym, anti_s);
            let __sw_t540 = tp.inst_term(__sw_t539, vec![(0, nat, sr), (1, nat, vb)]);
            let sr_eq_b = tp.mp_many(&l, __sw_t540, &[le_srb, a_bsr],);
            // S k = S (q*b + r) = q*b + S r = q*b + b = b + q*b = (S q)*b = (S q)*b + 0
            let qb = mk_nat_mul(tp.arena_mut(), vq, vb);
            let r_qb = tp.refl(qb);
            let sq = mk_nat_suc(tp.arena_mut(), vq);
            let sqb = mk_nat_mul(tp.arena_mut(), sq, vb);
            let __sw_t541 = tp.app_eq(suc_c, th_k_eq);
            let __sw_t542 = ref_add_sr(tp, qb, vr);
            let __sw_t543 = tp.sym(__sw_t542);
            let __sw_t544 = tp.app2_eq(add_c, r_qb, sr_eq_b);
            let __sw_t545 = ref_add_comm(tp, qb, vb);
            let __sw_t546 = ref_mul_sl(tp, vq, vb);
            let __sw_t547 = tp.sym(__sw_t546);
            let __sw_t548 = ref_add_zr(tp, sqb);
            let __sw_t549 = tp.sym(__sw_t548);
            let sk_eq = tp.trans_chain(&[__sw_t541, __sw_t543, __sw_t544, __sw_t545, __sw_t547, __sw_t549]);
            let __sw_t550 = intro_qr(tp, sk, sq, nz, a_pos, sk_eq);
            tp.disch(&l, le_bsr, __sw_t550)
        };
        let not_le_bsr = mk_c_not(tp.arena_mut(), le_bsr);
        let case_lt = {
            let a_nbsr = tp.assume(not_le_bsr);
            let nle_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let __sw_t551 = mk_nat_le(tp.arena_mut(), v0, v1);
                let __sw_t552 = mk_c_not(tp.arena_mut(), __sw_t551);
                let __sw_t553 = mk_nat_lt(tp.arena_mut(), v1, v0);
                tp.arena_mut().mk_eq_typed(b, __sw_t552, __sw_t553)
            };
            let __sw_t554 = tp.ref_thm_concl(h.nat_not_le_iff_lt, nle_s);
            let __sw_t555 = tp.inst_term(__sw_t554, vec![(0, nat, vb), (1, nat, sr)]);
            let sr_lt_b = tp.eq_mp(__sw_t555, a_nbsr,);
            let qb = mk_nat_mul(tp.arena_mut(), vq, vb);
            let __sw_t556 = ref_add_sr(tp, qb, vr);
            let __sw_t557 = tp.app_eq(suc_c, th_k_eq);
            let __sw_t558 = tp.sym(__sw_t556);
            let sk_eq = tp.trans(__sw_t557, __sw_t558);
            let __sw_t559 = intro_qr(tp, sk, vq, sr, sr_lt_b, sk_eq);
            tp.disch(&l, not_le_bsr, __sw_t559)
        };
        let res_qr = tp.or_elim(&l, em, case_eq, case_lt);
        let el_r = tp.exists_elim(&l, a_exr, 3, nat, res_qr);
        let el_q = tp.exists_elim(&l, ex_k, 2, nat, el_r);
        let __sw_t560 = tp.beta(pred, sk);
        let psk = tp.eq_mp_rev(__sw_t560, el_q);
        let __sw_t561 = tp.disch(&l, pk_app, psk);
        let step = tp.forall_intro(&l, 10, nat, __sw_t561);
        let all = nat_ind_step(tp, &nl, pred, base, step);
        let __sw_t562 = tp.forall_elim(&l, all, va);
        tp.disch(&l, h_pos, __sw_t562)
    })?;

    // nat_div_mod_spec: (0 < b) -> (MOD a b < b ∧ a = (DIV a b) * b + MOD a b)
    h.nat_div_mod_spec = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vq = tp.arena_mut().mk_fvar(2, nat);
        let vr = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_pos = mk_nat_lt(tp.arena_mut(), nz, vb);
        let a_pos = tp.assume(h_pos);
        // b != 0 so DIV a b = CHOICE pred
        let neq_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t563 = tp.arena_mut().mk_eq_typed(nat, v0, v1);
            let __sw_t564 = mk_nat_lt(tp.arena_mut(), v0, v1);
            let __sw_t565 = mk_c_not(tp.arena_mut(), __sw_t563);
            mk_c_imp(tp.arena_mut(), __sw_t564, __sw_t565)
        };
        let __sw_t566 = tp.ref_thm_concl(h.nat_lt_neq, neq_s);
        let __sw_t567 = tp.inst_term(__sw_t566, vec![(0, nat, nz), (1, nat, vb)]);
        let z_neq_b = tp.mp(&l, __sw_t567, a_pos);
        let b_eq_z = tp.arena_mut().mk_eq_typed(nat, vb, nz);
        let b_neq_z = {
            let a_bz = tp.assume(b_eq_z);
            let __sw_t568 = tp.sym(a_bz);
            let __sw_t569 = tp.not_elim(&l, z_neq_b, __sw_t568);
            tp.not_intro(&l, b_eq_z, __sw_t569)
        };
        let bz_f = not_to_eq_false(tp, &l, b_neq_z);
        let pred_q = {
            let a = tp.arena_mut();
            let r_lt_b = mk_nat_lt(a, vr, vb);
            let __sw_a34 = mk_nat_mul(a, vq, vb);
            let qbr = mk_nat_add(a, __sw_a34, vr);
            let __sw_a35 = a.mk_eq_typed(nat, va, qbr);
            let __sw_a36 = mk_c_and(a, r_lt_b, __sw_a35);
            let __sw_a37 = mk_c_exists(a, 3, nat, __sw_a36);
            mk_lam(a, 2, nat, __sw_a37)
        };
        let ch_q = {
            let ch = tp.arena_mut().mk_const(CONST_CHOICE, vec![nat]);
            tp.arena_mut().mk_app(ch, pred_q)
        };
        let div_ab = mk_nat_div(tp.arena_mut(), va, vb);
        let div_eq_ch = {
            let u_s = {
                let lhs = mk_nat_div(tp.arena_mut(), va, vb);
                let rhs = mk_c_cond(tp.arena_mut(), nat, b_eq_z, nz, ch_q);
                tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
            };
            let u = tp.ref_thm_concl(h.nat_div_unfold, u_s);
            let cond_c = tp.arena_mut().mk_const(C_COND, vec![nat]);
            let r_nz = tp.refl(nz);
            let r_ch = tp.refl(ch_q);
            let __sw_t570 = tp.app_many_eq(cond_c, &[bz_f, r_nz, r_ch]);
            let __sw_t571 = tp.cond_false_step(&l, nat, nz, ch_q);
            tp.trans_chain(&[u, __sw_t570, __sw_t571])
        };
        // From nat_div_mod_ex, apply choice_inst -> ∃r. r < b ∧ a = (DIV a b)*b + r
        let ex_s = {
            let a = tp.arena_mut();
            let r_lt_b = mk_nat_lt(a, vr, vb);
            let __sw_a38 = mk_nat_mul(a, vq, vb);
            let qbr = mk_nat_add(a, __sw_a38, vr);
            let __sw_a39 = a.mk_eq_typed(nat, va, qbr);
            let __sw_a40 = mk_c_and(a, r_lt_b, __sw_a39);
            let __sw_a41 = mk_c_exists(a, 3, nat, __sw_a40);
            let ex_qr = mk_c_exists(a, 2, nat, __sw_a41);
            mk_c_imp(a, h_pos, ex_qr)
        };
        let __sw_t572 = tp.ref_thm_concl(h.nat_div_mod_ex, ex_s);
        let ex_qr = tp.mp(&l, __sw_t572, a_pos);
        let ex_rq_tm = {
            let a = tp.arena_mut();
            let r_lt_b = mk_nat_lt(a, vr, vb);
            let __sw_a42 = mk_nat_mul(a, vq, vb);
            let qbr = mk_nat_add(a, __sw_a42, vr);
            let __sw_a43 = a.mk_eq_typed(nat, va, qbr);
            let __sw_a44 = mk_c_and(a, r_lt_b, __sw_a43);
            mk_c_exists(a, 3, nat, __sw_a44)
        };
        let a_exr = tp.assume(ex_rq_tm);
        let __sw_t573 = tp.beta(pred_q, vq);
        let p_q = tp.eq_mp_rev(__sw_t573, a_exr);
        let __sw_t574 = tp.choice_inst(&l, nat, pred_q, vq);
        let p_ch = tp.mp(&l, __sw_t574, p_q);
        let __sw_t575 = tp.sym(div_eq_ch);
        let __sw_t576 = tp.app_eq(pred_q, __sw_t575);
        let p_div = tp.eq_mp(__sw_t576, p_ch);
        let __sw_t577 = tp.beta(pred_q, div_ab);
        let __sw_t578 = tp.eq_mp(__sw_t577, p_div);
        let ex_r_div = tp.exists_elim(&l, ex_qr, 2, nat, __sw_t578);
        // Eliminate r: r < b ∧ a = (DIV a b)*b + r => MOD a b = a - (DIV a b)*b = r!
        let conj_r = {
            let a = tp.arena_mut();
            let r_lt_b = mk_nat_lt(a, vr, vb);
            let __sw_a45 = mk_nat_mul(a, div_ab, vb);
            let qbr = mk_nat_add(a, __sw_a45, vr);
            let __sw_a46 = a.mk_eq_typed(nat, va, qbr);
            mk_c_and(a, r_lt_b, __sw_a46)
        };
        let a_cr = tp.assume(conj_r);
        let th_r_lt = tp.conj_l(&l, a_cr);
        let th_a_eq = tp.conj_r(&l, a_cr);
        let db = mk_nat_mul(tp.arena_mut(), div_ab, vb);
        let mod_u_s = {
            let lhs = mk_nat_mod(tp.arena_mut(), va, vb);
            let rhs = mk_nat_sub(tp.arena_mut(), va, db);
            tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let mod_u = tp.ref_thm_concl(h.nat_mod_unfold, mod_u_s);
        let sac_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t579 = mk_nat_add(tp.arena_mut(), v0, v1);
            let __sw_t580 = mk_nat_sub(tp.arena_mut(), v2, v0);
            let __sw_t581 = tp.arena_mut().mk_eq_typed(nat, __sw_t579, v2);
            let __sw_t582 = tp.arena_mut().mk_eq_typed(nat, __sw_t580, v1);
            mk_c_imp(tp.arena_mut(), __sw_t581, __sw_t582)
        };
        let __sw_t583 = tp.ref_thm_concl(h.nat_sub_add_cancel, sac_s);
        let __sw_t584 = tp.inst_term(__sw_t583, vec![(0, nat, db), (1, nat, vr), (2, nat, va)]);
        let __sw_t585 = tp.sym(th_a_eq);
        let sub_eq_r = tp.mp(&l, __sw_t584, __sw_t585,);
        let mod_eq_r = tp.trans(mod_u, sub_eq_r);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let r_vb = tp.refl(vb);
        let __sw_t586 = tp.app2_eq(lt_c, mod_eq_r, r_vb);
        let mod_lt_b = tp.eq_mp_rev(__sw_t586, th_r_lt);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_db = tp.refl(db);
        let __sw_t587 = tp.sym(mod_eq_r);
        let __sw_t588 = tp.app2_eq(add_c, r_db, __sw_t587);
        let a_eq_dm = tp.trans(th_a_eq, __sw_t588);
        let both = tp.conj(&l, mod_lt_b, a_eq_dm);
        let __sw_t589 = tp.exists_elim(&l, ex_r_div, 3, nat, both);
        tp.disch(&l, h_pos, __sw_t589)
    })?;

    // nat_div_mod_unique: (0 < b) -> (r < b) -> (a = q * b + r) -> (DIV a b = q ∧ MOD a b = r)
    h.nat_div_mod_unique = admit_thm_nat_arith(core, |tp| {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vq = tp.arena_mut().mk_fvar(2, nat);
        let vr = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_pos = mk_nat_lt(tp.arena_mut(), nz, vb);
        let h_rlt = mk_nat_lt(tp.arena_mut(), vr, vb);
        let __sw_t590 = mk_nat_mul(tp.arena_mut(), vq, vb);
        let __sw_t591 = mk_nat_add(tp.arena_mut(), __sw_t590, vr);
        let h_eq = tp.arena_mut().mk_eq_typed(nat, va, __sw_t591);
        let a_pos = tp.assume(h_pos);
        let a_rlt = tp.assume(h_rlt);
        let a_eq = tp.assume(h_eq);
        let d_tm = mk_nat_div(tp.arena_mut(), va, vb);
        let m_tm = mk_nat_mod(tp.arena_mut(), va, vb);
        let spec_s = {
            let c1 = mk_nat_lt(tp.arena_mut(), m_tm, vb);
            let __sw_t592 = mk_nat_mul(tp.arena_mut(), d_tm, vb);
            let __sw_t593 = mk_nat_add(tp.arena_mut(), __sw_t592, m_tm);
            let c2 = tp.arena_mut().mk_eq_typed(nat, va, __sw_t593);
            let __sw_t594 = mk_c_and(tp.arena_mut(), c1, c2);
            mk_c_imp(tp.arena_mut(), h_pos, __sw_t594)
        };
        let __sw_t595 = tp.ref_thm_concl(h.nat_div_mod_spec, spec_s);
        let spec = tp.mp(&l, __sw_t595, a_pos);
        let th_mlt = tp.conj_l(&l, spec);
        let th_aeq_dm = tp.conj_r(&l, spec);

        // Helper: from q1 * b + r1 = q2 * b + r2 and r1 < b, prove q1 <= q2 (by contradiction from q2 < q1)!
        let prove_q_le = |tp: &mut TheoryProof<'_>, q1: TermId, r1: TermId, q2: TermId, r2: TermId, eq_both: Step, r2_lt: Step| -> Step {
            // If ¬(q1 <= q2) then q2 < q1 => S q2 <= q1 => (S q2)*b <= q1*b <= q1*b + r1 = q2*b + r2 < q2*b + b = (S q2)*b, contradiction!
            let le_12 = mk_nat_le(tp.arena_mut(), q1, q2);
            let em = {
                let v0 = tp.arena_mut().mk_fvar(0, b);
                let __sw_t596 = mk_c_not(tp.arena_mut(), v0);
                let s = mk_c_or(tp.arena_mut(), v0, __sw_t596);
                let __sw_t597 = tp.ref_thm_concl(l.excluded_middle, s);
                tp.inst_term(__sw_t597, vec![(0, b, le_12)])
            };
            let __sw_t598 = tp.assume(le_12);
            let c1 = tp.disch(&l, le_12, __sw_t598);
            let nle = mk_c_not(tp.arena_mut(), le_12);
            let c2 = {
                let a_nle = tp.assume(nle);
                let nle_s = {
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let __sw_t599 = mk_nat_le(tp.arena_mut(), v0, v1);
                    let __sw_t600 = mk_c_not(tp.arena_mut(), __sw_t599);
                    let __sw_t601 = mk_nat_lt(tp.arena_mut(), v1, v0);
                    tp.arena_mut().mk_eq_typed(b, __sw_t600, __sw_t601)
                };
                let __sw_t602 = tp.ref_thm_concl(h.nat_not_le_iff_lt, nle_s);
                let __sw_t603 = tp.inst_term(__sw_t602, vec![(0, nat, q1), (1, nat, q2)]);
                let lt_21 = tp.eq_mp(__sw_t603, a_nle);
                let sq2 = mk_nat_suc(tp.arena_mut(), q2);
                let __sw_t604 = ref_lt_unf(tp, q2, q1);
                let le_sq2_q1 = tp.eq_mp(__sw_t604, lt_21);
                let mlm_s = {
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let v2 = tp.arena_mut().mk_fvar(2, nat);
                    let __sw_t605 = mk_nat_mul(tp.arena_mut(), v0, v2);
                    let __sw_t606 = mk_nat_mul(tp.arena_mut(), v1, v2);
                    let __sw_t607 = mk_nat_le(tp.arena_mut(), v0, v1);
                    let __sw_t608 = mk_nat_le(tp.arena_mut(), __sw_t605, __sw_t606);
                    mk_c_imp(tp.arena_mut(), __sw_t607, __sw_t608)
                };
                let __sw_t609 = tp.ref_thm_concl(h.nat_mul_le_mul_r, mlm_s);
                let __sw_t610 = tp.inst_term(__sw_t609, vec![(0, nat, sq2), (1, nat, q1), (2, nat, vb)]);
                let le_sq2b_q1b = tp.mp(&l, __sw_t610, le_sq2_q1);
                let q1b = mk_nat_mul(tp.arena_mut(), q1, vb);
                let q2b = mk_nat_mul(tp.arena_mut(), q2, vb);
                let sq2b = mk_nat_mul(tp.arena_mut(), sq2, vb);
                let q1b_r1 = mk_nat_add(tp.arena_mut(), q1b, r1);
                let q2b_r2 = mk_nat_add(tp.arena_mut(), q2b, r2);
                let le_q1b_sum = {
                    let lar_s = {
                        let v0 = tp.arena_mut().mk_fvar(0, nat);
                        let v1 = tp.arena_mut().mk_fvar(1, nat);
                        let __sw_t611 = mk_nat_add(tp.arena_mut(), v0, v1);
                        mk_nat_le(tp.arena_mut(), v0, __sw_t611)
                    };
                    let __sw_t612 = tp.ref_thm_concl(h.nat_le_add_r, lar_s);
                    tp.inst_term(__sw_t612, vec![(0, nat, q1b), (1, nat, r1)])
                };
                let tr_le_s = {
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let v2 = tp.arena_mut().mk_fvar(2, nat);
                    let __sw_t613 = mk_nat_le(tp.arena_mut(), v1, v2);
                    let __sw_t614 = mk_nat_le(tp.arena_mut(), v0, v2);
                    let __sw_t615 = mk_nat_le(tp.arena_mut(), v0, v1);
                    let __sw_t616 = mk_c_imp(tp.arena_mut(), __sw_t613, __sw_t614);
                    mk_c_imp(tp.arena_mut(), __sw_t615, __sw_t616)
                };
                let __sw_t617 = tp.ref_thm_concl(h.nat_le_trans, tr_le_s);
                let __sw_t618 = tp.inst_term(__sw_t617, vec![(0, nat, sq2b), (1, nat, q1b), (2, nat, q1b_r1)]);
                let le_sq2b_sum1 = tp.mp_many(&l, __sw_t618, &[le_sq2b_q1b, le_q1b_sum]);
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let r_sq2b = tp.refl(sq2b);
                let __sw_t619 = tp.app2_eq(le_c, r_sq2b, eq_both);
                let le_sq2b_sum2 = tp.eq_mp(__sw_t619, le_sq2b_sum1);
                // q2*b + r2 < q2*b + b = b + q2*b = (S q2)*b:
                // From r2 < b => S r2 <= b => (S r2) + q2*b <= b + q2*b => S(q2*b + r2) <= (S q2)*b
                let sr2 = mk_nat_suc(tp.arena_mut(), r2);
                let __sw_t620 = ref_lt_unf(tp, r2, vb);
                let le_sr2_b = tp.eq_mp(__sw_t620, r2_lt);
                let ala_s = {
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let v2 = tp.arena_mut().mk_fvar(2, nat);
                    let __sw_t621 = mk_nat_add(tp.arena_mut(), v0, v2);
                    let __sw_t622 = mk_nat_add(tp.arena_mut(), v1, v2);
                    let __sw_t623 = mk_nat_le(tp.arena_mut(), v0, v1);
                    let __sw_t624 = mk_nat_le(tp.arena_mut(), __sw_t621, __sw_t622);
                    mk_c_imp(tp.arena_mut(), __sw_t623, __sw_t624)
                };
                let __sw_t625 = tp.ref_thm_concl(h.nat_add_le_add_r, ala_s);
                let __sw_t626 = tp.inst_term(__sw_t625, vec![(0, nat, sr2), (1, nat, vb), (2, nat, q2b)]);
                let le_sr2_q2b = tp.mp(&l, __sw_t626, le_sr2_b);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let __sw_t627 = ref_add_sl(tp, r2, q2b);
                let __sw_t628 = ref_add_comm(tp, r2, q2b);
                let __sw_t629 = tp.app_eq(suc_c, __sw_t628);
                let lhs_eq = tp.trans_chain(&[__sw_t627, __sw_t629]);
                let __sw_t630 = ref_mul_sl(tp, q2, vb);
                let rhs_eq = tp.sym(__sw_t630);
                let __sw_t631 = tp.app2_eq(le_c, lhs_eq, rhs_eq);
                let le_s_sum2 = tp.eq_mp(__sw_t631, le_sr2_q2b);
                let __sw_t632 = ref_lt_unf(tp, q2b_r2, sq2b);
                let lt_sum2_sq2b = tp.eq_mp_rev(__sw_t632, le_s_sum2);
                let le_lt_s = {
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let v2 = tp.arena_mut().mk_fvar(2, nat);
                    let __sw_t633 = mk_nat_lt(tp.arena_mut(), v1, v2);
                    let __sw_t634 = mk_nat_lt(tp.arena_mut(), v0, v2);
                    let __sw_t635 = mk_nat_le(tp.arena_mut(), v0, v1);
                    let __sw_t636 = mk_c_imp(tp.arena_mut(), __sw_t633, __sw_t634);
                    mk_c_imp(tp.arena_mut(), __sw_t635, __sw_t636)
                };
                let __sw_t637 = tp.ref_thm_concl(h.nat_le_lt_trans, le_lt_s);
                let __sw_t638 = tp.inst_term(__sw_t637, vec![(0, nat, sq2b), (1, nat, q2b_r2), (2, nat, sq2b)]);
                let lt_self = tp.mp_many(&l, __sw_t638, &[le_sq2b_sum2, lt_sum2_sq2b],);
                let __sw_t639 = mk_nat_lt(tp.arena_mut(), va, va);
                let irr_s = mk_c_not(tp.arena_mut(), __sw_t639);
                let __sw_t640 = tp.ref_thm_concl(h.nat_lt_irrefl, irr_s);
                let irr = tp.inst_term(__sw_t640, vec![(0, nat, sq2b)]);
                let f = tp.not_elim(&l, irr, lt_self);
                let __sw_t641 = tp.false_elim(&l, f, le_12);
                tp.disch(&l, nle, __sw_t641)
            };
            tp.or_elim(&l, em, c1, c2)
        };

        let __sw_t642 = tp.sym(th_aeq_dm);
        let eq_dm_qr = tp.trans(__sw_t642, a_eq);
        let le_dq = prove_q_le(tp, d_tm, m_tm, vq, vr, eq_dm_qr, a_rlt);
        let __sw_t643 = tp.sym(eq_dm_qr);
        let le_qd = prove_q_le(tp, vq, vr, d_tm, m_tm, __sw_t643, th_mlt);
        let anti_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t644 = mk_nat_le(tp.arena_mut(), v1, v0);
            let __sw_t645 = tp.arena_mut().mk_eq_typed(nat, v0, v1);
            let __sw_t646 = mk_nat_le(tp.arena_mut(), v0, v1);
            let __sw_t647 = mk_c_imp(tp.arena_mut(), __sw_t644, __sw_t645);
            mk_c_imp(tp.arena_mut(), __sw_t646, __sw_t647)
        };
        let __sw_t648 = tp.ref_thm_concl(h.nat_le_antisym, anti_s);
        let __sw_t649 = tp.inst_term(__sw_t648, vec![(0, nat, d_tm), (1, nat, vq)]);
        let d_eq_q = tp.mp_many(&l, __sw_t649, &[le_dq, le_qd]);
        // Now cancel q*b from both sides to get m_tm = vr
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_vb = tp.refl(vb);
        let r_m = tp.refl(m_tm);
        let __sw_t650 = tp.sym(d_eq_q);
        let __sw_t651 = tp.app2_eq(mul_c, __sw_t650, r_vb);
        let __sw_t652 = tp.app2_eq(add_c, __sw_t651, r_m);
        let qb_m_eq_qb_r = tp.trans(__sw_t652, eq_dm_qr);
        let cancel_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t653 = mk_nat_add(tp.arena_mut(), v0, v1);
            let __sw_t654 = mk_nat_add(tp.arena_mut(), v0, v2);
            let __sw_t655 = tp.arena_mut().mk_eq_typed(nat, __sw_t653, __sw_t654);
            let __sw_t656 = tp.arena_mut().mk_eq_typed(nat, v1, v2);
            mk_c_imp(tp.arena_mut(), __sw_t655, __sw_t656)
        };
        let qb = mk_nat_mul(tp.arena_mut(), vq, vb);
        let __sw_t657 = tp.ref_thm_concl(h.nat_add_cancel_l, cancel_s);
        let __sw_t658 = tp.inst_term(__sw_t657, vec![(0, nat, qb), (1, nat, m_tm), (2, nat, vr)]);
        let m_eq_r = tp.mp(&l, __sw_t658, qb_m_eq_qb_r);
        let __sw_t659 = tp.conj(&l, d_eq_q, m_eq_r);
        tp.disch_many(&l, &[h_pos, h_rlt, h_eq], __sw_t659)
    })?;

    // Derive the handy div/mod corollaries: nat_mod_lt, nat_div_mul_le, nat_lt_succ_div_mul, nat_mod_of_lt, nat_mod_add_cancel, nat_mod_mul_compat
    let ref_dm_spec = |tp: &mut TheoryProof<'_>, a_tm: TermId, b_tm: TermId, th_pos: Step| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_pos = mk_nat_lt(tp.arena_mut(), nz, v1);
        let d = mk_nat_div(tp.arena_mut(), v0, v1);
        let m = mk_nat_mod(tp.arena_mut(), v0, v1);
        let c1 = mk_nat_lt(tp.arena_mut(), m, v1);
        let __sw_t660 = mk_nat_mul(tp.arena_mut(), d, v1);
        let __sw_t661 = mk_nat_add(tp.arena_mut(), __sw_t660, m);
        let c2 = tp.arena_mut().mk_eq_typed(nat, v0, __sw_t661);
        let __sw_t662 = mk_c_and(tp.arena_mut(), c1, c2);
        let schema = mk_c_imp(tp.arena_mut(), h_pos, __sw_t662);
        let __sw_t663 = tp.ref_thm_concl(h.nat_div_mod_spec, schema);
        let i = tp.inst_term(__sw_t663, vec![(0, nat, a_tm), (1, nat, b_tm)]);
        tp.mp(&l, i, th_pos)
    };
    let ref_dm_uniq =
        |tp: &mut TheoryProof<'_>, a_tm: TermId, b_tm: TermId, q_tm: TermId, r_tm: TermId, th_pos: Step, th_rlt: Step, th_eq: Step| -> Step {
            let nat = ty_nat(tp.arena_mut());
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let v3 = tp.arena_mut().mk_fvar(3, nat);
            let nz = mk_nat_zero(tp.arena_mut());
            let h1 = mk_nat_lt(tp.arena_mut(), nz, v1);
            let h2 = mk_nat_lt(tp.arena_mut(), v3, v1);
            let __sw_t664 = mk_nat_mul(tp.arena_mut(), v2, v1);
            let __sw_t665 = mk_nat_add(tp.arena_mut(), __sw_t664, v3);
            let h3 = tp.arena_mut().mk_eq_typed(nat, v0, __sw_t665);
            let __sw_t666 = mk_nat_div(tp.arena_mut(), v0, v1);
            let c1 = tp.arena_mut().mk_eq_typed(nat, __sw_t666, v2);
            let __sw_t667 = mk_nat_mod(tp.arena_mut(), v0, v1);
            let c2 = tp.arena_mut().mk_eq_typed(nat, __sw_t667, v3);
            let __sw_t668 = mk_c_and(tp.arena_mut(), c1, c2);
            let __sw_t669 = mk_c_imp(tp.arena_mut(), h3, __sw_t668);
            let __sw_t670 = mk_c_imp(tp.arena_mut(), h2, __sw_t669);
            let schema = mk_c_imp(tp.arena_mut(), h1, __sw_t670);
            let __sw_t671 = tp.ref_thm_concl(h.nat_div_mod_unique, schema);
            let i = tp.inst_term(__sw_t671, vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, q_tm), (3, nat, r_tm)],);
            tp.mp_many(&l, i, &[th_pos, th_rlt, th_eq])
        };

    h.nat_mod_lt = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let hp = mk_nat_lt(tp.arena_mut(), nz, vb);
        let a_p = tp.assume(hp);
        let sp = ref_dm_spec(tp, va, vb, a_p);
        let __sw_t672 = tp.conj_l(&l, sp);
        tp.disch(&l, hp, __sw_t672)
    })?;

    h.nat_div_mul_le = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let hp = mk_nat_lt(tp.arena_mut(), nz, vb);
        let a_p = tp.assume(hp);
        let sp = ref_dm_spec(tp, va, vb, a_p);
        let __sw_t673 = tp.conj_r(&l, sp);
        let eq = tp.sym(__sw_t673);
        let d = mk_nat_div(tp.arena_mut(), va, vb);
        let m = mk_nat_mod(tp.arena_mut(), va, vb);
        let db = mk_nat_mul(tp.arena_mut(), d, vb);
        let __sw_t674 = ref_le_from_add(tp, db, va, m, eq);
        tp.disch(&l, hp, __sw_t674)
    })?;

    h.nat_lt_succ_div_mul = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let hp = mk_nat_lt(tp.arena_mut(), nz, vb);
        let a_p = tp.assume(hp);
        let sp = ref_dm_spec(tp, va, vb, a_p);
        let m_lt_b = tp.conj_l(&l, sp);
        let a_eq = tp.conj_r(&l, sp);
        let d = mk_nat_div(tp.arena_mut(), va, vb);
        let m = mk_nat_mod(tp.arena_mut(), va, vb);
        let db = mk_nat_mul(tp.arena_mut(), d, vb);
        let sm = mk_nat_suc(tp.arena_mut(), m);
        let __sw_t675 = ref_lt_unf(tp, m, vb);
        let le_sm_b = tp.eq_mp(__sw_t675, m_lt_b);
        let ala_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t676 = mk_nat_add(tp.arena_mut(), v0, v2);
            let __sw_t677 = mk_nat_add(tp.arena_mut(), v1, v2);
            let __sw_t678 = mk_nat_le(tp.arena_mut(), v0, v1);
            let __sw_t679 = mk_nat_le(tp.arena_mut(), __sw_t676, __sw_t677);
            mk_c_imp(tp.arena_mut(), __sw_t678, __sw_t679)
        };
        let __sw_t680 = tp.ref_thm_concl(h.nat_add_le_add_r, ala_s);
        let __sw_t681 = tp.inst_term(__sw_t680, vec![(0, nat, sm), (1, nat, vb), (2, nat, db)]);
        let le_sm_db = tp.mp(&l, __sw_t681, le_sm_b);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t682 = ref_add_sl(tp, m, db);
        let __sw_t683 = ref_add_comm(tp, m, db);
        let __sw_t684 = tp.app_eq(suc_c, __sw_t683);
        let __sw_t685 = tp.sym(a_eq);
        let __sw_t686 = tp.app_eq(suc_c, __sw_t685);
        let lhs_eq = tp.trans_chain(&[__sw_t682, __sw_t684, __sw_t686]);
        let __sw_t687 = ref_mul_sl(tp, d, vb);
        let rhs_eq = tp.sym(__sw_t687);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let __sw_t688 = tp.app2_eq(le_c, lhs_eq, rhs_eq);
        let le_sa = tp.eq_mp(__sw_t688, le_sm_db);
        let sd = mk_nat_suc(tp.arena_mut(), d);
        let sdb = mk_nat_mul(tp.arena_mut(), sd, vb);
        let __sw_t689 = ref_lt_unf(tp, va, sdb);
        let __sw_t690 = tp.eq_mp_rev(__sw_t689, le_sa);
        tp.disch(&l, hp, __sw_t690)
    })?;

    h.nat_mod_of_lt = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_lt = mk_nat_lt(tp.arena_mut(), va, vb);
        let a_lt = tp.assume(h_lt);
        // 0 <= a < b => 0 < b
        let __sw_t691 = ref_add_zl(tp, va);
        let z_le_a = ref_le_from_add(tp, nz, va, va, __sw_t691);
        let le_lt_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t692 = mk_nat_lt(tp.arena_mut(), v1, v2);
            let __sw_t693 = mk_nat_lt(tp.arena_mut(), v0, v2);
            let __sw_t694 = mk_nat_le(tp.arena_mut(), v0, v1);
            let __sw_t695 = mk_c_imp(tp.arena_mut(), __sw_t692, __sw_t693);
            mk_c_imp(tp.arena_mut(), __sw_t694, __sw_t695)
        };
        let __sw_t696 = tp.ref_thm_concl(h.nat_le_lt_trans, le_lt_s);
        let __sw_t697 = tp.inst_term(__sw_t696, vec![(0, nat, nz), (1, nat, va), (2, nat, vb)]);
        let z_lt_b = tp.mp_many(&l, __sw_t697, &[z_le_a, a_lt]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_va = tp.refl(va);
        let __sw_t698 = ref_mul_zl(tp, vb);
        let __sw_t699 = tp.app2_eq(add_c, __sw_t698, r_va);
        let __sw_t700 = ref_add_zl(tp, va);
        let __sw_t701 = tp.trans(__sw_t699, __sw_t700);
        let eq = tp.sym(__sw_t701);
        let u = ref_dm_uniq(tp, va, vb, nz, va, z_lt_b, a_lt, eq);
        let __sw_t702 = tp.conj_r(&l, u);
        tp.disch(&l, h_lt, __sw_t702)
    })?;

    // nat_mod_add_cancel: (0 < m) -> (MOD (x + c) m = MOD (y + c) m) -> (MOD x m = MOD y m)
    h.nat_mod_add_cancel = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vx = tp.arena_mut().mk_fvar(1, nat);
        let vy = tp.arena_mut().mk_fvar(2, nat);
        let vc = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_pos = mk_nat_lt(tp.arena_mut(), nz, vm);
        let xc = mk_nat_add(tp.arena_mut(), vx, vc);
        let yc = mk_nat_add(tp.arena_mut(), vy, vc);
        let __sw_t703 = mk_nat_mod(tp.arena_mut(), xc, vm);
        let __sw_t704 = mk_nat_mod(tp.arena_mut(), yc, vm);
        let h_eq = tp.arena_mut().mk_eq_typed(nat, __sw_t703, __sw_t704);
        let a_pos = tp.assume(h_pos);
        let a_eq = tp.assume(h_eq);
        // Helper: MOD (z + c) m = MOD (MOD z m + c) m
        let prove_mod_add_l = |tp: &mut TheoryProof<'_>, z: TermId| -> Step {
            let sp_z = ref_dm_spec(tp, z, vm, a_pos);
            let z_eq = tp.conj_r(&l, sp_z);
            let dz = mk_nat_div(tp.arena_mut(), z, vm);
            let mz = mk_nat_mod(tp.arena_mut(), z, vm);
            let mzc = mk_nat_add(tp.arena_mut(), mz, vc);
            let sp_mzc = ref_dm_spec(tp, mzc, vm, a_pos);
            let r_lt = tp.conj_l(&l, sp_mzc);
            let mzc_eq = tp.conj_r(&l, sp_mzc);
            let q2 = mk_nat_div(tp.arena_mut(), mzc, vm);
            let r2 = mk_nat_mod(tp.arena_mut(), mzc, vm);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_vc = tp.refl(vc);
            let dzm = mk_nat_mul(tp.arena_mut(), dz, vm);
            let q2m = mk_nat_mul(tp.arena_mut(), q2, vm);
            let r_dzm = tp.refl(dzm);
            let dist_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let __sw_t705 = mk_nat_add(tp.arena_mut(), v0, v1);
                let __sw_t706 = mk_nat_mul(tp.arena_mut(), v0, v2);
                let __sw_t707 = mk_nat_mul(tp.arena_mut(), v1, v2);
                let __sw_t708 = mk_nat_mul(tp.arena_mut(), __sw_t705, v2);
                let __sw_t709 = mk_nat_add(tp.arena_mut(), __sw_t706, __sw_t707);
                tp.arena_mut().mk_eq_typed(nat, __sw_t708, __sw_t709)
            };
            let __sw_t710 = tp.ref_thm_concl(h.nat_mul_distrib_l, dist_s);
            let dist = tp.inst_term(__sw_t710, vec![(0, nat, dz), (1, nat, q2), (2, nat, vm)]);
            let r_r2 = tp.refl(r2);
            let zc = mk_nat_add(tp.arena_mut(), z, vc);
            let __sw_t711 = tp.app2_eq(add_c, z_eq, r_vc);
            let __sw_t712 = ref_add_assoc(tp, dzm, mz, vc);
            let __sw_t713 = tp.app2_eq(add_c, r_dzm, mzc_eq);
            let __sw_t714 = ref_add_assoc(tp, dzm, q2m, r2);
            let __sw_t715 = tp.sym(__sw_t714);
            let __sw_t716 = tp.sym(dist);
            let __sw_t717 = tp.app2_eq(add_c, __sw_t716, r_r2);
            let zc_eq = tp.trans_chain(&[__sw_t711, __sw_t712, __sw_t713, __sw_t715, __sw_t717]);
            let dz_q2 = mk_nat_add(tp.arena_mut(), dz, q2);
            let u = ref_dm_uniq(tp, zc, vm, dz_q2, r2, a_pos, r_lt, zc_eq);
            tp.conj_r(&l, u)
        };
        let mx = mk_nat_mod(tp.arena_mut(), vx, vm);
        let my = mk_nat_mod(tp.arena_mut(), vy, vm);
        let __sw_t718 = ref_dm_spec(tp, vx, vm, a_pos);
        let mx_lt = tp.conj_l(&l, __sw_t718);
        let __sw_t719 = ref_dm_spec(tp, vy, vm, a_pos);
        let my_lt = tp.conj_l(&l, __sw_t719);
        let __sw_t720 = prove_mod_add_l(tp, vx);
        let __sw_t721 = tp.sym(__sw_t720);
        let __sw_t722 = prove_mod_add_l(tp, vy);
        let mxc_eq_myc = tp.trans_chain(&[__sw_t721, a_eq, __sw_t722]);
        // Now let c_mod = MOD c m < m; reduce both sides to MOD (mx + c_mod) m = MOD (my + c_mod) m:
        // Actually even simpler: mx + c = q1*m + r, my + c = q2*m + r, and both mx, my < m!
        // Look! If mx < my (or my < mx), then:
        // Case mx <= my: write my = mx + d with d < m (since my < m and mx + d = my -> d <= my < m).
        // Then (mx + c) + d = my + c, and q1*m + r + d = q2*m + r => q1*m + d = q2*m!
        // Since d < m, by div_mod_unique on q2*m = q1*m + d (and q2*m = q2*m + 0), d = 0!! So my = mx!!
        let prove_le_imp_eq = |tp: &mut TheoryProof<'_>, a_m: TermId, b_m: TermId, b_lt: Step, eq_ac_bc: Step| -> Step {
            let h_le = mk_nat_le(tp.arena_mut(), a_m, b_m);
            let a_le = tp.assume(h_le);
            let __sw_t723 = ref_le_unf(tp, a_m, b_m);
            let ex = tp.eq_mp(__sw_t723, a_le);
            let vd = tp.arena_mut().mk_fvar(10, nat);
            let __sw_t724 = mk_nat_add(tp.arena_mut(), a_m, vd);
            let eq_d = tp.arena_mut().mk_eq_typed(nat, __sw_t724, b_m);
            let a_eqd = tp.assume(eq_d);
            // d <= b_m < m => d < m
            let __sw_t725 = ref_add_comm(tp, vd, a_m);
            let __sw_t726 = tp.trans(__sw_t725, a_eqd);
            let d_le_b = ref_le_from_add(tp, vd, b_m, a_m, __sw_t726);
            let le_lt_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let __sw_t727 = mk_nat_lt(tp.arena_mut(), v1, v2);
                let __sw_t728 = mk_nat_lt(tp.arena_mut(), v0, v2);
                let __sw_t729 = mk_nat_le(tp.arena_mut(), v0, v1);
                let __sw_t730 = mk_c_imp(tp.arena_mut(), __sw_t727, __sw_t728);
                mk_c_imp(tp.arena_mut(), __sw_t729, __sw_t730)
            };
            let __sw_t731 = tp.ref_thm_concl(h.nat_le_lt_trans, le_lt_s);
            let __sw_t732 = tp.inst_term(__sw_t731, vec![(0, nat, vd), (1, nat, b_m), (2, nat, vm)]);
            let d_lt_m = tp.mp_many(&l, __sw_t732, &[d_le_b, b_lt]);
            let ac = mk_nat_add(tp.arena_mut(), a_m, vc);
            let bc = mk_nat_add(tp.arena_mut(), b_m, vc);
            let sp_a = ref_dm_spec(tp, ac, vm, a_pos);
            let sp_b = ref_dm_spec(tp, bc, vm, a_pos);
            let q1 = mk_nat_div(tp.arena_mut(), ac, vm);
            let r1 = mk_nat_mod(tp.arena_mut(), ac, vm);
            let q2 = mk_nat_div(tp.arena_mut(), bc, vm);
            let r2 = mk_nat_mod(tp.arena_mut(), bc, vm);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let q1m = mk_nat_mul(tp.arena_mut(), q1, vm);
            let q2m = mk_nat_mul(tp.arena_mut(), q2, vm);
            let r_q1m = tp.refl(q1m);
            let r_q2m = tp.refl(q2m);
            let r_vc = tp.refl(vc);
            let r_vd = tp.refl(vd);
            // r2 + q2*m = q2*m + r2 = bc = (a_m + d) + c = (a_m + c) + d = (q1*m + r1) + d = r1 + (q1*m + d) = r2 + (q1*m + d)
            let __sw_t733 = ref_add_comm(tp, r2, q2m);
            let __sw_t734 = tp.conj_r(&l, sp_b);
            let __sw_t735 = tp.sym(__sw_t734);
            let __sw_t736 = tp.sym(a_eqd);
            let __sw_t737 = tp.app2_eq(add_c, __sw_t736, r_vc);
            let __sw_t738 = ref_add_assoc(tp, a_m, vd, vc);
            let __sw_t739 = tp.refl(a_m);
            let __sw_t740 = ref_add_comm(tp, vd, vc);
            let __sw_t741 = tp.app2_eq(add_c, __sw_t739, __sw_t740);
            let __sw_t742 = ref_add_assoc(tp, a_m, vc, vd);
            let __sw_t743 = tp.sym(__sw_t742);
            let __sw_t744 = tp.conj_r(&l, sp_a);
            let __sw_t745 = tp.app2_eq(add_c, __sw_t744, r_vd);
            let __sw_t746 = ref_add_assoc(tp, q1m, r1, vd);
            let __sw_t747 = ref_add_comm(tp, r1, vd);
            let __sw_t748 = tp.app2_eq(add_c, r_q1m, __sw_t747);
            let __sw_t749 = ref_add_assoc(tp, q1m, vd, r1);
            let __sw_t750 = tp.sym(__sw_t749);
            let __sw_t751 = mk_nat_add(tp.arena_mut(), q1m, vd);
            let __sw_t752 = ref_add_comm(tp, __sw_t751, r1);
            let __sw_t753 = mk_nat_add(tp.arena_mut(), q1m, vd);
            let __sw_t754 = tp.refl(__sw_t753);
            let __sw_t755 = tp.app2_eq(add_c, eq_ac_bc, __sw_t754);
            let eq_r2 = tp.trans_chain(&[__sw_t733, __sw_t735, __sw_t737, __sw_t738, __sw_t741, __sw_t743, __sw_t745, __sw_t746, __sw_t748, __sw_t750, __sw_t752, __sw_t755]);
            let cancel_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let __sw_t756 = mk_nat_add(tp.arena_mut(), v0, v1);
                let __sw_t757 = mk_nat_add(tp.arena_mut(), v0, v2);
                let __sw_t758 = tp.arena_mut().mk_eq_typed(nat, __sw_t756, __sw_t757);
                let __sw_t759 = tp.arena_mut().mk_eq_typed(nat, v1, v2);
                mk_c_imp(tp.arena_mut(), __sw_t758, __sw_t759)
            };
            let __sw_t760 = mk_nat_add(tp.arena_mut(), q1m, vd);
            let __sw_t761 = tp.ref_thm_concl(h.nat_add_cancel_l, cancel_s);
            let __sw_t762 = tp.inst_term(__sw_t761, vec![(0, nat, r2), (1, nat, q2m), (2, nat, __sw_t760)]);
            let q2m_eq = tp.mp(&l, __sw_t762, eq_r2,);
            // MOD (q2*m) m = 0 (since q2*m = q2*m + 0) AND MOD (q2*m) m = d (since q2*m = q1*m + d, d < m)
            let __sw_t763 = ref_add_zr(tp, q2m);
            let __sw_t764 = tp.sym(__sw_t763);
            let u0 = ref_dm_uniq(tp, q2m, vm, q2, nz, a_pos, a_pos, __sw_t764);
            let ud = ref_dm_uniq(tp, q2m, vm, q1, vd, a_pos, d_lt_m, q2m_eq);
            let __sw_t765 = tp.conj_r(&l, ud);
            let __sw_t766 = tp.sym(__sw_t765);
            let __sw_t767 = tp.conj_r(&l, u0);
            let d_eq_z = tp.trans(__sw_t766, __sw_t767);
            let r_am = tp.refl(a_m);
            let __sw_t768 = ref_add_zr(tp, a_m);
            let __sw_t769 = tp.sym(__sw_t768);
            let __sw_t770 = tp.sym(d_eq_z);
            let __sw_t771 = tp.app2_eq(add_c, r_am, __sw_t770);
            let ab_eq = tp.trans_chain(&[__sw_t769, __sw_t771, a_eqd]);
            let _ = r_q2m;
            let __sw_t772 = tp.exists_elim(&l, ex, 10, nat, ab_eq);
            tp.disch(&l, h_le, __sw_t772)
        };
        let tot_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let __sw_t773 = mk_nat_le(tp.arena_mut(), v0, v1);
            let __sw_t774 = mk_nat_le(tp.arena_mut(), v1, v0);
            mk_c_or(tp.arena_mut(), __sw_t773, __sw_t774)
        };
        let __sw_t775 = tp.ref_thm_concl(h.nat_le_total, tot_s);
        let tot = tp.inst_term(__sw_t775, vec![(0, nat, mx), (1, nat, my)]);
        let c1 = prove_le_imp_eq(tp, mx, my, my_lt, mxc_eq_myc);
        let __sw_t776 = tp.sym(mxc_eq_myc);
        let c2_raw = prove_le_imp_eq(tp, my, mx, mx_lt, __sw_t776);
        let le_yx = mk_nat_le(tp.arena_mut(), my, mx);
        let __sw_t777 = tp.assume(le_yx);
        let __sw_t778 = tp.mp(&l, c2_raw, __sw_t777);
        let __sw_t779 = tp.sym(__sw_t778);
        let c2 = tp.disch(&l, le_yx, __sw_t779);
        let __sw_t780 = tp.or_elim(&l, tot, c1, c2);
        tp.disch_many(&l, &[h_pos, h_eq], __sw_t780)
    })?;

    // nat_mod_mul_compat: (0 < m) -> (MOD x m = MOD y m) -> (MOD (x * k) m = MOD (y * k) m)
    h.nat_mod_mul_compat = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vx = tp.arena_mut().mk_fvar(1, nat);
        let vy = tp.arena_mut().mk_fvar(2, nat);
        let vk = tp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_pos = mk_nat_lt(tp.arena_mut(), nz, vm);
        let mx = mk_nat_mod(tp.arena_mut(), vx, vm);
        let my = mk_nat_mod(tp.arena_mut(), vy, vm);
        let h_eq = tp.arena_mut().mk_eq_typed(nat, mx, my);
        let a_pos = tp.assume(h_pos);
        let a_eq = tp.assume(h_eq);
        // Prove MOD (z * k) m = MOD ((MOD z m) * k) m for any z:
        let prove_mod_mul = |tp: &mut TheoryProof<'_>, z: TermId| -> Step {
            let sp_z = ref_dm_spec(tp, z, vm, a_pos);
            let z_eq = tp.conj_r(&l, sp_z);
            let dz = mk_nat_div(tp.arena_mut(), z, vm);
            let mz = mk_nat_mod(tp.arena_mut(), z, vm);
            let mzk = mk_nat_mul(tp.arena_mut(), mz, vk);
            let sp_mzk = ref_dm_spec(tp, mzk, vm, a_pos);
            let r_lt = tp.conj_l(&l, sp_mzk);
            let mzk_eq = tp.conj_r(&l, sp_mzk);
            let q2 = mk_nat_div(tp.arena_mut(), mzk, vm);
            let r2 = mk_nat_mod(tp.arena_mut(), mzk, vm);
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let dist_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let __sw_t781 = mk_nat_add(tp.arena_mut(), v0, v1);
                let __sw_t782 = mk_nat_mul(tp.arena_mut(), v0, v2);
                let __sw_t783 = mk_nat_mul(tp.arena_mut(), v1, v2);
                let __sw_t784 = mk_nat_mul(tp.arena_mut(), __sw_t781, v2);
                let __sw_t785 = mk_nat_add(tp.arena_mut(), __sw_t782, __sw_t783);
                tp.arena_mut().mk_eq_typed(nat, __sw_t784, __sw_t785)
            };
            let dist_r = tp.ref_thm_concl(h.nat_mul_distrib_l, dist_s);
            let assoc_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let __sw_t786 = mk_nat_mul(tp.arena_mut(), v0, v1);
                let __sw_t787 = mk_nat_mul(tp.arena_mut(), v1, v2);
                let __sw_t788 = mk_nat_mul(tp.arena_mut(), __sw_t786, v2);
                let __sw_t789 = mk_nat_mul(tp.arena_mut(), v0, __sw_t787);
                tp.arena_mut().mk_eq_typed(nat, __sw_t788, __sw_t789)
            };
            let assoc_r = tp.ref_thm_concl(h.nat_mul_assoc, assoc_s);
            let comm_s = {
                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let __sw_t790 = mk_nat_mul(tp.arena_mut(), v0, v1);
                let __sw_t791 = mk_nat_mul(tp.arena_mut(), v1, v0);
                tp.arena_mut().mk_eq_typed(nat, __sw_t790, __sw_t791)
            };
            let comm_r = tp.ref_thm_concl(h.nat_mul_comm, comm_s);
            let dzm = mk_nat_mul(tp.arena_mut(), dz, vm);
            let dzk = mk_nat_mul(tp.arena_mut(), dz, vk);
            let dzkm = mk_nat_mul(tp.arena_mut(), dzk, vm);
            let q2m = mk_nat_mul(tp.arena_mut(), q2, vm);
            // (dz * m) * k = dz * (m * k) = dz * (k * m) = (dz * k) * m
            let __sw_t792 = tp.inst_term(assoc_r, vec![(0, nat, dz), (1, nat, vm), (2, nat, vk)]);
            let __sw_t793 = tp.refl(dz);
            let __sw_t794 = tp.inst_term(comm_r, vec![(0, nat, vm), (1, nat, vk)]);
            let __sw_t795 = tp.app2_eq(mul_c, __sw_t793, __sw_t794);
            let __sw_t796 = tp.inst_term(assoc_r, vec![(0, nat, dz), (1, nat, vk), (2, nat, vm)]);
            let __sw_t797 = tp.sym(__sw_t796);
            let reorder = tp.trans_chain(&[__sw_t792, __sw_t795, __sw_t797]);
            let r_vk = tp.refl(vk);
            let zk = mk_nat_mul(tp.arena_mut(), z, vk);
            let __sw_t798 = tp.app2_eq(mul_c, z_eq, r_vk);
            let __sw_t799 = tp.inst_term(dist_r, vec![(0, nat, dzm), (1, nat, mz), (2, nat, vk)]);
            let __sw_t800 = tp.app2_eq(add_c, reorder, mzk_eq);
            let __sw_t801 = ref_add_assoc(tp, dzkm, q2m, r2);
            let __sw_t802 = tp.sym(__sw_t801);
            let __sw_t803 = tp.inst_term(dist_r, vec![(0, nat, dzk), (1, nat, q2), (2, nat, vm)]);
            let __sw_t804 = tp.sym(__sw_t803);
            let __sw_t805 = tp.refl(r2);
            let __sw_t806 = tp.app2_eq(add_c, __sw_t804, __sw_t805,);
            let zk_eq = tp.trans_chain(&[__sw_t798, __sw_t799, __sw_t800, __sw_t802, __sw_t806]);
            let q_tot = mk_nat_add(tp.arena_mut(), dzk, q2);
            let __sw_t807 = ref_dm_uniq(tp, zk, vm, q_tot, r2, a_pos, r_lt, zk_eq);
            tp.conj_r(&l, __sw_t807)
        };
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let __sw_t808 = tp.refl(vk);
        let __sw_t809 = tp.app2_eq(mul_c, a_eq, __sw_t808);
        let __sw_t810 = tp.refl(vm);
        let mid = tp.app2_eq(mod_c, __sw_t809, __sw_t810);
        let __sw_t811 = prove_mod_mul(tp, vx);
        let __sw_t812 = prove_mod_mul(tp, vy);
        let __sw_t813 = tp.sym(__sw_t812);
        let full = tp.trans_chain(&[__sw_t811, mid, __sw_t813]);
        tp.disch_many(&l, &[h_pos, h_eq], full)
    })?;

    // ---- 10. Binary Numerals on TY_NAT (`C_NAT_BIT0`, `C_NAT_BIT1`) ----
    let mk_b0_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let v0 = a.mk_fvar(0, nat);
        let __sw_a47 = mk_nat_add(a, v0, v0);
        mk_lam(a, 0, nat, __sw_a47)
    };
    let mk_b1_rhs = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let v0 = a.mk_fvar(0, nat);
        let a00 = mk_nat_add(a, v0, v0);
        let __sw_a48 = mk_nat_suc(a, a00);
        mk_lam(a, 0, nat, __sw_a48)
    };
    h.nat_bit0_def =
        admit_or_reuse_def_const(core, C_NAT_BIT0, 0, register_nat_arith_sigs, mk_b0_rhs)?;
    h.nat_bit0_unfold = admit_unfold_eq(
        core,
        C_NAT_BIT0,
        0,
        h.nat_bit0_def,
        |a| vec![ty_nat(a)],
        register_nat_arith_sigs,
        mk_b0_rhs,
    )?;
    h.nat_bit1_def =
        admit_or_reuse_def_const(core, C_NAT_BIT1, 0, register_nat_arith_sigs, mk_b1_rhs)?;
    h.nat_bit1_unfold = admit_unfold_eq(
        core,
        C_NAT_BIT1,
        0,
        h.nat_bit1_def,
        |a| vec![ty_nat(a)],
        register_nat_arith_sigs,
        mk_b1_rhs,
    )?;

    let ref_b0_u = |tp: &mut TheoryProof<'_>, x: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let __sw_t814 = mk_nat_bit0(tp.arena_mut(), v0);
        let __sw_t815 = mk_nat_add(tp.arena_mut(), v0, v0);
        let s = tp.arena_mut().mk_eq_typed(nat, __sw_t814, __sw_t815);
        let __sw_t816 = tp.ref_thm_concl(h.nat_bit0_unfold, s);
        tp.inst_term(__sw_t816, vec![(0, nat, x)])
    };
    let ref_b1_u = |tp: &mut TheoryProof<'_>, x: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let a00 = mk_nat_add(tp.arena_mut(), v0, v0);
        let __sw_t817 = mk_nat_bit1(tp.arena_mut(), v0);
        let __sw_t818 = mk_nat_suc(tp.arena_mut(), a00);
        let s = tp.arena_mut().mk_eq_typed(nat, __sw_t817, __sw_t818);
        let __sw_t819 = tp.ref_thm_concl(h.nat_bit1_unfold, s);
        tp.inst_term(__sw_t819, vec![(0, nat, x)])
    };

    h.nat_suc_zero = admit_thm_nat_arith(core, |tp| {
        let nz = mk_nat_zero(tp.arena_mut());
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t820 = ref_add_zl(tp, nz);
        let __sw_t821 = ref_b1_u(tp, nz);
        let __sw_t822 = tp.app_eq(suc_c, __sw_t820);
        let t = tp.trans(__sw_t821, __sw_t822);
        tp.sym(t)
    })?;
    h.nat_suc_b0 = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t823 = ref_b0_u(tp, vm);
        let __sw_t824 = ref_b1_u(tp, vm);
        let __sw_t825 = tp.app_eq(suc_c, __sw_t823);
        let __sw_t826 = tp.sym(__sw_t824);
        tp.trans(__sw_t825, __sw_t826)
    })?;
    h.nat_suc_b1 = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t827 = ref_b1_u(tp, vm);
        let __sw_t828 = tp.app_eq(suc_c, __sw_t827);
        let __sw_t829 = ref_add_sr(tp, vm, vm);
        let __sw_t830 = tp.app_eq(suc_c, __sw_t829);
        let __sw_t831 = tp.sym(__sw_t830);
        let __sw_t832 = ref_add_sl(tp, vm, sm);
        let __sw_t833 = tp.sym(__sw_t832);
        let __sw_t834 = ref_b0_u(tp, sm);
        let __sw_t835 = tp.sym(__sw_t834);
        tp.trans_chain(&[__sw_t828, __sw_t831, __sw_t833, __sw_t835])
    })?;
    h.nat_add_b0_b0 = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let nn = mk_nat_add(tp.arena_mut(), vn, vn);
        let mn = mk_nat_add(tp.arena_mut(), vm, vn);
        let __sw_t836 = ref_add_assoc(tp, vm, vn, vn);
        let i1 = tp.sym(__sw_t836);
        let i2 = ref_add_comm(tp, mn, vn);
        let r_vm = tp.refl(vm);
        let __sw_t837 = ref_b0_u(tp, vm);
        let __sw_t838 = ref_b0_u(tp, vn);
        let __sw_t839 = tp.app2_eq(add_c, __sw_t837, __sw_t838);
        let __sw_t840 = ref_add_assoc(tp, vm, vm, nn);
        let __sw_t841 = tp.trans(i1, i2);
        let __sw_t842 = tp.app2_eq(add_c, r_vm, __sw_t841);
        let __sw_t843 = ref_add_assoc(tp, vm, vn, mn);
        let __sw_t844 = tp.sym(__sw_t843);
        let __sw_t845 = ref_b0_u(tp, mn);
        let __sw_t846 = tp.sym(__sw_t845);
        tp.trans_chain(&[__sw_t839, __sw_t840, __sw_t842, __sw_t844, __sw_t846])
    })?;

    let ref_sb0 = |tp: &mut TheoryProof<'_>, x: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let __sw_t847 = mk_nat_bit0(tp.arena_mut(), v0);
        let __sw_t848 = mk_nat_suc(tp.arena_mut(), __sw_t847);
        let __sw_t849 = mk_nat_bit1(tp.arena_mut(), v0);
        let s = tp.arena_mut().mk_eq_typed(nat, __sw_t848, __sw_t849);
        let __sw_t850 = tp.ref_thm_concl(h.nat_suc_b0, s);
        tp.inst_term(__sw_t850, vec![(0, nat, x)])
    };
    let ref_sb1 = |tp: &mut TheoryProof<'_>, x: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let __sw_t851 = mk_nat_bit1(tp.arena_mut(), v0);
        let __sw_t852 = mk_nat_suc(tp.arena_mut(), v0);
        let __sw_t853 = mk_nat_suc(tp.arena_mut(), __sw_t851);
        let __sw_t854 = mk_nat_bit0(tp.arena_mut(), __sw_t852);
        let s = tp.arena_mut().mk_eq_typed(nat, __sw_t853, __sw_t854);
        let __sw_t855 = tp.ref_thm_concl(h.nat_suc_b1, s);
        tp.inst_term(__sw_t855, vec![(0, nat, x)])
    };
    let ref_add_00 = |tp: &mut TheoryProof<'_>, m: TermId, n: TermId| -> Step {
        let nat = ty_nat(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let __sw_t856 = mk_nat_bit0(tp.arena_mut(), v0);
        let __sw_t857 = mk_nat_bit0(tp.arena_mut(), v1);
        let __sw_t858 = mk_nat_add(tp.arena_mut(), v0, v1);
        let __sw_t859 = mk_nat_add(tp.arena_mut(), __sw_t856, __sw_t857);
        let __sw_t860 = mk_nat_bit0(tp.arena_mut(), __sw_t858);
        let s = tp.arena_mut().mk_eq_typed(nat, __sw_t859, __sw_t860,);
        let __sw_t861 = tp.ref_thm_concl(h.nat_add_b0_b0, s);
        tp.inst_term(__sw_t861, vec![(0, nat, m), (1, nat, n)])
    };

    h.nat_add_b0_b1 = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let b0m = mk_nat_bit0(tp.arena_mut(), vm);
        let b0n = mk_nat_bit0(tp.arena_mut(), vn);
        let mn = mk_nat_add(tp.arena_mut(), vm, vn);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let r_b0m = tp.refl(b0m);
        let __sw_t862 = ref_sb0(tp, vn);
        let __sw_t863 = tp.sym(__sw_t862);
        let __sw_t864 = tp.app2_eq(add_c, r_b0m, __sw_t863);
        let __sw_t865 = ref_add_sr(tp, b0m, b0n);
        let __sw_t866 = ref_add_00(tp, vm, vn);
        let __sw_t867 = tp.app_eq(suc_c, __sw_t866);
        let __sw_t868 = ref_sb0(tp, mn);
        tp.trans_chain(&[__sw_t864, __sw_t865, __sw_t867, __sw_t868])
    })?;
    h.nat_add_b1_b0 = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let b0m = mk_nat_bit0(tp.arena_mut(), vm);
        let b0n = mk_nat_bit0(tp.arena_mut(), vn);
        let mn = mk_nat_add(tp.arena_mut(), vm, vn);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let r_b0n = tp.refl(b0n);
        let __sw_t869 = ref_sb0(tp, vm);
        let __sw_t870 = tp.sym(__sw_t869);
        let __sw_t871 = tp.app2_eq(add_c, __sw_t870, r_b0n);
        let __sw_t872 = ref_add_sl(tp, b0m, b0n);
        let __sw_t873 = ref_add_00(tp, vm, vn);
        let __sw_t874 = tp.app_eq(suc_c, __sw_t873);
        let __sw_t875 = ref_sb0(tp, mn);
        tp.trans_chain(&[__sw_t871, __sw_t872, __sw_t874, __sw_t875])
    })?;
    h.nat_add_b1_b1 = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let b0m = mk_nat_bit0(tp.arena_mut(), vm);
        let b1n = mk_nat_bit1(tp.arena_mut(), vn);
        let mn = mk_nat_add(tp.arena_mut(), vm, vn);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t876 = mk_nat_add(tp.arena_mut(), b0m, b1n);
        let __sw_t877 = mk_nat_bit1(tp.arena_mut(), mn);
        let add_01_s = tp.arena_mut().mk_eq_typed(nat, __sw_t876, __sw_t877,);
        let add_01 = tp.ref_thm_concl(h.nat_add_b0_b1, add_01_s);
        let r_b1n = tp.refl(b1n);
        let __sw_t878 = ref_sb0(tp, vm);
        let __sw_t879 = tp.sym(__sw_t878);
        let __sw_t880 = tp.app2_eq(add_c, __sw_t879, r_b1n);
        let __sw_t881 = ref_add_sl(tp, b0m, b1n);
        let __sw_t882 = tp.app_eq(suc_c, add_01);
        let __sw_t883 = ref_sb1(tp, mn);
        tp.trans_chain(&[__sw_t880, __sw_t881, __sw_t882, __sw_t883])
    })?;

    // mul_b0_l: (BIT0 m) * n = BIT0 (m * n)
    h.nat_mul_b0_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let dist_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let __sw_t884 = mk_nat_add(tp.arena_mut(), v0, v1);
            let __sw_t885 = mk_nat_mul(tp.arena_mut(), v0, v2);
            let __sw_t886 = mk_nat_mul(tp.arena_mut(), v1, v2);
            let __sw_t887 = mk_nat_mul(tp.arena_mut(), __sw_t884, v2);
            let __sw_t888 = mk_nat_add(tp.arena_mut(), __sw_t885, __sw_t886);
            tp.arena_mut().mk_eq_typed(nat, __sw_t887, __sw_t888)
        };
        let __sw_t889 = tp.ref_thm_concl(h.nat_mul_distrib_l, dist_s);
        let dist = tp.inst_term(__sw_t889, vec![(0, nat, vm), (1, nat, vm), (2, nat, vn)]);
        let mn = mk_nat_mul(tp.arena_mut(), vm, vn);
        let r_vn = tp.refl(vn);
        let __sw_t890 = ref_b0_u(tp, vm);
        let __sw_t891 = tp.app2_eq(mul_c, __sw_t890, r_vn);
        let __sw_t892 = ref_b0_u(tp, mn);
        let __sw_t893 = tp.sym(__sw_t892);
        tp.trans_chain(&[__sw_t891, dist, __sw_t893])
    })?;

    // mul_b1_l: (BIT1 m) * n = n + BIT0 (m * n)
    h.nat_mul_b1_l = admit_thm_nat_arith(core, |tp| {
        let nat = ty_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, nat);
        let vn = tp.arena_mut().mk_fvar(1, nat);
        let b0m = mk_nat_bit0(tp.arena_mut(), vm);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let __sw_t894 = mk_nat_mul(tp.arena_mut(), vm, vn);
        let __sw_t895 = mk_nat_mul(tp.arena_mut(), b0m, vn);
        let __sw_t896 = mk_nat_bit0(tp.arena_mut(), __sw_t894);
        let mb0_s = tp.arena_mut().mk_eq_typed(nat, __sw_t895, __sw_t896,);
        let mb0 = tp.ref_thm_concl(h.nat_mul_b0_l, mb0_s);
        let r_vn = tp.refl(vn);
        let __sw_t897 = ref_sb0(tp, vm);
        let __sw_t898 = tp.sym(__sw_t897);
        let __sw_t899 = tp.app2_eq(mul_c, __sw_t898, r_vn);
        let __sw_t900 = ref_mul_sl(tp, b0m, vn);
        let __sw_t901 = tp.app2_eq(add_c, r_vn, mb0);
        tp.trans_chain(&[__sw_t899, __sw_t900, __sw_t901])
    })?;

    // ---- 11. List length & nth ----
    let mk_list_len_rhs = |a: &mut HolArena| -> TermId {
        let tv0 = a.ty_var(0);
        let nat = ty_nat(a);
        let l0 = ty_list(a, tv0);
        let vxs = a.mk_fvar(0, l0);
        let _ve = a.mk_fvar(1, tv0);
        let vacc = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(a);
        let sacc = mk_nat_suc(a, vacc);
        let step = mk_lam_many(a, &[(1, tv0), (2, nat)], sacc);
        let body = mk_list_fold(a, tv0, nat, nz, step, vxs);
        mk_lam(a, 0, l0, body)
    };
    let mk_list_nth_rhs = |a: &mut HolArena| -> TermId {
        let tv0 = a.ty_var(0);
        let nat = ty_nat(a);
        let l0 = ty_list(a, tv0);
        let o0 = ty_option(a, tv0);
        let fty = a.ty_fun(nat, o0);
        let vxs = a.mk_fvar(0, l0);
        let ve = a.mk_fvar(1, tv0);
        let vrec = a.mk_fvar(2, fty);
        let vi = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(a);
        let none0 = mk_none(a, tv0);
        let base = mk_lam(a, 3, nat, none0);
        let is_z = a.mk_eq_typed(nat, vi, nz);
        let some_e = mk_some(a, tv0, ve);
        let pi = mk_nat_pred0(a, vi);
        let rec_pi = a.mk_app(vrec, pi);
        let cond = mk_c_cond(a, o0, is_z, some_e, rec_pi);
        let step = mk_lam_many(a, &[(1, tv0), (2, fty), (3, nat)], cond);
        let body = mk_list_fold(a, tv0, fty, base, step, vxs);
        mk_lam(a, 0, l0, body)
    };
    h.list_len_def =
        admit_or_reuse_def_const(core, C_LIST_LEN, 1, register_nat_arith_sigs, mk_list_len_rhs)?;
    h.list_len_unfold = admit_unfold_eq(
        core,
        C_LIST_LEN,
        1,
        h.list_len_def,
        |a| {
            let tv0 = a.ty_var(0);
            let __sw_a49 = ty_list(a, tv0);
            vec![__sw_a49]
        },
        register_nat_arith_sigs,
        mk_list_len_rhs,
    )?;
    h.list_nth_def =
        admit_or_reuse_def_const(core, C_LIST_NTH, 1, register_nat_arith_sigs, mk_list_nth_rhs)?;
    h.list_nth_unfold = admit_unfold_eq(
        core,
        C_LIST_NTH,
        1,
        h.list_nth_def,
        |a| {
            let tv0 = a.ty_var(0);
            let __sw_a50 = ty_list(a, tv0);
            vec![__sw_a50]
        },
        register_nat_arith_sigs,
        mk_list_nth_rhs,
    )?;

    h.list_len_nil = admit_thm_nat_arith(core, |tp| {
        let tv0 = tp.arena_mut().ty_var(0);
        let nat = ty_nat(tp.arena_mut());
        let l0 = ty_list(tp.arena_mut(), tv0);
        let vxs = tp.arena_mut().mk_fvar(0, l0);
        let _ve = tp.arena_mut().mk_fvar(1, tv0);
        let vacc = tp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let sacc = mk_nat_suc(tp.arena_mut(), vacc);
        let step = mk_lam_many(tp.arena_mut(), &[(1, tv0), (2, nat)], sacc);
        let __sw_t902 = mk_list_len(tp.arena_mut(), tv0, vxs);
        let __sw_t903 = mk_list_fold(tp.arena_mut(), tv0, nat, nz, step, vxs);
        let u_s = tp.arena_mut().mk_eq_typed(nat, __sw_t902, __sw_t903,);
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let __sw_t904 = tp.ref_thm_concl(h.list_len_unfold, u_s);
        let u = tp.inst_term(__sw_t904, vec![(0, l0, nil0)]);
        let fnil = list_fold_nil_step(tp, &nl, tv0, nat, nz, step);
        tp.trans(u, fnil)
    })?;
    h.list_len_cons = admit_thm_nat_arith(core, |tp| {
        let tv0 = tp.arena_mut().ty_var(0);
        let nat = ty_nat(tp.arena_mut());
        let l0 = ty_list(tp.arena_mut(), tv0);
        let ve = tp.arena_mut().mk_fvar(0, tv0);
        let vt = tp.arena_mut().mk_fvar(1, l0);
        let vxs = tp.arena_mut().mk_fvar(0, l0);
        let _v1 = tp.arena_mut().mk_fvar(1, tv0);
        let v2 = tp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let sacc = mk_nat_suc(tp.arena_mut(), v2);
        let step = mk_lam_many(tp.arena_mut(), &[(1, tv0), (2, nat)], sacc);
        let __sw_t905 = mk_list_len(tp.arena_mut(), tv0, vxs);
        let __sw_t906 = mk_list_fold(tp.arena_mut(), tv0, nat, nz, step, vxs);
        let u_s = tp.arena_mut().mk_eq_typed(nat, __sw_t905, __sw_t906,);
        let u_r = tp.ref_thm_concl(h.list_len_unfold, u_s);
        let cet = mk_cons(tp.arena_mut(), tv0, ve, vt);
        let u1 = tp.inst_term(u_r, vec![(0, l0, cet)]);
        let fc = list_fold_cons_step(tp, &nl, tv0, nat, nz, step, ve, vt);
        let rec_t = mk_list_fold(tp.arena_mut(), tv0, nat, nz, step, vt);
        let b = tp.beta_n(step, &[ve, rec_t]);
        let u0 = tp.inst_term(u_r, vec![(0, l0, vt)]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_t907 = tp.sym(u0);
        let __sw_t908 = tp.app_eq(suc_c, __sw_t907);
        tp.trans_chain(&[u1, fc, b, __sw_t908])
    })?;

    let mk_nth_parts = |a: &mut HolArena, tv0: TypeId| -> (TermId, TermId) {
        let nat = ty_nat(a);
        let o0 = ty_option(a, tv0);
        let fty = a.ty_fun(nat, o0);
        let ve = a.mk_fvar(1, tv0);
        let vrec = a.mk_fvar(2, fty);
        let vi = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(a);
        let none0 = mk_none(a, tv0);
        let base = mk_lam(a, 3, nat, none0);
        let is_z = a.mk_eq_typed(nat, vi, nz);
        let some_e = mk_some(a, tv0, ve);
        let pi = mk_nat_pred0(a, vi);
        let rec_pi = a.mk_app(vrec, pi);
        let cond = mk_c_cond(a, o0, is_z, some_e, rec_pi);
        let step = mk_lam_many(a, &[(1, tv0), (2, fty), (3, nat)], cond);
        (base, step)
    };
    h.list_nth_nil = admit_thm_nat_arith(core, |tp| {
        let tv0 = tp.arena_mut().ty_var(0);
        let nat = ty_nat(tp.arena_mut());
        let l0 = ty_list(tp.arena_mut(), tv0);
        let o0 = ty_option(tp.arena_mut(), tv0);
        let fty = tp.arena_mut().ty_fun(nat, o0);
        let vxs = tp.arena_mut().mk_fvar(0, l0);
        let vi = tp.arena_mut().mk_fvar(0, nat);
        let (base, step) = mk_nth_parts(tp.arena_mut(), tv0);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![tv0]);
        let __sw_t909 = tp.arena_mut().mk_app(nth_c, vxs);
        let __sw_t910 = mk_list_fold(tp.arena_mut(), tv0, fty, base, step, vxs);
        let u_s = tp.arena_mut().mk_eq_typed(fty, __sw_t909, __sw_t910,);
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let __sw_t911 = tp.ref_thm_concl(h.list_nth_unfold, u_s);
        let u = tp.inst_term(__sw_t911, vec![(0, l0, nil0)]);
        let fnil = list_fold_nil_step(tp, &nl, tv0, fty, base, step);
        let __sw_t912 = tp.trans(u, fnil);
        let __sw_t913 = tp.refl(vi);
        let t1 = tp.mk_comb(__sw_t912, __sw_t913);
        let b = tp.beta(base, vi);
        tp.trans(t1, b)
    })?;
    h.list_nth_cons_zero = admit_thm_nat_arith(core, |tp| {
        let tv0 = tp.arena_mut().ty_var(0);
        let nat = ty_nat(tp.arena_mut());
        let l0 = ty_list(tp.arena_mut(), tv0);
        let o0 = ty_option(tp.arena_mut(), tv0);
        let fty = tp.arena_mut().ty_fun(nat, o0);
        let ve = tp.arena_mut().mk_fvar(0, tv0);
        let vt = tp.arena_mut().mk_fvar(1, l0);
        let vxs = tp.arena_mut().mk_fvar(0, l0);
        let nz = mk_nat_zero(tp.arena_mut());
        let (base, step) = mk_nth_parts(tp.arena_mut(), tv0);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![tv0]);
        let __sw_t914 = tp.arena_mut().mk_app(nth_c, vxs);
        let __sw_t915 = mk_list_fold(tp.arena_mut(), tv0, fty, base, step, vxs);
        let u_s = tp.arena_mut().mk_eq_typed(fty, __sw_t914, __sw_t915,);
        let cet = mk_cons(tp.arena_mut(), tv0, ve, vt);
        let __sw_t916 = tp.ref_thm_concl(h.list_nth_unfold, u_s);
        let u1 = tp.inst_term(__sw_t916, vec![(0, l0, cet)]);
        let fc = list_fold_cons_step(tp, &nl, tv0, fty, base, step, ve, vt);
        let __sw_t917 = tp.trans(u1, fc);
        let __sw_t918 = tp.refl(nz);
        let t1 = tp.mk_comb(__sw_t917, __sw_t918);
        let rec_t = mk_list_fold(tp.arena_mut(), tv0, fty, base, step, vt);
        let b = tp.beta_n(step, &[ve, rec_t, nz]);
        let __sw_t919 = tp.refl(nz);
        let rz_t = eq_to_true_step(tp, &l, __sw_t919);
        let some_e = mk_some(tp.arena_mut(), tv0, ve);
        let __sw_t920 = mk_nat_pred0(tp.arena_mut(), nz);
        let rec_pz = tp.arena_mut().mk_app(rec_t, __sw_t920);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![o0]);
        let __sw_t921 = tp.refl(some_e);
        let __sw_t922 = tp.refl(rec_pz);
        let ceq = tp.app_many_eq(cond_c, &[rz_t, __sw_t921, __sw_t922]);
        let ct = tp.cond_true_step(&l, o0, some_e, rec_pz);
        tp.trans_chain(&[t1, b, ceq, ct])
    })?;
    h.list_nth_cons_suc = admit_thm_nat_arith(core, |tp| {
        let tv0 = tp.arena_mut().ty_var(0);
        let nat = ty_nat(tp.arena_mut());
        let l0 = ty_list(tp.arena_mut(), tv0);
        let o0 = ty_option(tp.arena_mut(), tv0);
        let fty = tp.arena_mut().ty_fun(nat, o0);
        let ve = tp.arena_mut().mk_fvar(0, tv0);
        let vt = tp.arena_mut().mk_fvar(1, l0);
        let vi = tp.arena_mut().mk_fvar(2, nat);
        let vxs = tp.arena_mut().mk_fvar(0, l0);
        let si = mk_nat_suc(tp.arena_mut(), vi);
        let (base, step) = mk_nth_parts(tp.arena_mut(), tv0);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![tv0]);
        let __sw_t923 = tp.arena_mut().mk_app(nth_c, vxs);
        let __sw_t924 = mk_list_fold(tp.arena_mut(), tv0, fty, base, step, vxs);
        let u_s = tp.arena_mut().mk_eq_typed(fty, __sw_t923, __sw_t924,);
        let u_r = tp.ref_thm_concl(h.list_nth_unfold, u_s);
        let cet = mk_cons(tp.arena_mut(), tv0, ve, vt);
        let u1 = tp.inst_term(u_r, vec![(0, l0, cet)]);
        let fc = list_fold_cons_step(tp, &nl, tv0, fty, base, step, ve, vt);
        let __sw_t925 = tp.trans(u1, fc);
        let __sw_t926 = tp.refl(si);
        let t1 = tp.mk_comb(__sw_t925, __sw_t926);
        let rec_t = mk_list_fold(tp.arena_mut(), tv0, fty, base, step, vt);
        let b = tp.beta_n(step, &[ve, rec_t, si]);
        let __sw_t927 = nat_suc_neq_zero_step(tp, &nl, vi);
        let neq_f = not_to_eq_false(tp, &l, __sw_t927);
        let some_e = mk_some(tp.arena_mut(), tv0, ve);
        let __sw_t928 = mk_nat_pred0(tp.arena_mut(), si);
        let rec_psi = tp.arena_mut().mk_app(rec_t, __sw_t928);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![o0]);
        let __sw_t929 = tp.refl(some_e);
        let __sw_t930 = tp.refl(rec_psi);
        let ceq = tp.app_many_eq(cond_c, &[neq_f, __sw_t929, __sw_t930]);
        let cf = tp.cond_false_step(&l, o0, some_e, rec_psi);
        let __sw_t931 = ref_pred0_s(tp, vi);
        let p_eq = tp.app_eq(rec_t, __sw_t931);
        let u0 = tp.inst_term(u_r, vec![(0, l0, vt)]);
        let __sw_t932 = tp.sym(u0);
        let __sw_t933 = tp.refl(vi);
        let back = tp.mk_comb(__sw_t932, __sw_t933);
        tp.trans_chain(&[t1, b, ceq, cf, p_eq, back])
    })?;

    Ok(h)
}

// ============================================================================
// Layer 2.2: Binary `TY_NAT` Computation Provers & `GodelSwitch.lean` Types / Defs
// ============================================================================

fn ref_na_add_zl(tp: &mut TheoryProof<'_>, na: &NatArithHashes, x: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let lhs = mk_nat_add(tp.arena_mut(), nz, v1);
    let schema = tp.arena_mut().mk_eq_typed(nat, lhs, v1);
    let r = tp.ref_thm_concl(na.nat_add_zero_l, schema);
    tp.inst_term(r, vec![(1, nat, x)])
}

fn ref_na_add_zr(tp: &mut TheoryProof<'_>, na: &NatArithHashes, x: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let lhs = mk_nat_add(tp.arena_mut(), v0, nz);
    let schema = tp.arena_mut().mk_eq_typed(nat, lhs, v0);
    let r = tp.ref_thm_concl(na.nat_add_zero_r, schema);
    tp.inst_term(r, vec![(0, nat, x)])
}

fn ref_na_add_sl(tp: &mut TheoryProof<'_>, na: &NatArithHashes, m: TermId, n: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let s0 = mk_nat_suc(tp.arena_mut(), v0);
    let lhs = mk_nat_add(tp.arena_mut(), s0, v1);
    let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
    let rhs = mk_nat_suc(tp.arena_mut(), a01);
    let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let r = tp.ref_thm_concl(na.nat_add_suc_l, schema);
    tp.inst_term(r, vec![(0, nat, m), (1, nat, n)])
}

fn ref_na_add_comm(tp: &mut TheoryProof<'_>, na: &NatArithHashes, m: TermId, n: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let lhs = mk_nat_add(tp.arena_mut(), v0, v1);
    let rhs = mk_nat_add(tp.arena_mut(), v1, v0);
    let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let r = tp.ref_thm_concl(na.nat_add_comm, schema);
    tp.inst_term(r, vec![(0, nat, m), (1, nat, n)])
}

fn ref_na_add_assoc(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    a_tm: TermId,
    b_tm: TermId,
    c_tm: TermId,
) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
    let lhs = mk_nat_add(tp.arena_mut(), a01, v2);
    let a12 = mk_nat_add(tp.arena_mut(), v1, v2);
    let rhs = mk_nat_add(tp.arena_mut(), v0, a12);
    let schema = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let r = tp.ref_thm_concl(na.nat_add_assoc, schema);
    tp.inst_term(r, vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, c_tm)])
}

fn ref_na_mul_zl(tp: &mut TheoryProof<'_>, na: &NatArithHashes, n: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let lhs = mk_nat_mul(tp.arena_mut(), nz, v1);
    let schema = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
    let r = tp.ref_thm_concl(na.nat_mul_zero_l, schema);
    tp.inst_term(r, vec![(1, nat, n)])
}

fn ref_na_mul_zr(tp: &mut TheoryProof<'_>, na: &NatArithHashes, m: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let lhs = mk_nat_mul(tp.arena_mut(), v0, nz);
    let schema = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
    let r = tp.ref_thm_concl(na.nat_mul_zero_r, schema);
    tp.inst_term(r, vec![(0, nat, m)])
}

fn ref_na_mul_one_r(tp: &mut TheoryProof<'_>, na: &NatArithHashes, m: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let s0 = mk_nat_suc(tp.arena_mut(), nz);
    let lhs = mk_nat_mul(tp.arena_mut(), v0, s0);
    let schema = tp.arena_mut().mk_eq_typed(nat, lhs, v0);
    let r = tp.ref_thm_concl(na.nat_mul_one_r, schema);
    tp.inst_term(r, vec![(0, nat, m)])
}

fn ref_na_bit0_zero(tp: &mut TheoryProof<'_>, na: &NatArithHashes) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let lhs = mk_nat_bit0(tp.arena_mut(), v0);
    let rhs = mk_nat_add(tp.arena_mut(), v0, v0);
    let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let r = tp.ref_thm_concl(na.nat_bit0_unfold, s);
    let t1 = tp.inst_term(r, vec![(0, nat, nz)]);
    let t2 = ref_na_add_zl(tp, na, nz);
    tp.trans(t1, t2)
}

fn prove_nat_suc(tp: &mut TheoryProof<'_>, na: &NatArithHashes, n: u128) -> Step {
    let nat = ty_nat(tp.arena_mut());
    if n == 0 {
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_nat_suc(tp.arena_mut(), nz);
        let rhs = mk_nat_bit1(tp.arena_mut(), nz);
        let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        return tp.ref_thm_concl(na.nat_suc_zero, s);
    }
    let k = n / 2;
    let k_tm = mk_nat_numeral(tp.arena_mut(), k);
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    if n.is_multiple_of(2) {
        let b0 = mk_nat_bit0(tp.arena_mut(), v0);
        let lhs = mk_nat_suc(tp.arena_mut(), b0);
        let rhs = mk_nat_bit1(tp.arena_mut(), v0);
        let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_suc_b0, s);
        tp.inst_term(r, vec![(0, nat, k_tm)])
    } else {
        let b1 = mk_nat_bit1(tp.arena_mut(), v0);
        let lhs = mk_nat_suc(tp.arena_mut(), b1);
        let sv0 = mk_nat_suc(tp.arena_mut(), v0);
        let rhs = mk_nat_bit0(tp.arena_mut(), sv0);
        let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_suc_b1, s);
        let t1 = tp.inst_term(r, vec![(0, nat, k_tm)]);
        let rec = prove_nat_suc(tp, na, k);
        let b0_c = tp.arena_mut().mk_const0(C_NAT_BIT0);
        let t2 = tp.app_eq(b0_c, rec);
        tp.trans(t1, t2)
    }
}

fn prove_nat_add(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    if a == 0 {
        let b_tm = mk_nat_numeral(tp.arena_mut(), b);
        return ref_na_add_zl(tp, na, b_tm);
    }
    if b == 0 {
        let a_tm = mk_nat_numeral(tp.arena_mut(), a);
        return ref_na_add_zr(tp, na, a_tm);
    }
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let ma = a / 2;
    let mb = b / 2;
    let ma_tm = mk_nat_numeral(tp.arena_mut(), ma);
    let mb_tm = mk_nat_numeral(tp.arena_mut(), mb);
    let b0_c = tp.arena_mut().mk_const0(C_NAT_BIT0);
    let b1_c = tp.arena_mut().mk_const0(C_NAT_BIT1);
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
    match (a % 2, b % 2) {
        (0, 0) => {
            let l0 = mk_nat_bit0(tp.arena_mut(), v0);
            let l1 = mk_nat_bit0(tp.arena_mut(), v1);
            let lhs = mk_nat_add(tp.arena_mut(), l0, l1);
            let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
            let rhs = mk_nat_bit0(tp.arena_mut(), a01);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_add_b0_b0, s);
            let t1 = tp.inst_term(r, vec![(0, nat, ma_tm), (1, nat, mb_tm)]);
            let rec = prove_nat_add(tp, na, ma, mb);
            let t2 = tp.app_eq(b0_c, rec);
            tp.trans(t1, t2)
        }
        (0, 1) => {
            let l0 = mk_nat_bit0(tp.arena_mut(), v0);
            let l1 = mk_nat_bit1(tp.arena_mut(), v1);
            let lhs = mk_nat_add(tp.arena_mut(), l0, l1);
            let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
            let rhs = mk_nat_bit1(tp.arena_mut(), a01);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_add_b0_b1, s);
            let t1 = tp.inst_term(r, vec![(0, nat, ma_tm), (1, nat, mb_tm)]);
            let rec = prove_nat_add(tp, na, ma, mb);
            let t2 = tp.app_eq(b1_c, rec);
            tp.trans(t1, t2)
        }
        (1, 0) => {
            let l0 = mk_nat_bit1(tp.arena_mut(), v0);
            let l1 = mk_nat_bit0(tp.arena_mut(), v1);
            let lhs = mk_nat_add(tp.arena_mut(), l0, l1);
            let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
            let rhs = mk_nat_bit1(tp.arena_mut(), a01);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_add_b1_b0, s);
            let t1 = tp.inst_term(r, vec![(0, nat, ma_tm), (1, nat, mb_tm)]);
            let rec = prove_nat_add(tp, na, ma, mb);
            let t2 = tp.app_eq(b1_c, rec);
            tp.trans(t1, t2)
        }
        _ => {
            let l0 = mk_nat_bit1(tp.arena_mut(), v0);
            let l1 = mk_nat_bit1(tp.arena_mut(), v1);
            let lhs = mk_nat_add(tp.arena_mut(), l0, l1);
            let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
            let sa01 = mk_nat_suc(tp.arena_mut(), a01);
            let rhs = mk_nat_bit0(tp.arena_mut(), sa01);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_add_b1_b1, s);
            let t1 = tp.inst_term(r, vec![(0, nat, ma_tm), (1, nat, mb_tm)]);
            let rec = prove_nat_add(tp, na, ma, mb);
            let t2 = tp.app_eq(suc_c, rec);
            let t3 = prove_nat_suc(tp, na, ma + mb);
            let t23 = tp.trans(t2, t3);
            let t4 = tp.app_eq(b0_c, t23);
            tp.trans(t1, t4)
        }
    }
}

fn prove_nat_mul(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    if a == 0 {
        let b_tm = mk_nat_numeral(tp.arena_mut(), b);
        return ref_na_mul_zl(tp, na, b_tm);
    }
    if b == 0 {
        let a_tm = mk_nat_numeral(tp.arena_mut(), a);
        return ref_na_mul_zr(tp, na, a_tm);
    }
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let ma = a / 2;
    let ma_tm = mk_nat_numeral(tp.arena_mut(), ma);
    let b_tm = mk_nat_numeral(tp.arena_mut(), b);
    let b0_c = tp.arena_mut().mk_const0(C_NAT_BIT0);
    if a.is_multiple_of(2) {
        let b0v0 = mk_nat_bit0(tp.arena_mut(), v0);
        let lhs = mk_nat_mul(tp.arena_mut(), b0v0, v1);
        let m01 = mk_nat_mul(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_bit0(tp.arena_mut(), m01);
        let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_mul_b0_l, s);
        let t1 = tp.inst_term(r, vec![(0, nat, ma_tm), (1, nat, b_tm)]);
        let rec = prove_nat_mul(tp, na, ma, b);
        let t2 = tp.app_eq(b0_c, rec);
        tp.trans(t1, t2)
    } else {
        let b1v0 = mk_nat_bit1(tp.arena_mut(), v0);
        let lhs = mk_nat_mul(tp.arena_mut(), b1v0, v1);
        let m01 = mk_nat_mul(tp.arena_mut(), v0, v1);
        let b0m01 = mk_nat_bit0(tp.arena_mut(), m01);
        let rhs = mk_nat_add(tp.arena_mut(), v1, b0m01);
        let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_mul_b1_l, s);
        let t1 = tp.inst_term(r, vec![(0, nat, ma_tm), (1, nat, b_tm)]);
        let rec = prove_nat_mul(tp, na, ma, b);
        let t2_b0 = tp.app_eq(b0_c, rec);
        let prod = ma * b;
        let t2 = if prod == 0 {
            let z = ref_na_bit0_zero(tp, na);
            tp.trans(t2_b0, z)
        } else {
            t2_b0
        };
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let rb = tp.refl(b_tm);
        let t3 = tp.app2_eq(add_c, rb, t2);
        let t4 = prove_nat_add(tp, na, b, 2 * prod);
        tp.trans_chain(&[t1, t3, t4])
    }
}

fn prove_nat_le(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    assert!(a <= b, "prove_nat_le requires a <= b");
    let d = b - a;
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let a02 = mk_nat_add(tp.arena_mut(), v0, v2);
    let hyp = tp.arena_mut().mk_eq_typed(nat, a02, v1);
    let le = mk_nat_le(tp.arena_mut(), v0, v1);
    let s = mk_c_imp(tp.arena_mut(), hyp, le);
    let r = tp.ref_thm_concl(na.nat_le_from_add, s);
    let a_tm = mk_nat_numeral(tp.arena_mut(), a);
    let b_tm = mk_nat_numeral(tp.arena_mut(), b);
    let d_tm = mk_nat_numeral(tp.arena_mut(), d);
    let inst = tp.inst_term(r, vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, d_tm)]);
    let eq = prove_nat_add(tp, na, a, d);
    tp.mp(&na.nl.logic, inst, eq)
}

fn prove_nat_lt(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    assert!(a < b, "prove_nat_lt requires a < b");
    let d = b - a - 1;
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let sv2 = mk_nat_suc(tp.arena_mut(), v2);
    let a0s2 = mk_nat_add(tp.arena_mut(), v0, sv2);
    let hyp = tp.arena_mut().mk_eq_typed(nat, a0s2, v1);
    let lt = mk_nat_lt(tp.arena_mut(), v0, v1);
    let s = mk_c_imp(tp.arena_mut(), hyp, lt);
    let r = tp.ref_thm_concl(na.nat_lt_from_add_suc, s);
    let a_tm = mk_nat_numeral(tp.arena_mut(), a);
    let b_tm = mk_nat_numeral(tp.arena_mut(), b);
    let d_tm = mk_nat_numeral(tp.arena_mut(), d);
    let inst = tp.inst_term(r, vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, d_tm)]);
    let sd_eq = prove_nat_suc(tp, na, d);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let ra = tp.refl(a_tm);
    let t1 = tp.app2_eq(add_c, ra, sd_eq);
    let t2 = prove_nat_add(tp, na, a, d + 1);
    let eq = tp.trans(t1, t2);
    tp.mp(&na.nl.logic, inst, eq)
}

fn ref_na_not_le_iff_lt(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a_tm: TermId, b_tm: TermId) -> Step {
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let le01 = mk_nat_le(tp.arena_mut(), v0, v1);
    let lhs = mk_c_not(tp.arena_mut(), le01);
    let rhs = mk_nat_lt(tp.arena_mut(), v1, v0);
    let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
    let r = tp.ref_thm_concl(na.nat_not_le_iff_lt, s);
    tp.inst_term(r, vec![(0, nat, a_tm), (1, nat, b_tm)])
}

fn prove_nat_le_eq(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    if a <= b {
        let th = prove_nat_le(tp, na, a, b);
        eq_to_true_step(tp, &na.nl.logic, th)
    } else {
        let th_lt = prove_nat_lt(tp, na, b, a);
        let a_tm = mk_nat_numeral(tp.arena_mut(), a);
        let b_tm = mk_nat_numeral(tp.arena_mut(), b);
        let iff = ref_na_not_le_iff_lt(tp, na, a_tm, b_tm);
        let not_le = tp.eq_mp_rev(iff, th_lt);
        not_to_eq_false(tp, &na.nl.logic, not_le)
    }
}

fn prove_nat_lt_eq(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    if a < b {
        let th = prove_nat_lt(tp, na, a, b);
        eq_to_true_step(tp, &na.nl.logic, th)
    } else {
        let th_le = prove_nat_le(tp, na, b, a);
        let a_tm = mk_nat_numeral(tp.arena_mut(), a);
        let b_tm = mk_nat_numeral(tp.arena_mut(), b);
        let lt_ab = mk_nat_lt(tp.arena_mut(), a_tm, b_tm);
        let a_lt = tp.assume(lt_ab);
        let iff = ref_na_not_le_iff_lt(tp, na, b_tm, a_tm);
        let not_le = tp.eq_mp_rev(iff, a_lt);
        let th_f = tp.not_elim(&na.nl.logic, not_le, th_le);
        let not_lt = tp.not_intro(&na.nl.logic, lt_ab, th_f);
        not_to_eq_false(tp, &na.nl.logic, not_lt)
    }
}

fn prove_nat_neq(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    assert!(a != b, "prove_nat_neq requires a != b");
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let lt01 = mk_nat_lt(tp.arena_mut(), v0, v1);
    let eq01 = tp.arena_mut().mk_eq_typed(nat, v0, v1);
    let neq01 = mk_c_not(tp.arena_mut(), eq01);
    let s = mk_c_imp(tp.arena_mut(), lt01, neq01);
    let r = tp.ref_thm_concl(na.nat_lt_neq, s);
    let a_tm = mk_nat_numeral(tp.arena_mut(), a);
    let b_tm = mk_nat_numeral(tp.arena_mut(), b);
    if a < b {
        let th_lt = prove_nat_lt(tp, na, a, b);
        let inst = tp.inst_term(r, vec![(0, nat, a_tm), (1, nat, b_tm)]);
        tp.mp(&na.nl.logic, inst, th_lt)
    } else {
        let th_lt = prove_nat_lt(tp, na, b, a);
        let inst = tp.inst_term(r, vec![(0, nat, b_tm), (1, nat, a_tm)]);
        let neq_ba = tp.mp(&na.nl.logic, inst, th_lt);
        let eq_ab = tp.arena_mut().mk_eq_typed(nat, a_tm, b_tm);
        let a_eq = tp.assume(eq_ab);
        let ba = tp.sym(a_eq);
        let th_f = tp.not_elim(&na.nl.logic, neq_ba, ba);
        tp.not_intro(&na.nl.logic, eq_ab, th_f)
    }
}

fn prove_nat_eq_bool(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    if a == b {
        let a_tm = mk_nat_numeral(tp.arena_mut(), a);
        let r = tp.refl(a_tm);
        eq_to_true_step(tp, &na.nl.logic, r)
    } else {
        let neq = prove_nat_neq(tp, na, a, b);
        not_to_eq_false(tp, &na.nl.logic, neq)
    }
}

fn prove_nat_sub(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let a_tm = mk_nat_numeral(tp.arena_mut(), a);
    let b_tm = mk_nat_numeral(tp.arena_mut(), b);
    // nat_sub_add_cancel: (v0 + v1 = v2) -> (v2 - v0 = v1)
    let ref_sac = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId, d: TermId, eq: Step| -> Step {
        let axd = mk_nat_add(tp.arena_mut(), v0, v1);
        let hyp = tp.arena_mut().mk_eq_typed(nat, axd, v2);
        let syx = mk_nat_sub(tp.arena_mut(), v2, v0);
        let concl = tp.arena_mut().mk_eq_typed(nat, syx, v1);
        let s = mk_c_imp(tp.arena_mut(), hyp, concl);
        let r = tp.ref_thm_concl(na.nat_sub_add_cancel, s);
        let inst = tp.inst_term(r, vec![(0, nat, x), (1, nat, d), (2, nat, y)]);
        tp.mp(&na.nl.logic, inst, eq)
    };
    if a >= b {
        let d = a - b;
        let d_tm = mk_nat_numeral(tp.arena_mut(), d);
        let eq = prove_nat_add(tp, na, b, d);
        ref_sac(tp, b_tm, a_tm, d_tm, eq)
    } else {
        // a < b: b = a + d, so a - b = a - (a + d) = (a - a) - d = 0 - d = 0
        let d = b - a;
        let d_tm = mk_nat_numeral(tp.arena_mut(), d);
        let nz = mk_nat_zero(tp.arena_mut());
        let eq_b = prove_nat_add(tp, na, a, d);
        let b_eq_ad = tp.sym(eq_b);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let ra = tp.refl(a_tm);
        let t1 = tp.app2_eq(sub_c, ra, b_eq_ad); // a - b = a - (a + d)
        let s_ss = {
            let s01 = mk_nat_sub(tp.arena_mut(), v0, v1);
            let lhs = mk_nat_sub(tp.arena_mut(), s01, v2);
            let a12 = mk_nat_add(tp.arena_mut(), v1, v2);
            let rhs = mk_nat_sub(tp.arena_mut(), v0, a12);
            tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let r_ss = tp.ref_thm_concl(na.nat_sub_sub, s_ss);
        let ss_i = tp.inst_term(r_ss, vec![(0, nat, a_tm), (1, nat, a_tm), (2, nat, d_tm)]);
        let t2 = tp.sym(ss_i); // a - (a + d) = (a - a) - d
        let eq_az = ref_na_add_zr(tp, na, a_tm);
        let aa_eq_z = ref_sac(tp, a_tm, a_tm, nz, eq_az);
        let rd = tp.refl(d_tm);
        let t3 = tp.app2_eq(sub_c, aa_eq_z, rd); // (a - a) - d = 0 - d
        let s_zl = {
            let lhs = mk_nat_sub(tp.arena_mut(), nz, v0);
            tp.arena_mut().mk_eq_typed(nat, lhs, nz)
        };
        let r_zl = tp.ref_thm_concl(na.nat_sub_zero_l, s_zl);
        let t4 = tp.inst_term(r_zl, vec![(0, nat, d_tm)]);
        tp.trans_chain(&[t1, t2, t3, t4])
    }
}

fn prove_nat_max(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: u128, b: u128) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let a_tm = mk_nat_numeral(tp.arena_mut(), a);
    let b_tm = mk_nat_numeral(tp.arena_mut(), b);
    let max01 = mk_nat_max(tp.arena_mut(), v0, v1);
    if a <= b {
        let h_le = mk_nat_le(tp.arena_mut(), v0, v1);
        let concl = tp.arena_mut().mk_eq_typed(nat, max01, v1);
        let s = mk_c_imp(tp.arena_mut(), h_le, concl);
        let r = tp.ref_thm_concl(na.nat_max_eq_r, s);
        let inst = tp.inst_term(r, vec![(0, nat, a_tm), (1, nat, b_tm)]);
        let le = prove_nat_le(tp, na, a, b);
        tp.mp(&na.nl.logic, inst, le)
    } else {
        let h_le = mk_nat_le(tp.arena_mut(), v1, v0);
        let concl = tp.arena_mut().mk_eq_typed(nat, max01, v0);
        let s = mk_c_imp(tp.arena_mut(), h_le, concl);
        let r = tp.ref_thm_concl(na.nat_max_eq_l, s);
        let inst = tp.inst_term(r, vec![(0, nat, a_tm), (1, nat, b_tm)]);
        let le = prove_nat_le(tp, na, b, a);
        tp.mp(&na.nl.logic, inst, le)
    }
}

fn prove_nat_div_mod(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    a: u128,
    b: u128,
) -> (Step, Step) {
    assert!(b > 0, "prove_nat_div_mod requires b > 0");
    let q = a / b;
    let r = a % b;
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let v3 = tp.arena_mut().mk_fvar(3, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let h1 = mk_nat_lt(tp.arena_mut(), nz, v1);
    let h2 = mk_nat_lt(tp.arena_mut(), v3, v1);
    let qb = mk_nat_mul(tp.arena_mut(), v2, v1);
    let qbr = mk_nat_add(tp.arena_mut(), qb, v3);
    let h3 = tp.arena_mut().mk_eq_typed(nat, v0, qbr);
    let d01 = mk_nat_div(tp.arena_mut(), v0, v1);
    let m01 = mk_nat_mod(tp.arena_mut(), v0, v1);
    let eq_q = tp.arena_mut().mk_eq_typed(nat, d01, v2);
    let eq_r = tp.arena_mut().mk_eq_typed(nat, m01, v3);
    let conj = mk_c_and(tp.arena_mut(), eq_q, eq_r);
    let i3 = mk_c_imp(tp.arena_mut(), h3, conj);
    let i2 = mk_c_imp(tp.arena_mut(), h2, i3);
    let s = mk_c_imp(tp.arena_mut(), h1, i2);
    let th_u = tp.ref_thm_concl(na.nat_div_mod_unique, s);
    let a_tm = mk_nat_numeral(tp.arena_mut(), a);
    let b_tm = mk_nat_numeral(tp.arena_mut(), b);
    let q_tm = mk_nat_numeral(tp.arena_mut(), q);
    let r_tm = mk_nat_numeral(tp.arena_mut(), r);
    let inst = tp.inst_term(
        th_u,
        vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, q_tm), (3, nat, r_tm)],
    );
    let p1 = prove_nat_lt(tp, na, 0, b);
    let p2 = prove_nat_lt(tp, na, r, b);
    let mul_eq = prove_nat_mul(tp, na, q, b);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let rr = tp.refl(r_tm);
    let t1 = tp.app2_eq(add_c, mul_eq, rr);
    let t2 = prove_nat_add(tp, na, q * b, r);
    let t12 = tp.trans(t1, t2);
    let p3 = tp.sym(t12);
    let both = tp.mp_many(&na.nl.logic, inst, &[p1, p2, p3]);
    let div_eq = tp.conj_l(&na.nl.logic, both);
    let mod_eq = tp.conj_r(&na.nl.logic, both);
    (div_eq, mod_eq)
}

fn prove_bool_and(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: bool, b_val: bool) -> Step {
    let bt = tp.arena().ty_bool();
    let v0 = tp.arena_mut().mk_fvar(0, bt);
    let ct = mk_c_true(tp.arena_mut());
    let cf = mk_c_false(tp.arena_mut());
    let b_tm = if b_val { ct } else { cf };
    if a {
        let lhs = mk_c_and(tp.arena_mut(), ct, v0);
        let s = tp.arena_mut().mk_eq_typed(bt, lhs, v0);
        let r = tp.ref_thm_concl(na.and_t_l, s);
        tp.inst_term(r, vec![(0, bt, b_tm)])
    } else {
        let lhs = mk_c_and(tp.arena_mut(), cf, v0);
        let s = tp.arena_mut().mk_eq_typed(bt, lhs, cf);
        let r = tp.ref_thm_concl(na.and_f_l, s);
        tp.inst_term(r, vec![(0, bt, b_tm)])
    }
}

fn prove_bool_or(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: bool, b_val: bool) -> Step {
    let l = &na.nl.logic;
    let ct = mk_c_true(tp.arena_mut());
    let cf = mk_c_false(tp.arena_mut());
    let a_tm = if a { ct } else { cf };
    let b_tm = if b_val { ct } else { cf };
    if a {
        let th_t = tp.truth(l);
        let disj = tp.or_intro_l(l, th_t, b_tm);
        eq_to_true_step(tp, l, disj)
    } else if b_val {
        let th_t = tp.truth(l);
        let disj = tp.or_intro_r(l, a_tm, th_t);
        eq_to_true_step(tp, l, disj)
    } else {
        let or_ff = mk_c_or(tp.arena_mut(), cf, cf);
        let a_or = tp.assume(or_ff);
        let a_f = tp.assume(cf);
        let id_f = tp.disch(l, cf, a_f);
        let th_f = tp.or_elim(l, a_or, id_f, id_f);
        let not_or = tp.not_intro(l, or_ff, th_f);
        not_to_eq_false(tp, l, not_or)
    }
}

fn prove_list_len(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    elems: &[TermId],
) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let tv0 = tp.arena_mut().ty_var(0);
    let l0 = ty_list(tp.arena_mut(), tv0);
    if elems.is_empty() {
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let lhs = mk_list_len(tp.arena_mut(), tv0, nil0);
        let nz = mk_nat_zero(tp.arena_mut());
        let s = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
        let r = tp.ref_thm_concl(na.list_len_nil, s);
        return tp.inst_type(r, vec![(0, elem_ty)]);
    }
    let ve = tp.arena_mut().mk_fvar(0, tv0);
    let vt = tp.arena_mut().mk_fvar(1, l0);
    let cet = mk_cons(tp.arena_mut(), tv0, ve, vt);
    let lhs = mk_list_len(tp.arena_mut(), tv0, cet);
    let lt = mk_list_len(tp.arena_mut(), tv0, vt);
    let rhs = mk_nat_suc(tp.arena_mut(), lt);
    let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let r = tp.ref_thm_concl(na.list_len_cons, s);
    let r_ty = tp.inst_type(r, vec![(0, elem_ty)]);
    let lc = ty_list(tp.arena_mut(), elem_ty);
    let mut tail_tm = mk_nil(tp.arena_mut(), elem_ty);
    for &x in elems[1..].iter().rev() {
        tail_tm = mk_cons(tp.arena_mut(), elem_ty, x, tail_tm);
    }
    let t1 = tp.inst_term(r_ty, vec![(0, elem_ty, elems[0]), (1, lc, tail_tm)]);
    let rec = prove_list_len(tp, na, elem_ty, &elems[1..]);
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
    let t2 = tp.app_eq(suc_c, rec);
    let t3 = prove_nat_suc(tp, na, (elems.len() - 1) as u128);
    tp.trans_chain(&[t1, t2, t3])
}

fn prove_list_nth(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    elems: &[TermId],
    idx: u128,
) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let tv0 = tp.arena_mut().ty_var(0);
    let o0 = ty_option(tp.arena_mut(), tv0);
    let l0 = ty_list(tp.arena_mut(), tv0);
    let idx_tm = mk_nat_numeral(tp.arena_mut(), idx);
    if elems.is_empty() {
        let vi = tp.arena_mut().mk_fvar(0, nat);
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let lhs = mk_list_nth(tp.arena_mut(), tv0, nil0, vi);
        let rhs = mk_none(tp.arena_mut(), tv0);
        let s = tp.arena_mut().mk_eq_typed(o0, lhs, rhs);
        let r = tp.ref_thm_concl(na.list_nth_nil, s);
        let r_ty = tp.inst_type(r, vec![(0, elem_ty)]);
        return tp.inst_term(r_ty, vec![(0, nat, idx_tm)]);
    }
    let lc = ty_list(tp.arena_mut(), elem_ty);
    let mut tail_tm = mk_nil(tp.arena_mut(), elem_ty);
    for &x in elems[1..].iter().rev() {
        tail_tm = mk_cons(tp.arena_mut(), elem_ty, x, tail_tm);
    }
    let ve = tp.arena_mut().mk_fvar(0, tv0);
    let vt = tp.arena_mut().mk_fvar(1, l0);
    let cet = mk_cons(tp.arena_mut(), tv0, ve, vt);
    if idx == 0 {
        let nz = mk_nat_zero(tp.arena_mut());
        let lhs = mk_list_nth(tp.arena_mut(), tv0, cet, nz);
        let rhs = mk_some(tp.arena_mut(), tv0, ve);
        let s = tp.arena_mut().mk_eq_typed(o0, lhs, rhs);
        let r = tp.ref_thm_concl(na.list_nth_cons_zero, s);
        let r_ty = tp.inst_type(r, vec![(0, elem_ty)]);
        tp.inst_term(r_ty, vec![(0, elem_ty, elems[0]), (1, lc, tail_tm)])
    } else {
        let prev = idx - 1;
        let prev_tm = mk_nat_numeral(tp.arena_mut(), prev);
        let suc_eq = prove_nat_suc(tp, na, prev);
        let idx_eq_s = tp.sym(suc_eq); // num(idx) = S (num(idx - 1))
        let xs_tm = mk_cons(tp.arena_mut(), elem_ty, elems[0], tail_tm);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![elem_ty]);
        let r_xs = tp.refl(xs_tm);
        let t0 = tp.app2_eq(nth_c, r_xs, idx_eq_s);

        let vi = tp.arena_mut().mk_fvar(2, nat);
        let si = mk_nat_suc(tp.arena_mut(), vi);
        let lhs = mk_list_nth(tp.arena_mut(), tv0, cet, si);
        let rhs = mk_list_nth(tp.arena_mut(), tv0, vt, vi);
        let s = tp.arena_mut().mk_eq_typed(o0, lhs, rhs);
        let r = tp.ref_thm_concl(na.list_nth_cons_suc, s);
        let r_ty = tp.inst_type(r, vec![(0, elem_ty)]);
        let t1 = tp.inst_term(
            r_ty,
            vec![(0, elem_ty, elems[0]), (1, lc, tail_tm), (2, nat, prev_tm)],
        );
        let rec = prove_list_nth(tp, na, elem_ty, &elems[1..], prev);
        tp.trans_chain(&[t0, t1, rec])
    }
}

// ---- Type & Term Constructors for `GodelSwitch.lean` ----

pub fn ty_worker(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_WORKER, vec![])
}
pub fn ty_search_policy(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SEARCH_POLICY, vec![])
}
pub fn ty_patch_kind(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_PATCH_KIND, vec![])
}
pub fn ty_patch(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_PATCH, vec![])
}
pub fn ty_snapshot(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SNAPSHOT, vec![])
}
pub fn ty_deployment(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_DEPLOYMENT, vec![])
}
pub fn ty_switch_arm(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SWITCH_ARM, vec![])
}
pub fn ty_switch_decision(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SWITCH_DECISION, vec![])
}
pub fn ty_switch_cert(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SWITCH_CERT, vec![])
}

fn ty_tuple(a: &mut HolArena, tys: &[TypeId]) -> TypeId {
    assert!(!tys.is_empty());
    let mut acc = *tys.last().unwrap();
    for &t in tys[..tys.len() - 1].iter().rev() {
        acc = ty_pair(a, t, acc);
    }
    acc
}

fn mk_tuple(a: &mut HolArena, tys: &[TypeId], vals: &[TermId]) -> TermId {
    assert_eq!(tys.len(), vals.len());
    assert!(!tys.is_empty());
    let mut acc_t = *tys.last().unwrap();
    let mut acc_v = *vals.last().unwrap();
    for i in (0..tys.len() - 1).rev() {
        acc_v = mk_pair(a, tys[i], acc_t, vals[i], acc_v);
        acc_t = ty_pair(a, tys[i], acc_t);
    }
    acc_v
}

fn mk_tuple_proj(a: &mut HolArena, tys: &[TypeId], tuple_tm: TermId, idx: usize) -> TermId {
    assert!(idx < tys.len());
    let mut cur_tm = tuple_tm;
    for i in 0..idx {
        let rest_ty = ty_tuple(a, &tys[i + 1..]);
        cur_tm = mk_snd(a, tys[i], rest_ty, cur_tm);
    }
    if idx + 1 == tys.len() {
        cur_tm
    } else {
        let rest_ty = ty_tuple(a, &tys[idx + 1..]);
        mk_fst(a, tys[idx], rest_ty, cur_tm)
    }
}

fn ty_fun_many(a: &mut HolArena, args: &[TypeId], ret: TypeId) -> TypeId {
    let mut acc = ret;
    for &t in args.iter().rev() {
        acc = a.ty_fun(t, acc);
    }
    acc
}

fn ty_worker_fields(a: &mut HolArena) -> Vec<TypeId> {
    let n = ty_nat(a);
    vec![n, n, n, n]
}

fn ty_policy_fields(a: &mut HolArena) -> Vec<TypeId> {
    let n = ty_nat(a);
    let ln = ty_list(a, n);
    vec![n, ln, ln, n, n]
}

fn ty_pk_wu_payload(a: &mut HolArena) -> TypeId {
    let w = ty_worker(a);
    let n = ty_nat(a);
    let pol = ty_search_policy(a);
    let op = ty_option(a, pol);
    ty_tuple(a, &[w, n, op])
}

fn ty_pk_rep(a: &mut HolArena) -> TypeId {
    let b = a.ty_bool();
    let wu = ty_pk_wu_payload(a);
    let pol = ty_search_policy(a);
    let inner = ty_pair(a, wu, pol);
    ty_pair(a, b, inner)
}

fn ty_patch_fields(a: &mut HolArena) -> Vec<TypeId> {
    let n = ty_nat(a);
    let pk = ty_patch_kind(a);
    vec![n, pk, n, n, n]
}

fn ty_snapshot_fields(a: &mut HolArena) -> Vec<TypeId> {
    let w = ty_worker(a);
    let pol = ty_search_policy(a);
    let n = ty_nat(a);
    let ln = ty_list(a, n);
    vec![w, pol, n, n, ln, n]
}

fn ty_deployment_fields(a: &mut HolArena) -> Vec<TypeId> {
    let b = a.ty_bool();
    let n = ty_nat(a);
    let p = ty_patch(a);
    let op = ty_option(a, p);
    let vm = ty_fun_many(a, &[n, n, n], b);
    let cat = a.ty_fun(n, op);
    vec![n, n, n, n, n, vm, cat]
}

fn ty_cert_fields(a: &mut HolArena) -> Vec<TypeId> {
    let n = ty_nat(a);
    let b = a.ty_bool();
    vec![n, n, n, n, b, n, n, n]
}

fn ty_rollout_state(a: &mut HolArena) -> TypeId {
    let w = ty_worker(a);
    let pol = ty_search_policy(a);
    let n = ty_nat(a);
    ty_tuple(a, &[w, pol, n])
}

fn ty_rollout_fn(a: &mut HolArena) -> TypeId {
    let w = ty_worker(a);
    let pol = ty_search_policy(a);
    let n = ty_nat(a);
    ty_fun_many(a, &[w, pol, n, n], n)
}

pub fn register_godel_switch_sigs(a: &mut TheoryArena) {
    register_nat_arith_sigs(a);
    register_sw_base_sigs(a);

    let b = a.ty_bool();
    let n = ty_nat(a);
    let sw_n = ty_sw_nat(a);
    let ln = ty_list(a, n);
    let tv0 = a.ty_var(0);

    // 9 types
    for &ty_id in &[
        TY_WORKER,
        TY_SEARCH_POLICY,
        TY_PATCH_KIND,
        TY_PATCH,
        TY_SNAPSHOT,
        TY_DEPLOYMENT,
        TY_SWITCH_ARM,
        TY_SWITCH_DECISION,
        TY_SWITCH_CERT,
    ] {
        a.type_arities.entry(ty_id).or_insert(0);
    }

    let reg_rec = |a: &mut TheoryArena,
                       ty_id: u32,
                       abs_id: u32,
                       rep_id: u32,
                       mk_id: u32,
                       field_ids: &[u32],
                       field_tys: Vec<TypeId>| {
        let ty = a.ty_app(ty_id, vec![]);
        let rep = ty_tuple(a, &field_tys);
        let abs_ty = a.ty_fun(rep, ty);
        let rep_ty = a.ty_fun(ty, rep);
        let mk_ty = ty_fun_many(a, &field_tys, ty);
        a.consts.entry(abs_id).or_insert(ConstSig { ty_arity: 0, ty: abs_ty });
        a.consts.entry(rep_id).or_insert(ConstSig { ty_arity: 0, ty: rep_ty });
        a.consts.entry(mk_id).or_insert(ConstSig { ty_arity: 0, ty: mk_ty });
        for (&fid, &fty) in field_ids.iter().zip(field_tys.iter()) {
            let acc_ty = a.ty_fun(ty, fty);
            a.consts.entry(fid).or_insert(ConstSig { ty_arity: 0, ty: acc_ty });
        }
    };

    let wf = ty_worker_fields(a);
    reg_rec(
        a,
        TY_WORKER,
        C_ABS_WORKER,
        C_REP_WORKER,
        C_MK_WORKER,
        &[
            C_WORKER_ID,
            C_WORKER_COST_PER_JOB,
            C_WORKER_STATE_SCHEMA,
            C_WORKER_BEHAVIOR_ID,
        ],
        wf,
    );

    let pf = ty_policy_fields(a);
    reg_rec(
        a,
        TY_SEARCH_POLICY,
        C_ABS_POLICY,
        C_REP_POLICY,
        C_MK_POLICY,
        &[
            C_POLICY_ID,
            C_POLICY_ORDER,
            C_POLICY_PRIOR_WEIGHTS,
            C_POLICY_STEP_COST,
            C_POLICY_SEARCH_BUDGET_CAP,
        ],
        pf,
    );

    // PatchKind
    let w = ty_worker(a);
    let pol = ty_search_policy(a);
    let op_pol = ty_option(a, pol);
    let pk = ty_patch_kind(a);
    let pk_rep = ty_pk_rep(a);
    let t_is_pk = a.ty_fun(pk_rep, b);
    let t_abs_pk = a.ty_fun(pk_rep, pk);
    let t_rep_pk = a.ty_fun(pk, pk_rep);
    let t_wu = ty_fun_many(a, &[w, n, op_pol], pk);
    let t_psu = a.ty_fun(pol, pk);
    let t_f_wu = ty_fun_many(a, &[w, n, op_pol], tv0);
    let t_f_psu = a.ty_fun(pol, tv0);
    let t_pk_case = ty_fun_many(a, &[pk, t_f_wu, t_f_psu], tv0);
    a.consts.entry(C_IS_PATCH_KIND_REP).or_insert(ConstSig { ty_arity: 0, ty: t_is_pk });
    a.consts.entry(C_ABS_PATCH_KIND).or_insert(ConstSig { ty_arity: 0, ty: t_abs_pk });
    a.consts.entry(C_REP_PATCH_KIND).or_insert(ConstSig { ty_arity: 0, ty: t_rep_pk });
    a.consts.entry(C_PK_WORKER_UPGRADE).or_insert(ConstSig { ty_arity: 0, ty: t_wu });
    a.consts.entry(C_PK_POLICY_SELF_UPGRADE).or_insert(ConstSig { ty_arity: 0, ty: t_psu });
    a.consts.entry(C_PK_CASE).or_insert(ConstSig { ty_arity: 1, ty: t_pk_case });

    let patf = ty_patch_fields(a);
    reg_rec(
        a,
        TY_PATCH,
        C_ABS_PATCH,
        C_REP_PATCH,
        C_MK_PATCH,
        &[
            C_PATCH_ID,
            C_PATCH_KIND,
            C_PATCH_INSTALL_COST,
            C_PATCH_MIGRATION_COST,
            C_PATCH_PROOF_CHECK_COST,
        ],
        patf,
    );

    let sf = ty_snapshot_fields(a);
    reg_rec(
        a,
        TY_SNAPSHOT,
        C_ABS_SNAPSHOT,
        C_REP_SNAPSHOT,
        C_MK_SNAPSHOT,
        &[
            C_SNAP_ACTIVE_WORKER,
            C_SNAP_ACTIVE_POLICY,
            C_SNAP_APP_STATE_HASH,
            C_SNAP_SEARCH_CURSOR,
            C_SNAP_ARCHIVE_EVIDENCE,
            C_SNAP_REMAINING_FUEL,
        ],
        sf,
    );

    let df = ty_deployment_fields(a);
    reg_rec(
        a,
        TY_DEPLOYMENT,
        C_ABS_DEPLOYMENT,
        C_REP_DEPLOYMENT,
        C_MK_DEPLOYMENT,
        &[
            C_DEP_ID,
            C_DEP_SPEC_BEHAVIOR_ID,
            C_DEP_JOB_REWARD,
            C_DEP_SWITCH_CHECK_COST,
            C_DEP_BASE_PROOF_CHECK_COST,
            C_DEP_VALID_MIGRATION,
            C_DEP_CATALOG,
        ],
        df,
    );

    // SwitchArm
    let pat = ty_patch(a);
    let op_pat = ty_option(a, pat);
    let arm = ty_switch_arm(a);
    let t_abs_arm = a.ty_fun(op_pat, arm);
    let t_rep_arm = a.ty_fun(arm, op_pat);
    let t_inst_now = a.ty_fun(pat, arm);
    let t_f_inst = a.ty_fun(pat, tv0);
    let t_arm_case = ty_fun_many(a, &[arm, t_f_inst, tv0], tv0);
    a.consts.entry(C_ABS_SWITCH_ARM).or_insert(ConstSig { ty_arity: 0, ty: t_abs_arm });
    a.consts.entry(C_REP_SWITCH_ARM).or_insert(ConstSig { ty_arity: 0, ty: t_rep_arm });
    a.consts.entry(C_ARM_INSTALL_NOW).or_insert(ConstSig { ty_arity: 0, ty: t_inst_now });
    a.consts.entry(C_ARM_CONTINUE_CURRENT).or_insert(ConstSig { ty_arity: 0, ty: arm });
    a.consts.entry(C_ARM_CASE).or_insert(ConstSig { ty_arity: 1, ty: t_arm_case });

    // SwitchDecision
    let dec = ty_switch_decision(a);
    let t_abs_dec = a.ty_fun(b, dec);
    let t_rep_dec = a.ty_fun(dec, b);
    a.consts.entry(C_ABS_SWITCH_DECISION).or_insert(ConstSig { ty_arity: 0, ty: t_abs_dec });
    a.consts.entry(C_REP_SWITCH_DECISION).or_insert(ConstSig { ty_arity: 0, ty: t_rep_dec });
    a.consts.entry(C_DEC_ACCEPT).or_insert(ConstSig { ty_arity: 0, ty: dec });
    a.consts.entry(C_DEC_REJECT).or_insert(ConstSig { ty_arity: 0, ty: dec });

    // SwitchCert
    let cf = ty_cert_fields(a);
    reg_rec(
        a,
        TY_SWITCH_CERT,
        C_ABS_SWITCH_CERT,
        C_REP_SWITCH_CERT,
        C_MK_SWITCH_CERT,
        &[
            C_CERT_EXPECTED_SNAPSHOT_ID,
            C_CERT_EXPECTED_CURSOR,
            C_CERT_EXPECTED_HORIZON,
            C_CERT_PATCH_HASH,
            C_CERT_MIGRATION_VERIFIED,
            C_CERT_PROVEN_INSTALL_LB,
            C_CERT_PROVEN_CONTINUE_UB,
            C_CERT_DIGEST,
        ],
        cf,
    );

    // Core 22 defs + helper + NAT_TO_SW
    let dep = ty_deployment(a);
    let snap = ty_snapshot(a);
    let cert = ty_switch_cert(a);
    let st = ty_rollout_state(a);
    let rfn = ty_rollout_fn(a);
    let t_n_swn = a.ty_fun(n, sw_n);
    a.consts.entry(C_NAT_TO_SW).or_insert(ConstSig { ty_arity: 0, ty: t_n_swn });

    let t_mix_nat = ty_fun_many(a, &[n, n], n);
    let t_mix_list = ty_fun_many(a, &[n, ln], n);
    let t_hw = a.ty_fun(w, n);
    let t_hp = a.ty_fun(pol, n);
    let t_sid = a.ty_fun(snap, n);
    let t_ph = a.ty_fun(pat, n);
    let t_ccd = ty_fun_many(a, &[dep, snap, pat, b, n, n], n);
    let t_eff = a.ty_fun(dep, n);
    let t_pac = a.ty_fun(pat, n);
    let t_pwf = a.ty_fun(pol, b);
    let t_smb = ty_fun_many(a, &[dep, snap, pat], b);
    let t_spb = ty_fun_many(a, &[dep, w, pat], b);
    let t_fj = ty_fun_many(a, &[dep, w, n], n);
    let t_aps = ty_fun_many(a, &[w, pol, n, pat], st);
    let t_apsnap = ty_fun_many(a, &[dep, snap, pat], snap);
    let t_ers = ty_fun_many(a, &[dep, rfn], rfn);
    let t_erf = ty_fun_many(a, &[dep, n], rfn);
    let t_er = a.ty_fun(dep, rfn);
    let t_rv = ty_fun_many(a, &[dep, snap, arm], n);
    let t_auth = ty_fun_many(a, &[dep, snap, pat], b);
    let t_cs = ty_fun_many(a, &[dep, snap, pat, cert], dec);
    let t_msc = ty_fun_many(a, &[dep, snap, pat, b, n, n], cert);

    for &(cid, ty) in &[
        (C_MIX_NAT, t_mix_nat),
        (C_MIX_LIST, t_mix_list),
        (C_HASH_WORKER, t_hw),
        (C_HASH_POLICY, t_hp),
        (C_SNAPSHOT_ID, t_sid),
        (C_PATCH_HASH, t_ph),
        (C_COMPUTE_CERT_DIGEST, t_ccd),
        (C_EFF_SWITCH_CHECK_COST, t_eff),
        (C_PATCH_APPLY_COST, t_pac),
        (C_POLICY_WELL_FORMED, t_pwf),
        (C_POLICY_WELL_FORMED_BOOL, t_pwf),
        (C_SAFE_MIGRATION_AND_BEHAVIOR, t_smb),
        (C_SAFE_PATCH_BOOL, t_spb),
        (C_FROZEN_JOBS, t_fj),
        (C_APPLY_PATCH_STATE, t_aps),
        (C_APPLY_PATCH_SNAPSHOT, t_apsnap),
        (C_EVAL_ROLLOUT_STEP, t_ers),
        (C_EVAL_ROLLOUT_FUEL, t_erf),
        (C_EVAL_ROLLOUT, t_er),
        (C_ROLLOUT_VALUE, t_rv),
        (C_AUTHORIZE, t_auth),
        (C_CHECK_SWITCH, t_cs),
        (C_MK_SWITCH_CERT_FN, t_msc),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // WrongBaselineExample & SelfModificationAndNegativeExamples constants
    let t_n_snap = a.ty_fun(n, snap);
    for &(cid, ty) in &[
        (C_WB_INCUMBENT_WORKER, w),
        (C_WB_WORKER_A, w),
        (C_WB_WORKER_B, w),
        (C_WB_HALT_POLICY, pol),
        (C_WB_PENDING_B_POLICY, pol),
        (C_WB_PATCH_A, pat),
        (C_WB_PATCH_B, pat),
        (C_WB_DEPLOYMENT, dep),
        (C_WB_SNAPSHOT, t_n_snap),
        (C_SM_BASE_WORKER, w),
        (C_SM_SLOW_WORKER, w),
        (C_SM_UNSAFE_WORKER, w),
        (C_SM_FAST_WORKER, w),
        (C_SM_FAST_MIGRATED_WORKER, w),
        (C_SM_HALT_POLICY, pol),
        (C_SM_FLAT_LEVIN_POLICY, pol),
        (C_SM_ADAPTIVE_LEVIN_POLICY, pol),
        (C_SM_SLOW_PATCH, pat),
        (C_SM_UNSAFE_PATCH, pat),
        (C_SM_FAST_WORKER_PATCH, pat),
        (C_SM_SELF_UPGRADE_PATCH, pat),
        (C_SM_BAD_MIGRATION_PATCH, pat),
        (C_SM_DEPLOYMENT, dep),
        (C_SM_SNAPSHOT, snap),
        (C_SM_VALID_CERT, cert),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }
}

// Concise term builders for GodelSwitch constants
fn mk_c0(a: &mut HolArena, cid: u32, args: &[TermId]) -> TermId {
    let c = a.mk_const0(cid);
    mk_app_many(a, c, args)
}

fn mk_pk_case(a: &mut HolArena, res_ty: TypeId, pk: TermId, f_wu: TermId, f_psu: TermId) -> TermId {
    let c = a.mk_const(C_PK_CASE, vec![res_ty]);
    mk_app3(a, c, pk, f_wu, f_psu)
}

fn mk_arm_case(
    a: &mut HolArena,
    res_ty: TypeId,
    arm: TermId,
    f_inst: TermId,
    v_cont: TermId,
) -> TermId {
    let c = a.mk_const(C_ARM_CASE, vec![res_ty]);
    mk_app3(a, c, arm, f_inst, v_cont)
}

fn admit_thm_gs(
    core: &mut Core,
    build: impl FnOnce(&mut TheoryProof<'_>) -> Step,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_godel_switch_sigs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let _ = build(&mut tp);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

#[derive(Debug, Clone)]
pub struct RecordTypeHashes {
    pub bij: TypeBijectionHashes,
    pub rep_abs_eq: Hash,
    pub mk_def: Hash,
    pub mk_unfold: Hash,
    pub field_defs: Vec<Hash>,
    pub field_unfolds: Vec<Hash>,
    pub field_projs: Vec<Hash>,
}

#[allow(clippy::too_many_arguments)]
fn admit_record_type(
    core: &mut Core,
    l: &LogicHashes,
    ty_id: u32,
    abs_id: u32,
    rep_id: u32,
    mk_id: u32,
    field_ids: &[u32],
    build_field_tys: impl Fn(&mut HolArena) -> Vec<TypeId> + Copy,
) -> Result<RecordTypeHashes, CoreError> {
    let k = field_ids.len();
    assert!(k >= 2);
    let bij = admit_type_with_bijection(
        core,
        l,
        ty_id,
        0,
        abs_id,
        rep_id,
        register_godel_switch_sigs,
        |a| {
            let ftys = build_field_tys(a);
            let rep_ty = ty_tuple(a, &ftys);
            let ct = mk_c_true(a);
            let pred = a.mk_abs(rep_ty, ct);
            (pred, rep_ty)
        },
        |tp| {
            let ftys = build_field_tys(tp.arena_mut());
            let rep_ty = ty_tuple(tp.arena_mut(), &ftys);
            let ct = mk_c_true(tp.arena_mut());
            let pred = tp.arena_mut().mk_abs(rep_ty, ct);
            let sel = tp.arena_mut().mk_const(CONST_CHOICE, vec![rep_ty]);
            let wit = tp.arena_mut().mk_app(sel, pred);
            let b = tp.beta(pred, wit);
            let th_t = tp.truth(l);
            tp.eq_mp_rev(b, th_t)
        },
    )?;

    // rep_abs_eq: rep (abs r) = r
    let rep_abs_eq = admit_thm_gs(core, |tp| {
        let bt = tp.arena().ty_bool();
        let ftys = build_field_tys(tp.arena_mut());
        let rep_ty = ty_tuple(tp.arena_mut(), &ftys);
        let vr = tp.arena_mut().mk_fvar(0, rep_ty);
        let ct = mk_c_true(tp.arena_mut());
        let pred = tp.arena_mut().mk_abs(rep_ty, ct);
        let pr = tp.arena_mut().mk_app(pred, vr);
        let abs_c = tp.arena_mut().mk_const0(abs_id);
        let rep_c = tp.arena_mut().mk_const0(rep_id);
        let ar = tp.arena_mut().mk_app(abs_c, vr);
        let rar = tp.arena_mut().mk_app(rep_c, ar);
        let eq_r = tp.arena_mut().mk_eq_typed(rep_ty, rar, vr);
        let s = tp.arena_mut().mk_eq_typed(bt, pr, eq_r);
        let ra = tp.ref_thm_concl(bij.rep_abs, s);
        let b = tp.beta(pred, vr);
        let th_t = tp.truth(l);
        let th_pr = tp.eq_mp_rev(b, th_t);
        tp.eq_mp(ra, th_pr)
    })?;

    // Constructor mk_id = \f0 ... f_{k-1}. abs (tuple f0 ... f_{k-1})
    let mk_rhs = |a: &mut HolArena| -> TermId {
        let ftys = build_field_tys(a);
        let vars: Vec<(u32, TypeId)> = ftys
            .iter()
            .enumerate()
            .map(|(i, &t)| (i as u32, t))
            .collect();
        let fvs: Vec<TermId> = vars.iter().map(|&(i, t)| a.mk_fvar(i, t)).collect();
        let tup = mk_tuple(a, &ftys, &fvs);
        let abs_c = a.mk_const0(abs_id);
        let body = a.mk_app(abs_c, tup);
        mk_lam_many(a, &vars, body)
    };
    let mk_def = admit_or_reuse_def_const(core, mk_id, 0, register_godel_switch_sigs, mk_rhs)?;
    let mk_unfold = admit_unfold_eq(
        core,
        mk_id,
        0,
        mk_def,
        build_field_tys,
        register_godel_switch_sigs,
        mk_rhs,
    )?;

    let mut field_defs = Vec::with_capacity(k);
    let mut field_unfolds = Vec::with_capacity(k);
    let mut field_projs = Vec::with_capacity(k);

    for (idx, &fid) in field_ids.iter().enumerate() {
        let f_rhs = |a: &mut HolArena| -> TermId {
            let ftys = build_field_tys(a);
            let ty = a.ty_app(ty_id, vec![]);
            let vx = a.mk_fvar(0, ty);
            let rep_c = a.mk_const0(rep_id);
            let rx = a.mk_app(rep_c, vx);
            let body = mk_tuple_proj(a, &ftys, rx, idx);
            mk_lam(a, 0, ty, body)
        };
        let fdef = admit_or_reuse_def_const(core, fid, 0, register_godel_switch_sigs, f_rhs)?;
        let funf = admit_unfold_eq(
            core,
            fid,
            0,
            fdef,
            |a| vec![a.ty_app(ty_id, vec![])],
            register_godel_switch_sigs,
            f_rhs,
        )?;
        let fproj = admit_thm_gs(core, |tp| {
            let ftys = build_field_tys(tp.arena_mut());
            let ty = tp.arena_mut().ty_app(ty_id, vec![]);
            let rep_ty = ty_tuple(tp.arena_mut(), &ftys);
            let fvs: Vec<TermId> = ftys
                .iter()
                .enumerate()
                .map(|(i, &t)| tp.arena_mut().mk_fvar(i as u32, t))
                .collect();
            let mk_tm = mk_c0(tp.arena_mut(), mk_id, &fvs);
            let tup = mk_tuple(tp.arena_mut(), &ftys, &fvs);
            let abs_c = tp.arena_mut().mk_const0(abs_id);
            let rep_c = tp.arena_mut().mk_const0(rep_id);
            let abs_tup = tp.arena_mut().mk_app(abs_c, tup);

            // Step 1: fid (mk f0 ... fk) = proj_idx (rep (mk f0 ... fk))
            let vx = tp.arena_mut().mk_fvar(0, ty);
            let rx = tp.arena_mut().mk_app(rep_c, vx);
            let fid_vx = mk_c0(tp.arena_mut(), fid, &[vx]);
            let proj_rx = mk_tuple_proj(tp.arena_mut(), &ftys, rx, idx);
            let s_fu = tp.arena_mut().mk_eq_typed(ftys[idx], fid_vx, proj_rx);
            let r_fu = tp.ref_thm_concl(funf, s_fu);
            let t1 = tp.inst_term(r_fu, vec![(0, ty, mk_tm)]);

            // Step 2: rep (mk f0 ... fk) = tup
            let s_mku = tp.arena_mut().mk_eq_typed(ty, mk_tm, abs_tup);
            let mku = tp.ref_thm_concl(mk_unfold, s_mku);
            let rep_mk = tp.app_eq(rep_c, mku);
            let vr = tp.arena_mut().mk_fvar(0, rep_ty);
            let ar = tp.arena_mut().mk_app(abs_c, vr);
            let rar = tp.arena_mut().mk_app(rep_c, ar);
            let s_ra = tp.arena_mut().mk_eq_typed(rep_ty, rar, vr);
            let r_ra = tp.ref_thm_concl(rep_abs_eq, s_ra);
            let ra_tup = tp.inst_term(r_ra, vec![(0, rep_ty, tup)]);
            let mut cur_eq = tp.trans(rep_mk, ra_tup); // rep(mk ...) = tup

            // Step 3: peel `idx` SND projections and optional final FST
            let mut cur_tup = tup;
            for i in 0..idx {
                let rest_ty = ty_tuple(tp.arena_mut(), &ftys[i + 1..]);
                let snd_c = tp.arena_mut().mk_const(C_SND, vec![ftys[i], rest_ty]);
                let step_a = tp.app_eq(snd_c, cur_eq);
                let tail_tup = mk_tuple(tp.arena_mut(), &ftys[i + 1..], &fvs[i + 1..]);
                let step_b = tp.snd_pair_step(l, ftys[i], rest_ty, fvs[i], tail_tup);
                cur_eq = tp.trans(step_a, step_b);
                cur_tup = tail_tup;
            }
            let _ = cur_tup;
            let final_proj = if idx + 1 == k {
                cur_eq
            } else {
                let rest_ty = ty_tuple(tp.arena_mut(), &ftys[idx + 1..]);
                let fst_c = tp.arena_mut().mk_const(C_FST, vec![ftys[idx], rest_ty]);
                let step_a = tp.app_eq(fst_c, cur_eq);
                let tail_tup = mk_tuple(tp.arena_mut(), &ftys[idx + 1..], &fvs[idx + 1..]);
                let step_b = tp.fst_pair_step(l, ftys[idx], rest_ty, fvs[idx], tail_tup);
                tp.trans(step_a, step_b)
            };
            tp.trans(t1, final_proj)
        })?;
        field_defs.push(fdef);
        field_unfolds.push(funf);
        field_projs.push(fproj);
    }

    Ok(RecordTypeHashes {
        bij,
        rep_abs_eq,
        mk_def,
        mk_unfold,
        field_defs,
        field_unfolds,
        field_projs,
    })
}

fn ref_rec_proj(
    tp: &mut TheoryProof<'_>,
    rec: &RecordTypeHashes,
    mk_id: u32,
    field_id: u32,
    field_idx: usize,
    field_tys: &[TypeId],
    field_vals: &[TermId],
) -> Step {
    let fvs: Vec<TermId> = field_tys
        .iter()
        .enumerate()
        .map(|(i, &t)| tp.arena_mut().mk_fvar(i as u32, t))
        .collect();
    let mk_tm = mk_c0(tp.arena_mut(), mk_id, &fvs);
    let lhs = mk_c0(tp.arena_mut(), field_id, &[mk_tm]);
    let s = tp.arena_mut().mk_eq_typed(field_tys[field_idx], lhs, fvs[field_idx]);
    let r = tp.ref_thm_concl(rec.field_projs[field_idx], s);
    let insts: Vec<(u32, TypeId, TermId)> = field_tys
        .iter()
        .enumerate()
        .map(|(i, &t)| (i as u32, t, field_vals[i]))
        .collect();
    tp.inst_term(r, insts)
}

#[derive(Debug, Clone)]
pub struct GodelSwitchModelHashes {
    pub na: NatArithHashes,
    pub worker: RecordTypeHashes,
    pub policy: RecordTypeHashes,

    // PatchKind
    pub is_pk_rep_def: Hash,
    pub is_pk_rep_unfold: Hash,
    pub pk_bij: TypeBijectionHashes,
    pub pk_wu_def: Hash,
    pub pk_wu_unfold: Hash,
    pub pk_psu_def: Hash,
    pub pk_psu_unfold: Hash,
    pub pk_case_def: Hash,
    pub pk_case_unfold: Hash,
    pub pk_case_wu: Hash,
    pub pk_case_psu: Hash,
    pub pk_cases: Hash,

    pub patch: RecordTypeHashes,
    pub snapshot: RecordTypeHashes,
    pub deployment: RecordTypeHashes,

    // SwitchArm
    pub arm_bij: TypeBijectionHashes,
    pub arm_rep_abs_eq: Hash,
    pub arm_install_def: Hash,
    pub arm_install_unfold: Hash,
    pub arm_continue_def: Hash,
    pub arm_case_def: Hash,
    pub arm_case_unfold: Hash,
    pub arm_case_install: Hash,
    pub arm_case_continue: Hash,
    pub arm_cases: Hash,

    // SwitchDecision
    pub dec_bij: TypeBijectionHashes,
    pub dec_rep_abs_eq: Hash,
    pub dec_accept_def: Hash,
    pub dec_reject_def: Hash,
    pub dec_accept_neq_reject: Hash,
    pub dec_cases: Hash,

    pub cert: RecordTypeHashes,

    // 22 core definitions (+ eval_rollout_step helper)
    pub mix_nat_def: Hash,
    pub mix_nat_unfold: Hash,
    pub mix_list_def: Hash,
    pub mix_list_unfold: Hash,
    pub mix_list_nil: Hash,
    pub mix_list_cons: Hash,
    pub mix_nat_lt: Hash,
    pub mix_list_lt: Hash,
    pub mix_nat_inj_x: Hash,
    pub mix_nat_inj_acc: Hash,
    pub mix_list_inj_acc: Hash,

    pub hash_worker_def: Hash,
    pub hash_worker_unfold: Hash,
    pub hash_policy_def: Hash,
    pub hash_policy_unfold: Hash,
    pub snapshot_id_def: Hash,
    pub snapshot_id_unfold: Hash,
    pub patch_hash_def: Hash,
    pub patch_hash_unfold: Hash,
    pub compute_cert_digest_def: Hash,
    pub compute_cert_digest_unfold: Hash,
    pub eff_switch_check_cost_def: Hash,
    pub eff_switch_check_cost_unfold: Hash,
    pub patch_apply_cost_def: Hash,
    pub patch_apply_cost_unfold: Hash,
    pub policy_well_formed_def: Hash,
    pub policy_well_formed_unfold: Hash,
    pub policy_well_formed_bool_def: Hash,
    pub policy_well_formed_bool_unfold: Hash,
    pub safe_migration_def: Hash,
    pub safe_migration_unfold: Hash,
    pub safe_patch_bool_def: Hash,
    pub safe_patch_bool_unfold: Hash,
    pub frozen_jobs_def: Hash,
    pub frozen_jobs_unfold: Hash,
    pub apply_patch_state_def: Hash,
    pub apply_patch_state_unfold: Hash,
    pub apply_patch_snapshot_def: Hash,
    pub apply_patch_snapshot_unfold: Hash,
    pub eval_rollout_step_def: Hash,
    pub eval_rollout_step_unfold: Hash,
    pub eval_rollout_fuel_def: Hash,
    pub eval_rollout_fuel_unfold: Hash,
    pub eval_rollout_fuel_zero: Hash,
    pub eval_rollout_fuel_suc: Hash,
    pub eval_rollout_def: Hash,
    pub eval_rollout_unfold_def: Hash,
    pub rollout_value_def: Hash,
    pub rollout_value_unfold: Hash,
    pub authorize_def: Hash,
    pub authorize_unfold: Hash,
    pub check_switch_def: Hash,
    pub check_switch_unfold: Hash,
    pub mk_switch_cert_fn_def: Hash,
    pub mk_switch_cert_fn_unfold: Hash,
}

fn mk_default_term(a: &mut HolArena, ty: TypeId) -> TermId {
    let ct = mk_c_true(a);
    let pred = a.mk_abs(ty, ct);
    let sel = a.mk_const(CONST_CHOICE, vec![ty]);
    a.mk_app(sel, pred)
}

fn mk_eval_rollout_step_body(
    a: &mut HolArena,
    vd: TermId,
    vrec: TermId,
    vw: TermId,
    vpol: TermId,
    vcur: TermId,
    vfuel: TermId,
) -> TermId {
    let n = ty_nat(a);
    let w = ty_worker(a);
    let pol = ty_search_policy(a);
    let pat = ty_patch(a);
    let op_pat = ty_option(a, pat);
    let st_ty = ty_rollout_state(a);
    let pol_n_ty = ty_pair(a, pol, n);

    let frozen_fuel = mk_c0(a, C_FROZEN_JOBS, &[vd, vw, vfuel]);
    let cap = mk_c0(a, C_POLICY_SEARCH_BUDGET_CAP, &[vpol]);
    let c_lt_cap = mk_nat_lt(a, vcur, cap);
    let ord = mk_c0(a, C_POLICY_ORDER, &[vpol]);
    let nth_ord = mk_list_nth(a, n, ord, vcur);

    // Inner lambda over candId (fvar 10 : Nat)
    let vcand = a.mk_fvar(10, n);
    let one = mk_nat_numeral(a, 1);
    let scost = mk_c0(a, C_POLICY_STEP_COST, &[vpol]);
    let probe_cost = mk_nat_max(a, one, scost);
    let probe_le = mk_nat_le(a, probe_cost, vfuel);
    let rem1 = mk_nat_sub(a, vfuel, probe_cost);
    let cat_fn = mk_c0(a, C_DEP_CATALOG, &[vd]);
    let cat_cand = a.mk_app(cat_fn, vcand);
    let next_cur = mk_nat_add(a, vcur, one);
    let rec_none = mk_app_many(a, vrec, &[vw, vpol, next_cur, rem1]);
    let frozen_rem1 = mk_c0(a, C_FROZEN_JOBS, &[vd, vw, rem1]);

    // Inner lambda over q (fvar 11 : Patch)
    let vq = a.mk_fvar(11, pat);
    let chk_cost = mk_c0(a, C_EFF_SWITCH_CHECK_COST, &[vd]);
    let chk_le = mk_nat_le(a, chk_cost, rem1);
    let rem2 = mk_nat_sub(a, rem1, chk_cost);
    let cont_val = mk_app_many(a, vrec, &[vw, vpol, next_cur, rem2]);
    let app_cost = mk_c0(a, C_PATCH_APPLY_COST, &[vq]);
    let safe_q = mk_c0(a, C_SAFE_PATCH_BOOL, &[vd, vw, vq]);
    let app_le = mk_nat_le(a, app_cost, rem2);
    let can_apply = mk_c_and(a, safe_q, app_le);
    let st = mk_c0(a, C_APPLY_PATCH_STATE, &[vw, vpol, next_cur, vq]);
    let st_w = mk_fst(a, w, pol_n_ty, st);
    let st_pn = mk_snd(a, w, pol_n_ty, st);
    let st_pol = mk_fst(a, pol, n, st_pn);
    let st_cur = mk_snd(a, pol, n, st_pn);
    let _ = st_ty;
    let rem3 = mk_nat_sub(a, rem2, app_cost);
    let inst_val = mk_app_many(a, vrec, &[st_w, st_pol, st_cur, rem3]);
    let inst_gt_cont = mk_nat_lt(a, cont_val, inst_val);
    let best_val = mk_c_cond(a, n, inst_gt_cont, inst_val, cont_val);
    let after_safe = mk_c_cond(a, n, can_apply, best_val, cont_val);
    let after_chk = mk_c_cond(a, n, chk_le, after_safe, frozen_rem1);
    let lam_q = mk_lam(a, 11, pat, after_chk);
    let _ = op_pat;
    let match_cat = mk_opt_case(a, pat, n, cat_cand, rec_none, lam_q);
    let after_probe = mk_c_cond(a, n, probe_le, match_cat, frozen_fuel);
    let lam_cand = mk_lam(a, 10, n, after_probe);
    let match_ord = mk_opt_case(a, n, n, nth_ord, frozen_fuel, lam_cand);
    mk_c_cond(a, n, c_lt_cap, match_ord, frozen_fuel)
}

pub fn admit_godel_switch_model(core: &mut Core) -> Result<GodelSwitchModelHashes, CoreError> {
    let na = admit_nat_arith(core)?;
    let l = na.nl.logic;

    // 1. Worker
    let worker = admit_record_type(
        core,
        &l,
        TY_WORKER,
        C_ABS_WORKER,
        C_REP_WORKER,
        C_MK_WORKER,
        &[
            C_WORKER_ID,
            C_WORKER_COST_PER_JOB,
            C_WORKER_STATE_SCHEMA,
            C_WORKER_BEHAVIOR_ID,
        ],
        ty_worker_fields,
    )?;

    // 2. SearchPolicy
    let policy = admit_record_type(
        core,
        &l,
        TY_SEARCH_POLICY,
        C_ABS_POLICY,
        C_REP_POLICY,
        C_MK_POLICY,
        &[
            C_POLICY_ID,
            C_POLICY_ORDER,
            C_POLICY_PRIOR_WEIGHTS,
            C_POLICY_STEP_COST,
            C_POLICY_SEARCH_BUDGET_CAP,
        ],
        ty_policy_fields,
    )?;

    // 3. PatchKind
    let mk_is_pk_rep_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let wu = ty_pk_wu_payload(a);
        let pol = ty_search_policy(a);
        let inner = ty_pair(a, wu, pol);
        let rep = ty_pair(a, b, inner);
        let ct = mk_c_true(a);
        let cf = mk_c_false(a);
        let def_wu = mk_default_term(a, wu);
        let def_pol = mk_default_term(a, pol);
        let vp = a.mk_fvar(0, rep);
        let tag = mk_fst(a, b, inner, vp);
        let body = mk_snd(a, b, inner, vp);
        let p_wu = mk_fst(a, wu, pol, body);
        let p_pol = mk_snd(a, wu, pol, body);
        let h_t = a.mk_eq_typed(b, tag, ct);
        let eq_dp = a.mk_eq_typed(pol, p_pol, def_pol);
        let c1 = mk_c_imp(a, h_t, eq_dp);
        let h_f = a.mk_eq_typed(b, tag, cf);
        let eq_dw = a.mk_eq_typed(wu, p_wu, def_wu);
        let c2 = mk_c_imp(a, h_f, eq_dw);
        let both = mk_c_and(a, c1, c2);
        mk_lam(a, 0, rep, both)
    };
    let is_pk_rep_def = admit_or_reuse_def_const(
        core,
        C_IS_PATCH_KIND_REP,
        0,
        register_godel_switch_sigs,
        mk_is_pk_rep_rhs,
    )?;
    let is_pk_rep_unfold = admit_unfold_eq(
        core,
        C_IS_PATCH_KIND_REP,
        0,
        is_pk_rep_def,
        |a| vec![ty_pk_rep(a)],
        register_godel_switch_sigs,
        mk_is_pk_rep_rhs,
    )?;

    let pk_bij = admit_type_with_bijection(
        core,
        &l,
        TY_PATCH_KIND,
        0,
        C_ABS_PATCH_KIND,
        C_REP_PATCH_KIND,
        register_godel_switch_sigs,
        |a| {
            let rep = ty_pk_rep(a);
            let p = a.mk_const0(C_IS_PATCH_KIND_REP);
            (p, rep)
        },
        |tp| {
            let b = tp.arena().ty_bool();
            let wu = ty_pk_wu_payload(tp.arena_mut());
            let pol = ty_search_policy(tp.arena_mut());
            let inner = ty_pair(tp.arena_mut(), wu, pol);
            let rep = ty_pair(tp.arena_mut(), b, inner);
            let ct = mk_c_true(tp.arena_mut());
            let cf = mk_c_false(tp.arena_mut());
            let def_wu = mk_default_term(tp.arena_mut(), wu);
            let def_pol = mk_default_term(tp.arena_mut(), pol);
            let ip = mk_pair(tp.arena_mut(), wu, pol, def_wu, def_pol);
            let wit = mk_pair(tp.arena_mut(), b, inner, ct, ip);
            let vp = tp.arena_mut().mk_fvar(0, rep);
            let tag = mk_fst(tp.arena_mut(), b, inner, vp);
            let body = mk_snd(tp.arena_mut(), b, inner, vp);
            let p_wu = mk_fst(tp.arena_mut(), wu, pol, body);
            let p_pol = mk_snd(tp.arena_mut(), wu, pol, body);
            let h_t = tp.arena_mut().mk_eq_typed(b, tag, ct);
            let eq_dp = tp.arena_mut().mk_eq_typed(pol, p_pol, def_pol);
            let c1 = mk_c_imp(tp.arena_mut(), h_t, eq_dp);
            let h_f = tp.arena_mut().mk_eq_typed(b, tag, cf);
            let eq_dw = tp.arena_mut().mk_eq_typed(wu, p_wu, def_wu);
            let c2 = mk_c_imp(tp.arena_mut(), h_f, eq_dw);
            let rhs = mk_c_and(tp.arena_mut(), c1, c2);
            let lhs = mk_c0(tp.arena_mut(), C_IS_PATCH_KIND_REP, &[vp]);
            let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
            let r = tp.ref_thm_concl(is_pk_rep_unfold, s);
            let iu = tp.inst_term(r, vec![(0, rep, wit)]);

            let snd_w = tp.snd_pair_step(&l, b, inner, ct, ip);
            let snd_inner_c = tp.arena_mut().mk_const(C_SND, vec![wu, pol]);
            let p_pol_1 = tp.app_eq(snd_inner_c, snd_w);
            let p_pol_2 = tp.snd_pair_step(&l, wu, pol, def_wu, def_pol);
            let p_pol_eq = tp.trans(p_pol_1, p_pol_2);
            let tag_w = mk_fst(tp.arena_mut(), b, inner, wit);
            let ht_w = tp.arena_mut().mk_eq_typed(b, tag_w, ct);
            let d1 = tp.disch(&l, ht_w, p_pol_eq);

            let fst_inner_c = tp.arena_mut().mk_const(C_FST, vec![wu, pol]);
            let p_wu_1 = tp.app_eq(fst_inner_c, snd_w);
            let p_wu_2 = tp.fst_pair_step(&l, wu, pol, def_wu, def_pol);
            let p_wu_eq = tp.trans(p_wu_1, p_wu_2);
            let hf_w = tp.arena_mut().mk_eq_typed(b, tag_w, cf);
            let d2 = tp.disch(&l, hf_w, p_wu_eq);
            let both = tp.conj(&l, d1, d2);
            tp.eq_mp_rev(iu, both)
        },
    )?;

    let mk_pk_wu_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let w = ty_worker(a);
        let n = ty_nat(a);
        let pol = ty_search_policy(a);
        let op = ty_option(a, pol);
        let wu_ty = ty_pk_wu_payload(a);
        let inner = ty_pair(a, wu_ty, pol);
        let ct = mk_c_true(a);
        let def_pol = mk_default_term(a, pol);
        let vw = a.mk_fvar(0, w);
        let vm = a.mk_fvar(1, n);
        let vnp = a.mk_fvar(2, op);
        let payload = mk_tuple(a, &[w, n, op], &[vw, vm, vnp]);
        let ip = mk_pair(a, wu_ty, pol, payload, def_pol);
        let rep = mk_pair(a, b, inner, ct, ip);
        let abs = mk_c0(a, C_ABS_PATCH_KIND, &[rep]);
        mk_lam_many(a, &[(0, w), (1, n), (2, op)], abs)
    };
    let pk_wu_def = admit_or_reuse_def_const(
        core,
        C_PK_WORKER_UPGRADE,
        0,
        register_godel_switch_sigs,
        mk_pk_wu_rhs,
    )?;
    let pk_wu_unfold = admit_unfold_eq(
        core,
        C_PK_WORKER_UPGRADE,
        0,
        pk_wu_def,
        |a| {
            let pol = ty_search_policy(a);
            vec![ty_worker(a), ty_nat(a), ty_option(a, pol)]
        },
        register_godel_switch_sigs,
        mk_pk_wu_rhs,
    )?;

    let mk_pk_psu_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let pol = ty_search_policy(a);
        let wu_ty = ty_pk_wu_payload(a);
        let inner = ty_pair(a, wu_ty, pol);
        let cf = mk_c_false(a);
        let def_wu = mk_default_term(a, wu_ty);
        let vpol = a.mk_fvar(0, pol);
        let ip = mk_pair(a, wu_ty, pol, def_wu, vpol);
        let rep = mk_pair(a, b, inner, cf, ip);
        let abs = mk_c0(a, C_ABS_PATCH_KIND, &[rep]);
        mk_lam(a, 0, pol, abs)
    };
    let pk_psu_def = admit_or_reuse_def_const(
        core,
        C_PK_POLICY_SELF_UPGRADE,
        0,
        register_godel_switch_sigs,
        mk_pk_psu_rhs,
    )?;
    let pk_psu_unfold = admit_unfold_eq(
        core,
        C_PK_POLICY_SELF_UPGRADE,
        0,
        pk_psu_def,
        |a| vec![ty_search_policy(a)],
        register_godel_switch_sigs,
        mk_pk_psu_rhs,
    )?;

    let mk_pk_case_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let w = ty_worker(a);
        let n = ty_nat(a);
        let pol = ty_search_policy(a);
        let op = ty_option(a, pol);
        let pk = ty_patch_kind(a);
        let wu_ty = ty_pk_wu_payload(a);
        let inner = ty_pair(a, wu_ty, pol);
        let f_wu_ty = ty_fun_many(a, &[w, n, op], tv0);
        let f_psu_ty = a.ty_fun(pol, tv0);
        let vpk = a.mk_fvar(0, pk);
        let vfw = a.mk_fvar(1, f_wu_ty);
        let vfp = a.mk_fvar(2, f_psu_ty);
        let rpk = mk_c0(a, C_REP_PATCH_KIND, &[vpk]);
        let tag = mk_fst(a, b, inner, rpk);
        let body = mk_snd(a, b, inner, rpk);
        let p_wu = mk_fst(a, wu_ty, pol, body);
        let p_pol = mk_snd(a, wu_ty, pol, body);
        let fw_w = mk_tuple_proj(a, &[w, n, op], p_wu, 0);
        let fw_m = mk_tuple_proj(a, &[w, n, op], p_wu, 1);
        let fw_np = mk_tuple_proj(a, &[w, n, op], p_wu, 2);
        let br_wu = mk_app3(a, vfw, fw_w, fw_m, fw_np);
        let br_psu = a.mk_app(vfp, p_pol);
        let cond = mk_c_cond(a, tv0, tag, br_wu, br_psu);
        mk_lam_many(a, &[(0, pk), (1, f_wu_ty), (2, f_psu_ty)], cond)
    };
    let pk_case_def = admit_or_reuse_def_const(
        core,
        C_PK_CASE,
        1,
        register_godel_switch_sigs,
        mk_pk_case_rhs,
    )?;
    let pk_case_unfold = admit_unfold_eq(
        core,
        C_PK_CASE,
        1,
        pk_case_def,
        |a| {
            let tv0 = a.ty_var(0);
            let w = ty_worker(a);
            let n = ty_nat(a);
            let pol = ty_search_policy(a);
            let op = ty_option(a, pol);
            vec![
                ty_patch_kind(a),
                ty_fun_many(a, &[w, n, op], tv0),
                a.ty_fun(pol, tv0),
            ]
        },
        register_godel_switch_sigs,
        mk_pk_case_rhs,
    )?;

    let ref_is_pk_unf = |tp: &mut TheoryProof<'_>, r_tm: TermId| -> Step {
        let b = tp.arena().ty_bool();
        let wu = ty_pk_wu_payload(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let inner = ty_pair(tp.arena_mut(), wu, pol);
        let rep = ty_pair(tp.arena_mut(), b, inner);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let def_wu = mk_default_term(tp.arena_mut(), wu);
        let def_pol = mk_default_term(tp.arena_mut(), pol);
        let vp = tp.arena_mut().mk_fvar(0, rep);
        let tag = mk_fst(tp.arena_mut(), b, inner, vp);
        let body = mk_snd(tp.arena_mut(), b, inner, vp);
        let p_wu = mk_fst(tp.arena_mut(), wu, pol, body);
        let p_pol = mk_snd(tp.arena_mut(), wu, pol, body);
        let h_t = tp.arena_mut().mk_eq_typed(b, tag, ct);
        let eq_dp = tp.arena_mut().mk_eq_typed(pol, p_pol, def_pol);
        let c1 = mk_c_imp(tp.arena_mut(), h_t, eq_dp);
        let h_f = tp.arena_mut().mk_eq_typed(b, tag, cf);
        let eq_dw = tp.arena_mut().mk_eq_typed(wu, p_wu, def_wu);
        let c2 = mk_c_imp(tp.arena_mut(), h_f, eq_dw);
        let rhs = mk_c_and(tp.arena_mut(), c1, c2);
        let lhs = mk_c0(tp.arena_mut(), C_IS_PATCH_KIND_REP, &[vp]);
        let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = tp.ref_thm_concl(is_pk_rep_unfold, s);
        tp.inst_term(r, vec![(0, rep, r_tm)])
    };

    let ref_pk_rep_abs = |tp: &mut TheoryProof<'_>, r_tm: TermId| -> Step {
        let b = tp.arena().ty_bool();
        let rep = ty_pk_rep(tp.arena_mut());
        let vr = tp.arena_mut().mk_fvar(0, rep);
        let is_vr = mk_c0(tp.arena_mut(), C_IS_PATCH_KIND_REP, &[vr]);
        let ar = mk_c0(tp.arena_mut(), C_ABS_PATCH_KIND, &[vr]);
        let rar = mk_c0(tp.arena_mut(), C_REP_PATCH_KIND, &[ar]);
        let eq = tp.arena_mut().mk_eq_typed(rep, rar, vr);
        let s = tp.arena_mut().mk_eq_typed(b, is_vr, eq);
        let r = tp.ref_thm_concl(pk_bij.rep_abs, s);
        tp.inst_term(r, vec![(0, rep, r_tm)])
    };

    let pk_case_wu = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let tv0 = tp.arena_mut().ty_var(0);
        let w = ty_worker(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let op = ty_option(tp.arena_mut(), pol);
        let pk = ty_patch_kind(tp.arena_mut());
        let wu_ty = ty_pk_wu_payload(tp.arena_mut());
        let inner = ty_pair(tp.arena_mut(), wu_ty, pol);
        let rep_ty = ty_pair(tp.arena_mut(), b, inner);
        let f_wu_ty = ty_fun_many(tp.arena_mut(), &[w, n, op], tv0);
        let f_psu_ty = tp.arena_mut().ty_fun(pol, tv0);
        let vw = tp.arena_mut().mk_fvar(0, w);
        let vm = tp.arena_mut().mk_fvar(1, n);
        let vnp = tp.arena_mut().mk_fvar(2, op);
        let vfw = tp.arena_mut().mk_fvar(3, f_wu_ty);
        let vfp = tp.arena_mut().mk_fvar(4, f_psu_ty);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let def_pol = mk_default_term(tp.arena_mut(), pol);
        let def_wu = mk_default_term(tp.arena_mut(), wu_ty);
        let payload = mk_tuple(tp.arena_mut(), &[w, n, op], &[vw, vm, vnp]);
        let ip = mk_pair(tp.arena_mut(), wu_ty, pol, payload, def_pol);
        let r_pair = mk_pair(tp.arena_mut(), b, inner, ct, ip);
        let wu_tm = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[vw, vm, vnp]);

        // Unfold pk_case
        let pc_u = {
            let vpk = tp.arena_mut().mk_fvar(0, pk);
            let zfw = tp.arena_mut().mk_fvar(1, f_wu_ty);
            let zfp = tp.arena_mut().mk_fvar(2, f_psu_ty);
            let rpk = mk_c0(tp.arena_mut(), C_REP_PATCH_KIND, &[vpk]);
            let tag = mk_fst(tp.arena_mut(), b, inner, rpk);
            let body = mk_snd(tp.arena_mut(), b, inner, rpk);
            let p_wu = mk_fst(tp.arena_mut(), wu_ty, pol, body);
            let p_pol = mk_snd(tp.arena_mut(), wu_ty, pol, body);
            let fw_w = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 0);
            let fw_m = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 1);
            let fw_np = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 2);
            let br_wu = mk_app3(tp.arena_mut(), zfw, fw_w, fw_m, fw_np);
            let br_psu = tp.arena_mut().mk_app(zfp, p_pol);
            let rhs = mk_c_cond(tp.arena_mut(), tv0, tag, br_wu, br_psu);
            let lhs = mk_pk_case(tp.arena_mut(), tv0, vpk, zfw, zfp);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
            let r = tp.ref_thm_concl(pk_case_unfold, s);
            tp.inst_term(r, vec![(0, pk, wu_tm), (1, f_wu_ty, vfw), (2, f_psu_ty, vfp)])
        };
        // rep (wu_tm) = r_pair
        let rep_wu = {
            let abs_r = mk_c0(tp.arena_mut(), C_ABS_PATCH_KIND, &[r_pair]);
            let s_wu = tp.arena_mut().mk_eq_typed(pk, wu_tm, abs_r);
            let r_wu = tp.ref_thm_concl(pk_wu_unfold, s_wu);
            let rep_c = tp.arena_mut().mk_const0(C_REP_PATCH_KIND);
            let t1 = tp.app_eq(rep_c, r_wu);

            let iu = ref_is_pk_unf(tp, r_pair);
            let tag_r = mk_fst(tp.arena_mut(), b, inner, r_pair);
            let body_r = mk_snd(tp.arena_mut(), b, inner, r_pair);
            let p_wu_r = mk_fst(tp.arena_mut(), wu_ty, pol, body_r);
            let snd_r = tp.snd_pair_step(&l, b, inner, ct, ip);
            let snd_in_c = tp.arena_mut().mk_const(C_SND, vec![wu_ty, pol]);
            let p1 = tp.app_eq(snd_in_c, snd_r);
            let p2 = tp.snd_pair_step(&l, wu_ty, pol, payload, def_pol);
            let p_eq = tp.trans(p1, p2);
            let ht = tp.arena_mut().mk_eq_typed(b, tag_r, ct);
            let d1 = tp.disch(&l, ht, p_eq);

            let hf = tp.arena_mut().mk_eq_typed(b, tag_r, cf);
            let a_hf = tp.assume(hf);
            let ft = tp.fst_pair_step(&l, b, inner, ct, ip);
            let sft = tp.sym(ft);
            let t_eq_f = tp.trans(sft, a_hf);
            let th_t = tp.truth(&l);
            let th_f = tp.eq_mp(t_eq_f, th_t);
            let eq_dw = tp.arena_mut().mk_eq_typed(wu_ty, p_wu_r, def_wu);
            let th_dw = tp.false_elim(&l, th_f, eq_dw);
            let d2 = tp.disch(&l, hf, th_dw);
            let both = tp.conj(&l, d1, d2);
            let is_ok = tp.eq_mp_rev(iu, both);
            let ra = ref_pk_rep_abs(tp, r_pair);
            let t2 = tp.eq_mp(ra, is_ok);
            tp.trans(t1, t2)
        };
        let _ = rep_ty;
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, inner]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, inner]);
        let tag_eq1 = tp.app_eq(fst_c, rep_wu);
        let tag_eq2 = tp.fst_pair_step(&l, b, inner, ct, ip);
        let tag_eq = tp.trans(tag_eq1, tag_eq2);

        let body_eq1 = tp.app_eq(snd_c, rep_wu);
        let body_eq2 = tp.snd_pair_step(&l, b, inner, ct, ip);
        let body_eq = tp.trans(body_eq1, body_eq2);

        let fst_in_c = tp.arena_mut().mk_const(C_FST, vec![wu_ty, pol]);
        let wu_eq1 = tp.app_eq(fst_in_c, body_eq);
        let wu_eq2 = tp.fst_pair_step(&l, wu_ty, pol, payload, def_pol);
        let wu_eq = tp.trans(wu_eq1, wu_eq2);

        let n_op = ty_pair(tp.arena_mut(), n, op);
        let p_m_np = mk_pair(tp.arena_mut(), n, op, vm, vnp);
        let f_w_c = tp.arena_mut().mk_const(C_FST, vec![w, n_op]);
        let s_w_c = tp.arena_mut().mk_const(C_SND, vec![w, n_op]);
        let w_eq1 = tp.app_eq(f_w_c, wu_eq);
        let w_eq2 = tp.fst_pair_step(&l, w, n_op, vw, p_m_np);
        let w_eq = tp.trans(w_eq1, w_eq2);

        let mn_eq1 = tp.app_eq(s_w_c, wu_eq);
        let mn_eq2 = tp.snd_pair_step(&l, w, n_op, vw, p_m_np);
        let mn_eq = tp.trans(mn_eq1, mn_eq2);

        let f_n_c = tp.arena_mut().mk_const(C_FST, vec![n, op]);
        let s_n_c = tp.arena_mut().mk_const(C_SND, vec![n, op]);
        let m_eq1 = tp.app_eq(f_n_c, mn_eq);
        let m_eq2 = tp.fst_pair_step(&l, n, op, vm, vnp);
        let m_eq = tp.trans(m_eq1, m_eq2);
        let np_eq1 = tp.app_eq(s_n_c, mn_eq);
        let np_eq2 = tp.snd_pair_step(&l, n, op, vm, vnp);
        let np_eq = tp.trans(np_eq1, np_eq2);

        let br_eq = tp.app_many_eq(vfw, &[w_eq, m_eq, np_eq]);
        let rpk_wu = mk_c0(tp.arena_mut(), C_REP_PATCH_KIND, &[wu_tm]);
        let b_wu = mk_snd(tp.arena_mut(), b, inner, rpk_wu);
        let p_pol_wu = mk_snd(tp.arena_mut(), wu_ty, pol, b_wu);
        let br_psu_wu = tp.arena_mut().mk_app(vfp, p_pol_wu);
        let r_psu = tp.refl(br_psu_wu);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![tv0]);
        let cond_eq = tp.app_many_eq(cond_c, &[tag_eq, br_eq, r_psu]);
        let res = mk_app3(tp.arena_mut(), vfw, vw, vm, vnp);
        let ct_step = tp.cond_true_step(&l, tv0, res, br_psu_wu);
        tp.trans_chain(&[pc_u, cond_eq, ct_step])
    })?;

    let pk_case_psu = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let tv0 = tp.arena_mut().ty_var(0);
        let w = ty_worker(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let op = ty_option(tp.arena_mut(), pol);
        let pk = ty_patch_kind(tp.arena_mut());
        let wu_ty = ty_pk_wu_payload(tp.arena_mut());
        let inner = ty_pair(tp.arena_mut(), wu_ty, pol);
        let f_wu_ty = ty_fun_many(tp.arena_mut(), &[w, n, op], tv0);
        let f_psu_ty = tp.arena_mut().ty_fun(pol, tv0);
        let vpol = tp.arena_mut().mk_fvar(0, pol);
        let vfw = tp.arena_mut().mk_fvar(1, f_wu_ty);
        let vfp = tp.arena_mut().mk_fvar(2, f_psu_ty);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let def_wu = mk_default_term(tp.arena_mut(), wu_ty);
        let def_pol = mk_default_term(tp.arena_mut(), pol);
        let ip = mk_pair(tp.arena_mut(), wu_ty, pol, def_wu, vpol);
        let r_pair = mk_pair(tp.arena_mut(), b, inner, cf, ip);
        let psu_tm = mk_c0(tp.arena_mut(), C_PK_POLICY_SELF_UPGRADE, &[vpol]);

        let pc_u = {
            let vpk = tp.arena_mut().mk_fvar(0, pk);
            let zfw = tp.arena_mut().mk_fvar(1, f_wu_ty);
            let zfp = tp.arena_mut().mk_fvar(2, f_psu_ty);
            let rpk = mk_c0(tp.arena_mut(), C_REP_PATCH_KIND, &[vpk]);
            let tag = mk_fst(tp.arena_mut(), b, inner, rpk);
            let body = mk_snd(tp.arena_mut(), b, inner, rpk);
            let p_wu = mk_fst(tp.arena_mut(), wu_ty, pol, body);
            let p_pol = mk_snd(tp.arena_mut(), wu_ty, pol, body);
            let fw_w = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 0);
            let fw_m = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 1);
            let fw_np = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 2);
            let br_wu = mk_app3(tp.arena_mut(), zfw, fw_w, fw_m, fw_np);
            let br_psu = tp.arena_mut().mk_app(zfp, p_pol);
            let rhs = mk_c_cond(tp.arena_mut(), tv0, tag, br_wu, br_psu);
            let lhs = mk_pk_case(tp.arena_mut(), tv0, vpk, zfw, zfp);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
            let r = tp.ref_thm_concl(pk_case_unfold, s);
            tp.inst_term(r, vec![(0, pk, psu_tm), (1, f_wu_ty, vfw), (2, f_psu_ty, vfp)])
        };
        let rep_psu = {
            let abs_r = mk_c0(tp.arena_mut(), C_ABS_PATCH_KIND, &[r_pair]);
            let s_p = tp.arena_mut().mk_eq_typed(pk, psu_tm, abs_r);
            let r_p = tp.ref_thm_concl(pk_psu_unfold, s_p);
            let rep_c = tp.arena_mut().mk_const0(C_REP_PATCH_KIND);
            let t1 = tp.app_eq(rep_c, r_p);

            let iu = ref_is_pk_unf(tp, r_pair);
            let tag_r = mk_fst(tp.arena_mut(), b, inner, r_pair);
            let body_r = mk_snd(tp.arena_mut(), b, inner, r_pair);
            let p_pol_r = mk_snd(tp.arena_mut(), wu_ty, pol, body_r);
            let ht = tp.arena_mut().mk_eq_typed(b, tag_r, ct);
            let a_ht = tp.assume(ht);
            let ft = tp.fst_pair_step(&l, b, inner, cf, ip);
            let sft = tp.sym(ft);
            let f_eq_t = tp.trans(sft, a_ht);
            let t_eq_f = tp.sym(f_eq_t);
            let th_t = tp.truth(&l);
            let th_f = tp.eq_mp(t_eq_f, th_t);
            let eq_dp = tp.arena_mut().mk_eq_typed(pol, p_pol_r, def_pol);
            let th_dp = tp.false_elim(&l, th_f, eq_dp);
            let d1 = tp.disch(&l, ht, th_dp);

            let snd_r = tp.snd_pair_step(&l, b, inner, cf, ip);
            let fst_in_c = tp.arena_mut().mk_const(C_FST, vec![wu_ty, pol]);
            let p1 = tp.app_eq(fst_in_c, snd_r);
            let p2 = tp.fst_pair_step(&l, wu_ty, pol, def_wu, vpol);
            let p_eq = tp.trans(p1, p2);
            let hf = tp.arena_mut().mk_eq_typed(b, tag_r, cf);
            let d2 = tp.disch(&l, hf, p_eq);
            let both = tp.conj(&l, d1, d2);
            let is_ok = tp.eq_mp_rev(iu, both);
            let ra = ref_pk_rep_abs(tp, r_pair);
            let t2 = tp.eq_mp(ra, is_ok);
            tp.trans(t1, t2)
        };
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, inner]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, inner]);
        let tag_eq1 = tp.app_eq(fst_c, rep_psu);
        let tag_eq2 = tp.fst_pair_step(&l, b, inner, cf, ip);
        let tag_eq = tp.trans(tag_eq1, tag_eq2);

        let body_eq1 = tp.app_eq(snd_c, rep_psu);
        let body_eq2 = tp.snd_pair_step(&l, b, inner, cf, ip);
        let body_eq = tp.trans(body_eq1, body_eq2);

        let snd_in_c = tp.arena_mut().mk_const(C_SND, vec![wu_ty, pol]);
        let pol_eq1 = tp.app_eq(snd_in_c, body_eq);
        let pol_eq2 = tp.snd_pair_step(&l, wu_ty, pol, def_wu, vpol);
        let pol_eq = tp.trans(pol_eq1, pol_eq2);
        let br_psu_eq = tp.app_eq(vfp, pol_eq);

        let rpk = mk_c0(tp.arena_mut(), C_REP_PATCH_KIND, &[psu_tm]);
        let body = mk_snd(tp.arena_mut(), b, inner, rpk);
        let p_wu = mk_fst(tp.arena_mut(), wu_ty, pol, body);
        let fw_w = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 0);
        let fw_m = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 1);
        let fw_np = mk_tuple_proj(tp.arena_mut(), &[w, n, op], p_wu, 2);
        let br_wu = mk_app3(tp.arena_mut(), vfw, fw_w, fw_m, fw_np);
        let r_wu = tp.refl(br_wu);

        let cond_c = tp.arena_mut().mk_const(C_COND, vec![tv0]);
        let cond_eq = tp.app_many_eq(cond_c, &[tag_eq, r_wu, br_psu_eq]);
        let res = tp.arena_mut().mk_app(vfp, vpol);
        let cf_step = tp.cond_false_step(&l, tv0, br_wu, res);
        tp.trans_chain(&[pc_u, cond_eq, cf_step])
    })?;

    // pk_cases: (∃ w m np. pk = workerUpgrade w m np) ∨ (∃ pol. pk = policySelfUpgrade pol)
    let pk_cases = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let w = ty_worker(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let op = ty_option(tp.arena_mut(), pol);
        let pk = ty_patch_kind(tp.arena_mut());
        let wu_ty = ty_pk_wu_payload(tp.arena_mut());
        let inner = ty_pair(tp.arena_mut(), wu_ty, pol);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let def_wu = mk_default_term(tp.arena_mut(), wu_ty);
        let def_pol = mk_default_term(tp.arena_mut(), pol);

        let vpk = tp.arena_mut().mk_fvar(0, pk);
        let vw = tp.arena_mut().mk_fvar(1, w);
        let vm = tp.arena_mut().mk_fvar(2, n);
        let vnp = tp.arena_mut().mk_fvar(3, op);
        let vpol = tp.arena_mut().mk_fvar(4, pol);
        let wu_v = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[vw, vm, vnp]);
        let eq_wu = tp.arena_mut().mk_eq_typed(pk, vpk, wu_v);
        let ex_np = mk_c_exists(tp.arena_mut(), 3, op, eq_wu);
        let ex_m = mk_c_exists(tp.arena_mut(), 2, n, ex_np);
        let ex_wu = mk_c_exists(tp.arena_mut(), 1, w, ex_m);
        let psu_v = mk_c0(tp.arena_mut(), C_PK_POLICY_SELF_UPGRADE, &[vpol]);
        let eq_psu = tp.arena_mut().mk_eq_typed(pk, vpk, psu_v);
        let ex_psu = mk_c_exists(tp.arena_mut(), 4, pol, eq_psu);

        let abs_c = tp.arena_mut().mk_const0(C_ABS_PATCH_KIND);
        let rpk = mk_c0(tp.arena_mut(), C_REP_PATCH_KIND, &[vpk]);
        let tag = mk_fst(tp.arena_mut(), b, inner, rpk);
        let body = mk_snd(tp.arena_mut(), b, inner, rpk);
        let p_wu = mk_fst(tp.arena_mut(), wu_ty, pol, body);
        let p_pol = mk_snd(tp.arena_mut(), wu_ty, pol, body);

        let abs_rep = {
            let a_r = mk_c0(tp.arena_mut(), C_ABS_PATCH_KIND, &[rpk]);
            let s = tp.arena_mut().mk_eq_typed(pk, a_r, vpk);
            tp.ref_thm_concl(pk_bij.abs_rep, s)
        };
        let rep_prop = {
            let s = mk_c0(tp.arena_mut(), C_IS_PATCH_KIND_REP, &[rpk]);
            tp.ref_thm_concl(pk_bij.rep_prop, s)
        };
        let iu = ref_is_pk_unf(tp, rpk);
        let prop_both = tp.eq_mp(iu, rep_prop);
        let prop_t = tp.conj_l(&l, prop_both);
        let prop_f = tp.conj_r(&l, prop_both);
        let surj_rpk = tp.pair_surj_step(&l, b, inner, rpk);
        let surj_body = tp.pair_surj_step(&l, wu_ty, pol, body);

        let bc = {
            let vb = tp.arena_mut().mk_fvar(0, b);
            let e1 = tp.arena_mut().mk_eq_typed(b, vb, ct);
            let e2 = tp.arena_mut().mk_eq_typed(b, vb, cf);
            let s = mk_c_or(tp.arena_mut(), e1, e2);
            let r = tp.ref_thm_concl(l.bool_cases, s);
            tp.inst_term(r, vec![(0, b, tag)])
        };

        // Case tag = TRUE
        let tag_t = tp.arena_mut().mk_eq_typed(b, tag, ct);
        let case_t = {
            let a_t = tp.assume(tag_t);
            let pol_def = tp.mp(&l, prop_t, a_t); // p_pol = def_pol
            let n_op = ty_pair(tp.arena_mut(), n, op);
            let fw_w = mk_fst(tp.arena_mut(), w, n_op, p_wu);
            let fw_mn = mk_snd(tp.arena_mut(), w, n_op, p_wu);
            let fw_m = mk_fst(tp.arena_mut(), n, op, fw_mn);
            let fw_np = mk_snd(tp.arena_mut(), n, op, fw_mn);
            let surj_mn = tp.pair_surj_step(&l, n, op, fw_mn); // (fw_m, fw_np) = fw_mn
            let surj_wu = tp.pair_surj_step(&l, w, n_op, p_wu); // (fw_w, fw_mn) = p_wu
            let pair_w_c = tp.arena_mut().mk_const(C_PAIR, vec![w, n_op]);
            let r_fw_w = tp.refl(fw_w);
            let s_mn = tp.sym(surj_mn);
            let tup_eq_wu_1 = tp.app2_eq(pair_w_c, r_fw_w, s_mn);
            let s_wu = tp.sym(surj_wu);
            let p_wu_eq_tup = tp.trans(s_wu, tup_eq_wu_1); // p_wu = (fw_w, (fw_m, fw_np))

            let pair_in_c = tp.arena_mut().mk_const(C_PAIR, vec![wu_ty, pol]);
            let in_eq = tp.app2_eq(pair_in_c, p_wu_eq_tup, pol_def);
            let s_sb = tp.sym(surj_body);
            let body_eq = tp.trans(s_sb, in_eq);

            let pair_top_c = tp.arena_mut().mk_const(C_PAIR, vec![b, inner]);
            let top_eq = tp.app2_eq(pair_top_c, a_t, body_eq);
            let s_sr = tp.sym(surj_rpk);
            let rpk_eq = tp.trans(s_sr, top_eq);

            let abs_rpk_eq = tp.app_eq(abs_c, rpk_eq);
            let s_ar = tp.sym(abs_rep);
            let pk_eq_abs = tp.trans(s_ar, abs_rpk_eq);

            // workerUpgrade fw_w fw_m fw_np = abs(...)
            let wu_u = {
                let zw = tp.arena_mut().mk_fvar(0, w);
                let zm = tp.arena_mut().mk_fvar(1, n);
                let znp = tp.arena_mut().mk_fvar(2, op);
                let pl = mk_tuple(tp.arena_mut(), &[w, n, op], &[zw, zm, znp]);
                let ip = mk_pair(tp.arena_mut(), wu_ty, pol, pl, def_pol);
                let rp = mk_pair(tp.arena_mut(), b, inner, ct, ip);
                let rhs = mk_c0(tp.arena_mut(), C_ABS_PATCH_KIND, &[rp]);
                let lhs = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[zw, zm, znp]);
                let s = tp.arena_mut().mk_eq_typed(pk, lhs, rhs);
                let r = tp.ref_thm_concl(pk_wu_unfold, s);
                tp.inst_term(r, vec![(0, w, fw_w), (1, n, fw_m), (2, op, fw_np)])
            };
            let s_wu_u = tp.sym(wu_u);
            let pk_eq_wu = tp.trans(pk_eq_abs, s_wu_u);

            let p3 = {
                let b3 = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[fw_w, fw_m, vnp]);
                let e3 = tp.arena_mut().mk_eq_typed(pk, vpk, b3);
                mk_lam(tp.arena_mut(), 3, op, e3)
            };
            let ex3 = tp.exists_intro(&l, op, p3, fw_np, pk_eq_wu);
            let p2 = {
                let b2 = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[fw_w, vm, vnp]);
                let e2 = tp.arena_mut().mk_eq_typed(pk, vpk, b2);
                let x3 = mk_c_exists(tp.arena_mut(), 3, op, e2);
                mk_lam(tp.arena_mut(), 2, n, x3)
            };
            let ex2 = tp.exists_intro(&l, n, p2, fw_m, ex3);
            let p1 = mk_lam(tp.arena_mut(), 1, w, ex_m);
            let ex1 = tp.exists_intro(&l, w, p1, fw_w, ex2);
            let disj = tp.or_intro_l(&l, ex1, ex_psu);
            tp.disch(&l, tag_t, disj)
        };

        // Case tag = FALSE
        let tag_f = tp.arena_mut().mk_eq_typed(b, tag, cf);
        let case_f = {
            let a_f = tp.assume(tag_f);
            let wu_def = tp.mp(&l, prop_f, a_f);
            let pair_in_c = tp.arena_mut().mk_const(C_PAIR, vec![wu_ty, pol]);
            let r_ppol = tp.refl(p_pol);
            let in_eq = tp.app2_eq(pair_in_c, wu_def, r_ppol);
            let s_sb = tp.sym(surj_body);
            let body_eq = tp.trans(s_sb, in_eq);
            let pair_top_c = tp.arena_mut().mk_const(C_PAIR, vec![b, inner]);
            let top_eq = tp.app2_eq(pair_top_c, a_f, body_eq);
            let s_sr = tp.sym(surj_rpk);
            let rpk_eq = tp.trans(s_sr, top_eq);
            let abs_rpk_eq = tp.app_eq(abs_c, rpk_eq);
            let s_ar = tp.sym(abs_rep);
            let pk_eq_abs = tp.trans(s_ar, abs_rpk_eq);

            let psu_u = {
                let zp = tp.arena_mut().mk_fvar(0, pol);
                let ip = mk_pair(tp.arena_mut(), wu_ty, pol, def_wu, zp);
                let rp = mk_pair(tp.arena_mut(), b, inner, cf, ip);
                let rhs = mk_c0(tp.arena_mut(), C_ABS_PATCH_KIND, &[rp]);
                let lhs = mk_c0(tp.arena_mut(), C_PK_POLICY_SELF_UPGRADE, &[zp]);
                let s = tp.arena_mut().mk_eq_typed(pk, lhs, rhs);
                let r = tp.ref_thm_concl(pk_psu_unfold, s);
                tp.inst_term(r, vec![(0, pol, p_pol)])
            };
            let s_psu_u = tp.sym(psu_u);
            let pk_eq_psu = tp.trans(pk_eq_abs, s_psu_u);
            let p4 = mk_lam(tp.arena_mut(), 4, pol, eq_psu);
            let ex4 = tp.exists_intro(&l, pol, p4, p_pol, pk_eq_psu);
            let disj = tp.or_intro_r(&l, ex_wu, ex4);
            tp.disch(&l, tag_f, disj)
        };
        tp.or_elim(&l, bc, case_t, case_f)
    })?;

    // 4. Patch
    let patch = admit_record_type(
        core,
        &l,
        TY_PATCH,
        C_ABS_PATCH,
        C_REP_PATCH,
        C_MK_PATCH,
        &[
            C_PATCH_ID,
            C_PATCH_KIND,
            C_PATCH_INSTALL_COST,
            C_PATCH_MIGRATION_COST,
            C_PATCH_PROOF_CHECK_COST,
        ],
        ty_patch_fields,
    )?;

    // 5. Snapshot
    let snapshot = admit_record_type(
        core,
        &l,
        TY_SNAPSHOT,
        C_ABS_SNAPSHOT,
        C_REP_SNAPSHOT,
        C_MK_SNAPSHOT,
        &[
            C_SNAP_ACTIVE_WORKER,
            C_SNAP_ACTIVE_POLICY,
            C_SNAP_APP_STATE_HASH,
            C_SNAP_SEARCH_CURSOR,
            C_SNAP_ARCHIVE_EVIDENCE,
            C_SNAP_REMAINING_FUEL,
        ],
        ty_snapshot_fields,
    )?;

    // 6. Deployment
    let deployment = admit_record_type(
        core,
        &l,
        TY_DEPLOYMENT,
        C_ABS_DEPLOYMENT,
        C_REP_DEPLOYMENT,
        C_MK_DEPLOYMENT,
        &[
            C_DEP_ID,
            C_DEP_SPEC_BEHAVIOR_ID,
            C_DEP_JOB_REWARD,
            C_DEP_SWITCH_CHECK_COST,
            C_DEP_BASE_PROOF_CHECK_COST,
            C_DEP_VALID_MIGRATION,
            C_DEP_CATALOG,
        ],
        ty_deployment_fields,
    )?;

    // 7. SwitchArm (over Option Patch)
    let arm_bij = admit_type_with_bijection(
        core,
        &l,
        TY_SWITCH_ARM,
        0,
        C_ABS_SWITCH_ARM,
        C_REP_SWITCH_ARM,
        register_godel_switch_sigs,
        |a| {
            let pat = ty_patch(a);
            let rep = ty_option(a, pat);
            let ct = mk_c_true(a);
            let pred = a.mk_abs(rep, ct);
            (pred, rep)
        },
        |tp| {
            let pat = ty_patch(tp.arena_mut());
            let rep = ty_option(tp.arena_mut(), pat);
            let ct = mk_c_true(tp.arena_mut());
            let pred = tp.arena_mut().mk_abs(rep, ct);
            let wit = mk_none(tp.arena_mut(), pat);
            let b = tp.beta(pred, wit);
            let th_t = tp.truth(&l);
            tp.eq_mp_rev(b, th_t)
        },
    )?;
    let arm_rep_abs_eq = admit_thm_gs(core, |tp| {
        let bt = tp.arena().ty_bool();
        let pat = ty_patch(tp.arena_mut());
        let rep = ty_option(tp.arena_mut(), pat);
        let vr = tp.arena_mut().mk_fvar(0, rep);
        let ct = mk_c_true(tp.arena_mut());
        let pred = tp.arena_mut().mk_abs(rep, ct);
        let pr = tp.arena_mut().mk_app(pred, vr);
        let ar = mk_c0(tp.arena_mut(), C_ABS_SWITCH_ARM, &[vr]);
        let rar = mk_c0(tp.arena_mut(), C_REP_SWITCH_ARM, &[ar]);
        let eq = tp.arena_mut().mk_eq_typed(rep, rar, vr);
        let s = tp.arena_mut().mk_eq_typed(bt, pr, eq);
        let ra = tp.ref_thm_concl(arm_bij.rep_abs, s);
        let b = tp.beta(pred, vr);
        let th_t = tp.truth(&l);
        let th_pr = tp.eq_mp_rev(b, th_t);
        tp.eq_mp(ra, th_pr)
    })?;
    let mk_arm_inst_rhs = |a: &mut HolArena| -> TermId {
        let pat = ty_patch(a);
        let vp = a.mk_fvar(0, pat);
        let sp = mk_some(a, pat, vp);
        let abs = mk_c0(a, C_ABS_SWITCH_ARM, &[sp]);
        mk_lam(a, 0, pat, abs)
    };
    let arm_install_def = admit_or_reuse_def_const(
        core,
        C_ARM_INSTALL_NOW,
        0,
        register_godel_switch_sigs,
        mk_arm_inst_rhs,
    )?;
    let arm_install_unfold = admit_unfold_eq(
        core,
        C_ARM_INSTALL_NOW,
        0,
        arm_install_def,
        |a| vec![ty_patch(a)],
        register_godel_switch_sigs,
        mk_arm_inst_rhs,
    )?;
    let arm_continue_def = admit_or_reuse_def_const(
        core,
        C_ARM_CONTINUE_CURRENT,
        0,
        register_godel_switch_sigs,
        |a| {
            let pat = ty_patch(a);
            let nn = mk_none(a, pat);
            mk_c0(a, C_ABS_SWITCH_ARM, &[nn])
        },
    )?;
    let mk_arm_case_rhs = |a: &mut HolArena| -> TermId {
        let tv0 = a.ty_var(0);
        let pat = ty_patch(a);
        let arm = ty_switch_arm(a);
        let f_inst_ty = a.ty_fun(pat, tv0);
        let va = a.mk_fvar(0, arm);
        let vf = a.mk_fvar(1, f_inst_ty);
        let vc = a.mk_fvar(2, tv0);
        let ra = mk_c0(a, C_REP_SWITCH_ARM, &[va]);
        let body = mk_opt_case(a, pat, tv0, ra, vc, vf);
        mk_lam_many(a, &[(0, arm), (1, f_inst_ty), (2, tv0)], body)
    };
    let arm_case_def = admit_or_reuse_def_const(
        core,
        C_ARM_CASE,
        1,
        register_godel_switch_sigs,
        mk_arm_case_rhs,
    )?;
    let arm_case_unfold = admit_unfold_eq(
        core,
        C_ARM_CASE,
        1,
        arm_case_def,
        |a| {
            let tv0 = a.ty_var(0);
            let pat = ty_patch(a);
            vec![ty_switch_arm(a), a.ty_fun(pat, tv0), tv0]
        },
        register_godel_switch_sigs,
        mk_arm_case_rhs,
    )?;

    let arm_case_install = admit_thm_gs(core, |tp| {
        let tv0 = tp.arena_mut().ty_var(0);
        let pat = ty_patch(tp.arena_mut());
        let arm = ty_switch_arm(tp.arena_mut());
        let op = ty_option(tp.arena_mut(), pat);
        let f_ty = tp.arena_mut().ty_fun(pat, tv0);
        let vp = tp.arena_mut().mk_fvar(0, pat);
        let vf = tp.arena_mut().mk_fvar(1, f_ty);
        let vc = tp.arena_mut().mk_fvar(2, tv0);
        let inst_p = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[vp]);
        let sp = mk_some(tp.arena_mut(), pat, vp);

        let u = {
            let za = tp.arena_mut().mk_fvar(0, arm);
            let zf = tp.arena_mut().mk_fvar(1, f_ty);
            let zc = tp.arena_mut().mk_fvar(2, tv0);
            let lhs = mk_arm_case(tp.arena_mut(), tv0, za, zf, zc);
            let ra = mk_c0(tp.arena_mut(), C_REP_SWITCH_ARM, &[za]);
            let rhs = mk_opt_case(tp.arena_mut(), pat, tv0, ra, zc, zf);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
            let r = tp.ref_thm_concl(arm_case_unfold, s);
            tp.inst_term(r, vec![(0, arm, inst_p), (1, f_ty, vf), (2, tv0, vc)])
        };
        let abs_sp = mk_c0(tp.arena_mut(), C_ABS_SWITCH_ARM, &[sp]);
        let s_iu = tp.arena_mut().mk_eq_typed(arm, inst_p, abs_sp);
        let iu = tp.ref_thm_concl(arm_install_unfold, s_iu);
        let rep_c = tp.arena_mut().mk_const0(C_REP_SWITCH_ARM);
        let t1 = tp.app_eq(rep_c, iu);
        let vr = tp.arena_mut().mk_fvar(0, op);
        let ar = mk_c0(tp.arena_mut(), C_ABS_SWITCH_ARM, &[vr]);
        let rar = mk_c0(tp.arena_mut(), C_REP_SWITCH_ARM, &[ar]);
        let s_ra = tp.arena_mut().mk_eq_typed(op, rar, vr);
        let r_ra = tp.ref_thm_concl(arm_rep_abs_eq, s_ra);
        let t2 = tp.inst_term(r_ra, vec![(0, op, sp)]);
        let rep_eq = tp.trans(t1, t2);
        let oc_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![pat, tv0]);
        let r_vc = tp.refl(vc);
        let r_vf = tp.refl(vf);
        let t3 = tp.app_many_eq(oc_c, &[rep_eq, r_vc, r_vf]);
        let ocs = {
            let tv_a = tp.arena_mut().ty_var(0);
            let tv_b = tp.arena_mut().ty_var(1);
            let f01 = tp.arena_mut().ty_fun(tv_a, tv_b);
            let zx = tp.arena_mut().mk_fvar(0, tv_a);
            let zn = tp.arena_mut().mk_fvar(1, tv_b);
            let zs = tp.arena_mut().mk_fvar(2, f01);
            let sx = mk_some(tp.arena_mut(), tv_a, zx);
            let lhs = mk_opt_case(tp.arena_mut(), tv_a, tv_b, sx, zn, zs);
            let rhs = tp.arena_mut().mk_app(zs, zx);
            let s = tp.arena_mut().mk_eq_typed(tv_b, lhs, rhs);
            let r = tp.ref_thm_concl(na.opt_case_some, s);
            let rt = tp.inst_type(r, vec![(0, pat), (1, tv0)]);
            tp.inst_term(rt, vec![(0, pat, vp), (1, tv0, vc), (2, f_ty, vf)])
        };
        tp.trans_chain(&[u, t3, ocs])
    })?;

    let arm_case_continue = admit_thm_gs(core, |tp| {
        let tv0 = tp.arena_mut().ty_var(0);
        let pat = ty_patch(tp.arena_mut());
        let arm = ty_switch_arm(tp.arena_mut());
        let op = ty_option(tp.arena_mut(), pat);
        let f_ty = tp.arena_mut().ty_fun(pat, tv0);
        let vf = tp.arena_mut().mk_fvar(0, f_ty);
        let vc = tp.arena_mut().mk_fvar(1, tv0);
        let cont = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let nn = mk_none(tp.arena_mut(), pat);

        let u = {
            let za = tp.arena_mut().mk_fvar(0, arm);
            let zf = tp.arena_mut().mk_fvar(1, f_ty);
            let zc = tp.arena_mut().mk_fvar(2, tv0);
            let lhs = mk_arm_case(tp.arena_mut(), tv0, za, zf, zc);
            let ra = mk_c0(tp.arena_mut(), C_REP_SWITCH_ARM, &[za]);
            let rhs = mk_opt_case(tp.arena_mut(), pat, tv0, ra, zc, zf);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
            let r = tp.ref_thm_concl(arm_case_unfold, s);
            tp.inst_term(r, vec![(0, arm, cont), (1, f_ty, vf), (2, tv0, vc)])
        };
        let abs_nn = mk_c0(tp.arena_mut(), C_ABS_SWITCH_ARM, &[nn]);
        let s_cd = tp.arena_mut().mk_eq_typed(arm, cont, abs_nn);
        let cd = tp.ref_thm_concl(arm_continue_def, s_cd);
        let rep_c = tp.arena_mut().mk_const0(C_REP_SWITCH_ARM);
        let t1 = tp.app_eq(rep_c, cd);
        let vr = tp.arena_mut().mk_fvar(0, op);
        let ar = mk_c0(tp.arena_mut(), C_ABS_SWITCH_ARM, &[vr]);
        let rar = mk_c0(tp.arena_mut(), C_REP_SWITCH_ARM, &[ar]);
        let s_ra = tp.arena_mut().mk_eq_typed(op, rar, vr);
        let r_ra = tp.ref_thm_concl(arm_rep_abs_eq, s_ra);
        let t2 = tp.inst_term(r_ra, vec![(0, op, nn)]);
        let rep_eq = tp.trans(t1, t2);
        let oc_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![pat, tv0]);
        let r_vc = tp.refl(vc);
        let r_vf = tp.refl(vf);
        let t3 = tp.app_many_eq(oc_c, &[rep_eq, r_vc, r_vf]);
        let ocn = {
            let tv_a = tp.arena_mut().ty_var(0);
            let tv_b = tp.arena_mut().ty_var(1);
            let f01 = tp.arena_mut().ty_fun(tv_a, tv_b);
            let zn = tp.arena_mut().mk_fvar(0, tv_b);
            let zs = tp.arena_mut().mk_fvar(1, f01);
            let nn0 = mk_none(tp.arena_mut(), tv_a);
            let lhs = mk_opt_case(tp.arena_mut(), tv_a, tv_b, nn0, zn, zs);
            let s = tp.arena_mut().mk_eq_typed(tv_b, lhs, zn);
            let r = tp.ref_thm_concl(na.opt_case_none, s);
            let rt = tp.inst_type(r, vec![(0, pat), (1, tv0)]);
            tp.inst_term(rt, vec![(0, tv0, vc), (1, f_ty, vf)])
        };
        tp.trans_chain(&[u, t3, ocn])
    })?;

    let arm_cases = admit_thm_gs(core, |tp| {
        let pat = ty_patch(tp.arena_mut());
        let arm = ty_switch_arm(tp.arena_mut());
        let op = ty_option(tp.arena_mut(), pat);
        let va = tp.arena_mut().mk_fvar(0, arm);
        let vp = tp.arena_mut().mk_fvar(1, pat);
        let cont = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let inst_p = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[vp]);
        let eq_cont = tp.arena_mut().mk_eq_typed(arm, va, cont);
        let eq_inst = tp.arena_mut().mk_eq_typed(arm, va, inst_p);
        let ex_inst = mk_c_exists(tp.arena_mut(), 1, pat, eq_inst);

        let ra = mk_c0(tp.arena_mut(), C_REP_SWITCH_ARM, &[va]);
        let abs_c = tp.arena_mut().mk_const0(C_ABS_SWITCH_ARM);
        let abs_ra = mk_c0(tp.arena_mut(), C_ABS_SWITCH_ARM, &[ra]);
        let s_ar = tp.arena_mut().mk_eq_typed(arm, abs_ra, va);
        let ar = tp.ref_thm_concl(arm_bij.abs_rep, s_ar);
        let s_ar_sym = tp.sym(ar);

        let oc = {
            let tv0 = tp.arena_mut().ty_var(0);
            let o0 = ty_option(tp.arena_mut(), tv0);
            let vo = tp.arena_mut().mk_fvar(0, o0);
            let vx = tp.arena_mut().mk_fvar(1, tv0);
            let nn0 = mk_none(tp.arena_mut(), tv0);
            let sx = mk_some(tp.arena_mut(), tv0, vx);
            let e1 = tp.arena_mut().mk_eq_typed(o0, vo, nn0);
            let e2 = tp.arena_mut().mk_eq_typed(o0, vo, sx);
            let ex = mk_c_exists(tp.arena_mut(), 1, tv0, e2);
            let s = mk_c_or(tp.arena_mut(), e1, ex);
            let r = tp.ref_thm_concl(na.opt_cases, s);
            let rt = tp.inst_type(r, vec![(0, pat)]);
            tp.inst_term(rt, vec![(0, op, ra)])
        };
        let nn = mk_none(tp.arena_mut(), pat);
        let h_none = tp.arena_mut().mk_eq_typed(op, ra, nn);
        let c_none = {
            let a_n = tp.assume(h_none);
            let t1 = tp.app_eq(abs_c, a_n);
            let t2 = tp.trans(s_ar_sym, t1);
            let abs_nn = mk_c0(tp.arena_mut(), C_ABS_SWITCH_ARM, &[nn]);
            let s_cd = tp.arena_mut().mk_eq_typed(arm, cont, abs_nn);
            let cd = tp.ref_thm_concl(arm_continue_def, s_cd);
            let scd = tp.sym(cd);
            let eq = tp.trans(t2, scd);
            let d = tp.or_intro_l(&l, eq, ex_inst);
            tp.disch(&l, h_none, d)
        };
        let sp = mk_some(tp.arena_mut(), pat, vp);
        let h_some = tp.arena_mut().mk_eq_typed(op, ra, sp);
        let ex_some = mk_c_exists(tp.arena_mut(), 1, pat, h_some);
        let c_some = {
            let a_ex = tp.assume(ex_some);
            let a_s = tp.assume(h_some);
            let t1 = tp.app_eq(abs_c, a_s);
            let t2 = tp.trans(s_ar_sym, t1);
            let iu = {
                let zp = tp.arena_mut().mk_fvar(0, pat);
                let szp = mk_some(tp.arena_mut(), pat, zp);
                let abs_s = mk_c0(tp.arena_mut(), C_ABS_SWITCH_ARM, &[szp]);
                let lhs = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[zp]);
                let s = tp.arena_mut().mk_eq_typed(arm, lhs, abs_s);
                let r = tp.ref_thm_concl(arm_install_unfold, s);
                tp.inst_term(r, vec![(0, pat, vp)])
            };
            let siu = tp.sym(iu);
            let eq = tp.trans(t2, siu);
            let pred = mk_lam(tp.arena_mut(), 1, pat, eq_inst);
            let ex_i = tp.exists_intro(&l, pat, pred, vp, eq);
            let d = tp.or_intro_r(&l, eq_cont, ex_i);
            let elim = tp.exists_elim(&l, a_ex, 1, pat, d);
            tp.disch(&l, ex_some, elim)
        };
        tp.or_elim(&l, oc, c_none, c_some)
    })?;

    // 8. SwitchDecision (over Bool)
    let dec_bij = admit_type_with_bijection(
        core,
        &l,
        TY_SWITCH_DECISION,
        0,
        C_ABS_SWITCH_DECISION,
        C_REP_SWITCH_DECISION,
        register_godel_switch_sigs,
        |a| {
            let b = a.ty_bool();
            let ct = mk_c_true(a);
            let pred = a.mk_abs(b, ct);
            (pred, b)
        },
        |tp| {
            let b = tp.arena().ty_bool();
            let ct = mk_c_true(tp.arena_mut());
            let pred = tp.arena_mut().mk_abs(b, ct);
            let bt = tp.beta(pred, ct);
            let th_t = tp.truth(&l);
            tp.eq_mp_rev(bt, th_t)
        },
    )?;
    let dec_rep_abs_eq = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let vr = tp.arena_mut().mk_fvar(0, b);
        let ct = mk_c_true(tp.arena_mut());
        let pred = tp.arena_mut().mk_abs(b, ct);
        let pr = tp.arena_mut().mk_app(pred, vr);
        let ar = mk_c0(tp.arena_mut(), C_ABS_SWITCH_DECISION, &[vr]);
        let rar = mk_c0(tp.arena_mut(), C_REP_SWITCH_DECISION, &[ar]);
        let eq = tp.arena_mut().mk_eq_typed(b, rar, vr);
        let s = tp.arena_mut().mk_eq_typed(b, pr, eq);
        let ra = tp.ref_thm_concl(dec_bij.rep_abs, s);
        let bt = tp.beta(pred, vr);
        let th_t = tp.truth(&l);
        let th_pr = tp.eq_mp_rev(bt, th_t);
        tp.eq_mp(ra, th_pr)
    })?;
    let dec_accept_def = admit_or_reuse_def_const(
        core,
        C_DEC_ACCEPT,
        0,
        register_godel_switch_sigs,
        |a| {
            let ct = mk_c_true(a);
            mk_c0(a, C_ABS_SWITCH_DECISION, &[ct])
        },
    )?;
    let dec_reject_def = admit_or_reuse_def_const(
        core,
        C_DEC_REJECT,
        0,
        register_godel_switch_sigs,
        |a| {
            let cf = mk_c_false(a);
            mk_c0(a, C_ABS_SWITCH_DECISION, &[cf])
        },
    )?;
    let dec_accept_neq_reject = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dec = ty_switch_decision(tp.arena_mut());
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let h_eq = tp.arena_mut().mk_eq_typed(dec, acc, rej);
        let a_eq = tp.assume(h_eq);
        let rep_c = tp.arena_mut().mk_const0(C_REP_SWITCH_DECISION);
        let r_eq = tp.app_eq(rep_c, a_eq);

        let abs_t = mk_c0(tp.arena_mut(), C_ABS_SWITCH_DECISION, &[ct]);
        let s_ad = tp.arena_mut().mk_eq_typed(dec, acc, abs_t);
        let ad = tp.ref_thm_concl(dec_accept_def, s_ad);
        let abs_f = mk_c0(tp.arena_mut(), C_ABS_SWITCH_DECISION, &[cf]);
        let s_rd = tp.arena_mut().mk_eq_typed(dec, rej, abs_f);
        let rd = tp.ref_thm_concl(dec_reject_def, s_rd);

        let vr = tp.arena_mut().mk_fvar(0, b);
        let ar = mk_c0(tp.arena_mut(), C_ABS_SWITCH_DECISION, &[vr]);
        let rar = mk_c0(tp.arena_mut(), C_REP_SWITCH_DECISION, &[ar]);
        let s_ra = tp.arena_mut().mk_eq_typed(b, rar, vr);
        let r_ra = tp.ref_thm_concl(dec_rep_abs_eq, s_ra);
        let ra_t = tp.inst_term(r_ra, vec![(0, b, ct)]);
        let ra_f = tp.inst_term(r_ra, vec![(0, b, cf)]);
        let rep_acc_1 = tp.app_eq(rep_c, ad);
        let rep_acc = tp.trans(rep_acc_1, ra_t); // rep accept = TRUE
        let rep_rej_1 = tp.app_eq(rep_c, rd);
        let rep_rej = tp.trans(rep_rej_1, ra_f); // rep reject = FALSE
        let s_ra_acc = tp.sym(rep_acc);
        let t_eq_f = tp.trans_chain(&[s_ra_acc, r_eq, rep_rej]);
        let th_t = tp.truth(&l);
        let th_f = tp.eq_mp(t_eq_f, th_t);
        tp.not_intro(&l, h_eq, th_f)
    })?;
    let dec_cases = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dec = ty_switch_decision(tp.arena_mut());
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dec);
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let eq_a = tp.arena_mut().mk_eq_typed(dec, vd, acc);
        let eq_r = tp.arena_mut().mk_eq_typed(dec, vd, rej);

        let rd = mk_c0(tp.arena_mut(), C_REP_SWITCH_DECISION, &[vd]);
        let abs_c = tp.arena_mut().mk_const0(C_ABS_SWITCH_DECISION);
        let abs_rd = mk_c0(tp.arena_mut(), C_ABS_SWITCH_DECISION, &[rd]);
        let s_ar = tp.arena_mut().mk_eq_typed(dec, abs_rd, vd);
        let ar = tp.ref_thm_concl(dec_bij.abs_rep, s_ar);
        let s_ar_sym = tp.sym(ar);

        let bc = {
            let vb = tp.arena_mut().mk_fvar(0, b);
            let e1 = tp.arena_mut().mk_eq_typed(b, vb, ct);
            let e2 = tp.arena_mut().mk_eq_typed(b, vb, cf);
            let s = mk_c_or(tp.arena_mut(), e1, e2);
            let r = tp.ref_thm_concl(l.bool_cases, s);
            tp.inst_term(r, vec![(0, b, rd)])
        };
        let ht = tp.arena_mut().mk_eq_typed(b, rd, ct);
        let c1 = {
            let a_t = tp.assume(ht);
            let t1 = tp.app_eq(abs_c, a_t);
            let abs_t = mk_c0(tp.arena_mut(), C_ABS_SWITCH_DECISION, &[ct]);
            let s_ad = tp.arena_mut().mk_eq_typed(dec, acc, abs_t);
            let ad = tp.ref_thm_concl(dec_accept_def, s_ad);
            let sad = tp.sym(ad);
            let eq = tp.trans_chain(&[s_ar_sym, t1, sad]);
            let d = tp.or_intro_l(&l, eq, eq_r);
            tp.disch(&l, ht, d)
        };
        let hf = tp.arena_mut().mk_eq_typed(b, rd, cf);
        let c2 = {
            let a_f = tp.assume(hf);
            let t1 = tp.app_eq(abs_c, a_f);
            let abs_f = mk_c0(tp.arena_mut(), C_ABS_SWITCH_DECISION, &[cf]);
            let s_rd = tp.arena_mut().mk_eq_typed(dec, rej, abs_f);
            let rdef = tp.ref_thm_concl(dec_reject_def, s_rd);
            let srdef = tp.sym(rdef);
            let eq = tp.trans_chain(&[s_ar_sym, t1, srdef]);
            let d = tp.or_intro_r(&l, eq_a, eq);
            tp.disch(&l, hf, d)
        };
        tp.or_elim(&l, bc, c1, c2)
    })?;

    // 9. SwitchCert
    let cert = admit_record_type(
        core,
        &l,
        TY_SWITCH_CERT,
        C_ABS_SWITCH_CERT,
        C_REP_SWITCH_CERT,
        C_MK_SWITCH_CERT,
        &[
            C_CERT_EXPECTED_SNAPSHOT_ID,
            C_CERT_EXPECTED_CURSOR,
            C_CERT_EXPECTED_HORIZON,
            C_CERT_PATCH_HASH,
            C_CERT_MIGRATION_VERIFIED,
            C_CERT_PROVEN_INSTALL_LB,
            C_CERT_PROVEN_CONTINUE_UB,
            C_CERT_DIGEST,
        ],
        ty_cert_fields,
    )?;

    // ---- 22 Core Definitions ----

    // 1. mixNat
    let mk_mix_nat_rhs = |a: &mut HolArena| -> TermId {
        let n = ty_nat(a);
        let vacc = a.mk_fvar(0, n);
        let vx = a.mk_fvar(1, n);
        let c = mk_nat_numeral(a, MIX_NAT_MULT);
        let k17 = mk_nat_numeral(a, 17);
        let m = mk_nat_numeral(a, MIX_NAT_PRIME_MOD);
        let t1 = mk_nat_mul(a, vacc, c);
        let t2 = mk_nat_add(a, t1, vx);
        let t3 = mk_nat_add(a, t2, k17);
        let body = mk_nat_mod(a, t3, m);
        mk_lam_many(a, &[(0, n), (1, n)], body)
    };
    let mix_nat_def = admit_or_reuse_def_const(
        core,
        C_MIX_NAT,
        0,
        register_godel_switch_sigs,
        mk_mix_nat_rhs,
    )?;
    let mix_nat_unfold = admit_unfold_eq(
        core,
        C_MIX_NAT,
        0,
        mix_nat_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_godel_switch_sigs,
        mk_mix_nat_rhs,
    )?;

    // 2. mixList
    let mk_mix_list_rhs = |a: &mut HolArena| -> TermId {
        let n = ty_nat(a);
        let ln = ty_list(a, n);
        let fty = a.ty_fun(n, n);
        let vacc = a.mk_fvar(0, n);
        let vxs = a.mk_fvar(1, ln);
        let za = a.mk_fvar(2, n);
        let nz = mk_nat_zero(a);
        let base_body = mk_c0(a, C_MIX_NAT, &[za, nz]);
        let base = mk_lam(a, 2, n, base_body);
        let zx = a.mk_fvar(3, n);
        let zrec = a.mk_fvar(4, fty);
        let zacc = a.mk_fvar(5, n);
        let one = mk_nat_numeral(a, 1);
        let x1 = mk_nat_add(a, zx, one);
        let next_acc = mk_c0(a, C_MIX_NAT, &[zacc, x1]);
        let step_body = a.mk_app(zrec, next_acc);
        let step = mk_lam_many(a, &[(3, n), (4, fty), (5, n)], step_body);
        let fold = mk_list_fold(a, n, fty, base, step, vxs);
        let body = a.mk_app(fold, vacc);
        mk_lam_many(a, &[(0, n), (1, ln)], body)
    };
    let mix_list_def = admit_or_reuse_def_const(
        core,
        C_MIX_LIST,
        0,
        register_godel_switch_sigs,
        mk_mix_list_rhs,
    )?;
    let mix_list_unfold = admit_unfold_eq(
        core,
        C_MIX_LIST,
        0,
        mix_list_def,
        |a| {
            let n = ty_nat(a);
            vec![n, ty_list(a, n)]
        },
        register_godel_switch_sigs,
        mk_mix_list_rhs,
    )?;

    let mix_list_nil = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let ln = ty_list(tp.arena_mut(), n);
        let fty = tp.arena_mut().ty_fun(n, n);
        let vacc = tp.arena_mut().mk_fvar(0, n);
        let nil = mk_nil(tp.arena_mut(), n);
        let za = tp.arena_mut().mk_fvar(2, n);
        let nz = mk_nat_zero(tp.arena_mut());
        let base_body = mk_c0(tp.arena_mut(), C_MIX_NAT, &[za, nz]);
        let base = mk_lam(tp.arena_mut(), 2, n, base_body);
        let zx = tp.arena_mut().mk_fvar(3, n);
        let zrec = tp.arena_mut().mk_fvar(4, fty);
        let zacc = tp.arena_mut().mk_fvar(5, n);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let x1 = mk_nat_add(tp.arena_mut(), zx, one);
        let next_acc = mk_c0(tp.arena_mut(), C_MIX_NAT, &[zacc, x1]);
        let step_body = tp.arena_mut().mk_app(zrec, next_acc);
        let step = mk_lam_many(tp.arena_mut(), &[(3, n), (4, fty), (5, n)], step_body);
        let u = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, ln);
            let lhs = mk_c0(tp.arena_mut(), C_MIX_LIST, &[v0, v1]);
            let fold = mk_list_fold(tp.arena_mut(), n, fty, base, step, v1);
            let rhs = tp.arena_mut().mk_app(fold, v0);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(mix_list_unfold, s);
            tp.inst_term(r, vec![(0, n, vacc), (1, ln, nil)])
        };
        let fn_step = list_fold_nil_step(tp, &na.nl, n, fty, base, step);
        let r_acc = tp.refl(vacc);
        let t1 = tp.mk_comb(fn_step, r_acc);
        let b = tp.beta(base, vacc);
        tp.trans_chain(&[u, t1, b])
    })?;

    let mix_list_cons = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let ln = ty_list(tp.arena_mut(), n);
        let fty = tp.arena_mut().ty_fun(n, n);
        let vacc = tp.arena_mut().mk_fvar(0, n);
        let vx = tp.arena_mut().mk_fvar(1, n);
        let vxs = tp.arena_mut().mk_fvar(2, ln);
        let cxs = mk_cons(tp.arena_mut(), n, vx, vxs);
        let za = tp.arena_mut().mk_fvar(3, n);
        let nz = mk_nat_zero(tp.arena_mut());
        let base_body = mk_c0(tp.arena_mut(), C_MIX_NAT, &[za, nz]);
        let base = mk_lam(tp.arena_mut(), 3, n, base_body);
        let zx = tp.arena_mut().mk_fvar(4, n);
        let zrec = tp.arena_mut().mk_fvar(5, fty);
        let zacc = tp.arena_mut().mk_fvar(6, n);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let x1 = mk_nat_add(tp.arena_mut(), zx, one);
        let next_acc = mk_c0(tp.arena_mut(), C_MIX_NAT, &[zacc, x1]);
        let step_body = tp.arena_mut().mk_app(zrec, next_acc);
        let step = mk_lam_many(tp.arena_mut(), &[(4, n), (5, fty), (6, n)], step_body);
        let u_r = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, ln);
            let lhs = mk_c0(tp.arena_mut(), C_MIX_LIST, &[v0, v1]);
            let fold = mk_list_fold(tp.arena_mut(), n, fty, base, step, v1);
            let rhs = tp.arena_mut().mk_app(fold, v0);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            tp.ref_thm_concl(mix_list_unfold, s)
        };
        let u1 = tp.inst_term(u_r, vec![(0, n, vacc), (1, ln, cxs)]);
        let fc = list_fold_cons_step(tp, &na.nl, n, fty, base, step, vx, vxs);
        let r_acc = tp.refl(vacc);
        let t1 = tp.mk_comb(fc, r_acc);
        let rec_xs = mk_list_fold(tp.arena_mut(), n, fty, base, step, vxs);
        let b = tp.beta_n(step, &[vx, rec_xs, vacc]);
        let vx1 = mk_nat_add(tp.arena_mut(), vx, one);
        let m_acc = mk_c0(tp.arena_mut(), C_MIX_NAT, &[vacc, vx1]);
        let u2 = tp.inst_term(u_r, vec![(0, n, m_acc), (1, ln, vxs)]);
        let su2 = tp.sym(u2);
        tp.trans_chain(&[u1, t1, b, su2])
    })?;

    // Algebraic injectivity lemmas for mixNat & mixList
    let mix_nat_lt = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let vacc = tp.arena_mut().mk_fvar(0, n);
        let vx = tp.arena_mut().mk_fvar(1, n);
        let c = mk_nat_numeral(tp.arena_mut(), MIX_NAT_MULT);
        let k17 = mk_nat_numeral(tp.arena_mut(), 17);
        let m = mk_nat_numeral(tp.arena_mut(), MIX_NAT_PRIME_MOD);
        let t1 = mk_nat_mul(tp.arena_mut(), vacc, c);
        let t2 = mk_nat_add(tp.arena_mut(), t1, vx);
        let t3 = mk_nat_add(tp.arena_mut(), t2, k17);
        let rhs = mk_nat_mod(tp.arena_mut(), t3, m);
        let lhs = mk_c0(tp.arena_mut(), C_MIX_NAT, &[vacc, vx]);
        let s_u = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
        let u = tp.ref_thm_concl(mix_nat_unfold, s_u);
        let lt_mod = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let nz = mk_nat_zero(tp.arena_mut());
            let hp = mk_nat_lt(tp.arena_mut(), nz, v1);
            let m01 = mk_nat_mod(tp.arena_mut(), v0, v1);
            let concl = mk_nat_lt(tp.arena_mut(), m01, v1);
            let s = mk_c_imp(tp.arena_mut(), hp, concl);
            let r = tp.ref_thm_concl(na.nat_mod_lt, s);
            let inst = tp.inst_term(r, vec![(0, n, t3), (1, n, m)]);
            let p_m = prove_nat_lt(tp, &na, 0, MIX_NAT_PRIME_MOD);
            tp.mp(&l, inst, p_m)
        };
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let r_m = tp.refl(m);
        let eq = tp.app2_eq(lt_c, u, r_m);
        tp.eq_mp_rev(eq, lt_mod)
    })?;

    let mix_list_lt = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let ln = ty_list(tp.arena_mut(), n);
        let m = mk_nat_numeral(tp.arena_mut(), MIX_NAT_PRIME_MOD);
        let vxs = tp.arena_mut().mk_fvar(0, ln);
        let vacc = tp.arena_mut().mk_fvar(1, n);
        let ml = mk_c0(tp.arena_mut(), C_MIX_LIST, &[vacc, vxs]);
        let body = mk_nat_lt(tp.arena_mut(), ml, m);
        let p_body = mk_c_forall(tp.arena_mut(), 1, n, body);
        let pred = mk_lam(tp.arena_mut(), 0, ln, p_body);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let r_m = tp.refl(m);
        let base = {
            let nil = mk_nil(tp.arena_mut(), n);
            let nz = mk_nat_zero(tp.arena_mut());
            let lhs = mk_c0(tp.arena_mut(), C_MIX_LIST, &[vacc, nil]);
            let rhs = mk_c0(tp.arena_mut(), C_MIX_NAT, &[vacc, nz]);
            let s_n = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let mn_n = {
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let l0 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[v0, nil]);
                let r0 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[v0, nz]);
                let s0 = tp.arena_mut().mk_eq_typed(n, l0, r0);
                let r = tp.ref_thm_concl(mix_list_nil, s0);
                tp.inst_term(r, vec![(0, n, vacc)])
            };
            let _ = s_n;
            let mlt = {
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let v1 = tp.arena_mut().mk_fvar(1, n);
                let mn01 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[v0, v1]);
                let s = mk_nat_lt(tp.arena_mut(), mn01, m);
                let r = tp.ref_thm_concl(mix_nat_lt, s);
                tp.inst_term(r, vec![(0, n, vacc), (1, n, nz)])
            };
            let eq = tp.app2_eq(lt_c, mn_n, r_m);
            let th = tp.eq_mp_rev(eq, mlt);
            let all = tp.forall_intro(&l, 1, n, th);
            let b = tp.beta(pred, nil);
            tp.eq_mp_rev(b, all)
        };
        let step = {
            let vx = tp.arena_mut().mk_fvar(10, n);
            let vt = tp.arena_mut().mk_fvar(11, ln);
            let pt_app = tp.arena_mut().mk_app(pred, vt);
            let a_pt = tp.assume(pt_app);
            let b_pt = tp.beta(pred, vt);
            let ih = tp.eq_mp(b_pt, a_pt);
            let one = mk_nat_numeral(tp.arena_mut(), 1);
            let vx1 = mk_nat_add(tp.arena_mut(), vx, one);
            let next_acc = mk_c0(tp.arena_mut(), C_MIX_NAT, &[vacc, vx1]);
            let ih_i = tp.forall_elim(&l, ih, next_acc);
            let mc = {
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let v1 = tp.arena_mut().mk_fvar(1, n);
                let v2 = tp.arena_mut().mk_fvar(2, ln);
                let c12 = mk_cons(tp.arena_mut(), n, v1, v2);
                let lhs = mk_c0(tp.arena_mut(), C_MIX_LIST, &[v0, c12]);
                let v1_1 = mk_nat_add(tp.arena_mut(), v1, one);
                let mn = mk_c0(tp.arena_mut(), C_MIX_NAT, &[v0, v1_1]);
                let rhs = mk_c0(tp.arena_mut(), C_MIX_LIST, &[mn, v2]);
                let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
                let r = tp.ref_thm_concl(mix_list_cons, s);
                tp.inst_term(r, vec![(0, n, vacc), (1, n, vx), (2, ln, vt)])
            };
            let eq = tp.app2_eq(lt_c, mc, r_m);
            let th = tp.eq_mp_rev(eq, ih_i);
            let all = tp.forall_intro(&l, 1, n, th);
            let cxt = mk_cons(tp.arena_mut(), n, vx, vt);
            let b_pc = tp.beta(pred, cxt);
            let pc = tp.eq_mp_rev(b_pc, all);
            let imp = tp.disch(&l, pt_app, pc);
            tp.forall_intro_many(&l, &[(10, n), (11, ln)], imp)
        };
        let ind = list_induction_step(tp, &na.nl, n, pred, base, step);
        let p_xs = tp.forall_elim(&l, ind, vxs);
        tp.forall_elim(&l, p_xs, vacc)
    })?;

    // mix_nat_inj_x: (x1 < M) -> (x2 < M) -> (MIX_NAT acc x1 = MIX_NAT acc x2) -> (x1 = x2)
    let mix_nat_inj_x = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let vacc = tp.arena_mut().mk_fvar(0, n);
        let vx1 = tp.arena_mut().mk_fvar(1, n);
        let vx2 = tp.arena_mut().mk_fvar(2, n);
        let c = mk_nat_numeral(tp.arena_mut(), MIX_NAT_MULT);
        let k17 = mk_nat_numeral(tp.arena_mut(), 17);
        let m = mk_nat_numeral(tp.arena_mut(), MIX_NAT_PRIME_MOD);
        let h1 = mk_nat_lt(tp.arena_mut(), vx1, m);
        let h2 = mk_nat_lt(tp.arena_mut(), vx2, m);
        let m1 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[vacc, vx1]);
        let m2 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[vacc, vx2]);
        let h3 = tp.arena_mut().mk_eq_typed(n, m1, m2);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);

        let ref_mn_u = |tp: &mut TheoryProof<'_>, a_tm: TermId, x_tm: TermId| -> Step {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let lhs = mk_c0(tp.arena_mut(), C_MIX_NAT, &[v0, v1]);
            let t1 = mk_nat_mul(tp.arena_mut(), v0, c);
            let t2 = mk_nat_add(tp.arena_mut(), t1, v1);
            let t3 = mk_nat_add(tp.arena_mut(), t2, k17);
            let rhs = mk_nat_mod(tp.arena_mut(), t3, m);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(mix_nat_unfold, s);
            tp.inst_term(r, vec![(0, n, a_tm), (1, n, x_tm)])
        };
        let u1 = ref_mn_u(tp, vacc, vx1);
        let u2 = ref_mn_u(tp, vacc, vx2);
        let su1 = tp.sym(u1);
        let mod_eq_17 = tp.trans_chain(&[su1, a3, u2]);

        let p_m = prove_nat_lt(tp, &na, 0, MIX_NAT_PRIME_MOD);
        let ref_cancel = |tp: &mut TheoryProof<'_>, x_tm: TermId, y_tm: TermId, c_tm: TermId, eq: Step| -> Step {
            let vm = tp.arena_mut().mk_fvar(0, n);
            let vx_ = tp.arena_mut().mk_fvar(1, n);
            let vy_ = tp.arena_mut().mk_fvar(2, n);
            let vc_ = tp.arena_mut().mk_fvar(3, n);
            let nz = mk_nat_zero(tp.arena_mut());
            let hp = mk_nat_lt(tp.arena_mut(), nz, vm);
            let a13 = mk_nat_add(tp.arena_mut(), vx_, vc_);
            let a23 = mk_nat_add(tp.arena_mut(), vy_, vc_);
            let l_m = mk_nat_mod(tp.arena_mut(), a13, vm);
            let r_m = mk_nat_mod(tp.arena_mut(), a23, vm);
            let heq = tp.arena_mut().mk_eq_typed(n, l_m, r_m);
            let m10 = mk_nat_mod(tp.arena_mut(), vx_, vm);
            let m20 = mk_nat_mod(tp.arena_mut(), vy_, vm);
            let concl = tp.arena_mut().mk_eq_typed(n, m10, m20);
            let i2 = mk_c_imp(tp.arena_mut(), heq, concl);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let r = tp.ref_thm_concl(na.nat_mod_add_cancel, s);
            let inst = tp.inst_term(r, vec![(0, n, m), (1, n, x_tm), (2, n, y_tm), (3, n, c_tm)]);
            tp.mp_many(&l, inst, &[p_m, eq])
        };
        let ac = mk_nat_mul(tp.arena_mut(), vacc, c);
        let acx1 = mk_nat_add(tp.arena_mut(), ac, vx1);
        let acx2 = mk_nat_add(tp.arena_mut(), ac, vx2);
        let mod_eq_ac = ref_cancel(tp, acx1, acx2, k17, mod_eq_17);
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
        let r_m = tp.refl(m);
        let cm1 = ref_na_add_comm(tp, &na, vx1, ac);
        let cm2 = ref_na_add_comm(tp, &na, ac, vx2);
        let mc1 = tp.app2_eq(mod_c, cm1, r_m);
        let mc2 = tp.app2_eq(mod_c, cm2, r_m);
        let mod_eq_sw = tp.trans_chain(&[mc1, mod_eq_ac, mc2]);
        let mod_x = ref_cancel(tp, vx1, vx2, ac, mod_eq_sw);

        let ref_mod_lt = |tp: &mut TheoryProof<'_>, x_tm: TermId, h_lt: Step| -> Step {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let hl = mk_nat_lt(tp.arena_mut(), v0, v1);
            let m01 = mk_nat_mod(tp.arena_mut(), v0, v1);
            let eq = tp.arena_mut().mk_eq_typed(n, m01, v0);
            let s = mk_c_imp(tp.arena_mut(), hl, eq);
            let r = tp.ref_thm_concl(na.nat_mod_of_lt, s);
            let inst = tp.inst_term(r, vec![(0, n, x_tm), (1, n, m)]);
            tp.mp(&l, inst, h_lt)
        };
        let ml1 = ref_mod_lt(tp, vx1, a1);
        let ml2 = ref_mod_lt(tp, vx2, a2);
        let sml1 = tp.sym(ml1);
        let eq_x = tp.trans_chain(&[sml1, mod_x, ml2]);
        tp.disch_many(&l, &[h1, h2, h3], eq_x)
    })?;

    // mix_nat_inj_acc: (a1 < M) -> (a2 < M) -> (MIX_NAT a1 x = MIX_NAT a2 x) -> (a1 = a2)
    let mix_nat_inj_acc = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let va1 = tp.arena_mut().mk_fvar(0, n);
        let va2 = tp.arena_mut().mk_fvar(1, n);
        let vx = tp.arena_mut().mk_fvar(2, n);
        let c = mk_nat_numeral(tp.arena_mut(), MIX_NAT_MULT);
        let k_inv = mk_nat_numeral(tp.arena_mut(), MIX_NAT_MULT_INV);
        let q_inv = mk_nat_numeral(tp.arena_mut(), MIX_NAT_MULT_INV_QUOT);
        let k17 = mk_nat_numeral(tp.arena_mut(), 17);
        let m = mk_nat_numeral(tp.arena_mut(), MIX_NAT_PRIME_MOD);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let h1 = mk_nat_lt(tp.arena_mut(), va1, m);
        let h2 = mk_nat_lt(tp.arena_mut(), va2, m);
        let m1 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[va1, vx]);
        let m2 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[va2, vx]);
        let h3 = tp.arena_mut().mk_eq_typed(n, m1, m2);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);

        let ref_mn_u = |tp: &mut TheoryProof<'_>, a_tm: TermId, x_tm: TermId| -> Step {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let lhs = mk_c0(tp.arena_mut(), C_MIX_NAT, &[v0, v1]);
            let t1 = mk_nat_mul(tp.arena_mut(), v0, c);
            let t2 = mk_nat_add(tp.arena_mut(), t1, v1);
            let t3 = mk_nat_add(tp.arena_mut(), t2, k17);
            let rhs = mk_nat_mod(tp.arena_mut(), t3, m);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(mix_nat_unfold, s);
            tp.inst_term(r, vec![(0, n, a_tm), (1, n, x_tm)])
        };
        let u1 = ref_mn_u(tp, va1, vx);
        let u2 = ref_mn_u(tp, va2, vx);
        let su1 = tp.sym(u1);
        let mod_eq_17 = tp.trans_chain(&[su1, a3, u2]);

        let p_m = prove_nat_lt(tp, &na, 0, MIX_NAT_PRIME_MOD);
        let ref_cancel = |tp: &mut TheoryProof<'_>, x_tm: TermId, y_tm: TermId, c_tm: TermId, eq: Step| -> Step {
            let vm = tp.arena_mut().mk_fvar(0, n);
            let vx_ = tp.arena_mut().mk_fvar(1, n);
            let vy_ = tp.arena_mut().mk_fvar(2, n);
            let vc_ = tp.arena_mut().mk_fvar(3, n);
            let nz = mk_nat_zero(tp.arena_mut());
            let hp = mk_nat_lt(tp.arena_mut(), nz, vm);
            let a13 = mk_nat_add(tp.arena_mut(), vx_, vc_);
            let a23 = mk_nat_add(tp.arena_mut(), vy_, vc_);
            let l_m = mk_nat_mod(tp.arena_mut(), a13, vm);
            let r_m = mk_nat_mod(tp.arena_mut(), a23, vm);
            let heq = tp.arena_mut().mk_eq_typed(n, l_m, r_m);
            let m10 = mk_nat_mod(tp.arena_mut(), vx_, vm);
            let m20 = mk_nat_mod(tp.arena_mut(), vy_, vm);
            let concl = tp.arena_mut().mk_eq_typed(n, m10, m20);
            let i2 = mk_c_imp(tp.arena_mut(), heq, concl);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let r = tp.ref_thm_concl(na.nat_mod_add_cancel, s);
            let inst = tp.inst_term(r, vec![(0, n, m), (1, n, x_tm), (2, n, y_tm), (3, n, c_tm)]);
            tp.mp_many(&l, inst, &[p_m, eq])
        };
        let a1c = mk_nat_mul(tp.arena_mut(), va1, c);
        let a2c = mk_nat_mul(tp.arena_mut(), va2, c);
        let a1cx = mk_nat_add(tp.arena_mut(), a1c, vx);
        let a2cx = mk_nat_add(tp.arena_mut(), a2c, vx);
        let mod_eq_x = ref_cancel(tp, a1cx, a2cx, k17, mod_eq_17);
        let mod_eq_ac = ref_cancel(tp, a1c, a2c, vx, mod_eq_x);

        // Multiply both sides by k_inv via nat_mod_mul_compat
        let mod_mul_k = {
            let vm = tp.arena_mut().mk_fvar(0, n);
            let vx_ = tp.arena_mut().mk_fvar(1, n);
            let vy_ = tp.arena_mut().mk_fvar(2, n);
            let vk_ = tp.arena_mut().mk_fvar(3, n);
            let nz = mk_nat_zero(tp.arena_mut());
            let hp = mk_nat_lt(tp.arena_mut(), nz, vm);
            let m10 = mk_nat_mod(tp.arena_mut(), vx_, vm);
            let m20 = mk_nat_mod(tp.arena_mut(), vy_, vm);
            let heq = tp.arena_mut().mk_eq_typed(n, m10, m20);
            let p13 = mk_nat_mul(tp.arena_mut(), vx_, vk_);
            let p23 = mk_nat_mul(tp.arena_mut(), vy_, vk_);
            let mp1 = mk_nat_mod(tp.arena_mut(), p13, vm);
            let mp2 = mk_nat_mod(tp.arena_mut(), p23, vm);
            let concl = tp.arena_mut().mk_eq_typed(n, mp1, mp2);
            let i2 = mk_c_imp(tp.arena_mut(), heq, concl);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let r = tp.ref_thm_concl(na.nat_mod_mul_compat, s);
            let inst = tp.inst_term(r, vec![(0, n, m), (1, n, a1c), (2, n, a2c), (3, n, k_inv)]);
            tp.mp_many(&l, inst, &[p_m, mod_eq_ac])
        };

        // Prove C * k_inv = q_inv * M + 1 (once!)
        let ck_eq_qm1 = {
            let lhs = prove_nat_mul(tp, &na, MIX_NAT_MULT, MIX_NAT_MULT_INV);
            let qm = prove_nat_mul(tp, &na, MIX_NAT_MULT_INV_QUOT, MIX_NAT_PRIME_MOD);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r1 = tp.refl(one);
            let t1 = tp.app2_eq(add_c, qm, r1);
            let t2 = prove_nat_add(tp, &na, MIX_NAT_MULT_INV_QUOT * MIX_NAT_PRIME_MOD, 1);
            let rhs = tp.trans(t1, t2);
            let srhs = tp.sym(rhs);
            tp.trans(lhs, srhs)
        };

        // Helper: for any a < M, MOD ((a * C) * k_inv) M = a
        let prove_reduce = |tp: &mut TheoryProof<'_>, a_tm: TermId, h_lt: Step| -> Step {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let v2 = tp.arena_mut().mk_fvar(2, n);

            // (a * C) * k_inv = a * (C * k_inv)
            let ma = {
                let p01 = mk_nat_mul(tp.arena_mut(), v0, v1);
                let lhs = mk_nat_mul(tp.arena_mut(), p01, v2);
                let p12 = mk_nat_mul(tp.arena_mut(), v1, v2);
                let rhs = mk_nat_mul(tp.arena_mut(), v0, p12);
                let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
                let r = tp.ref_thm_concl(na.nat_mul_assoc, s);
                tp.inst_term(r, vec![(0, n, a_tm), (1, n, c), (2, n, k_inv)])
            };
            // a * (C * k_inv) = a * (q_inv * M + 1)
            let ra = tp.refl(a_tm);
            let e2 = tp.app2_eq(mul_c, ra, ck_eq_qm1);
            // a * (q_inv * M + 1) = (q_inv * M + 1) * a = (q_inv * M) * a + 1 * a
            let qm_tm = mk_nat_mul(tp.arena_mut(), q_inv, m);
            let qm1_tm = mk_nat_add(tp.arena_mut(), qm_tm, one);
            let mc_s = {
                let lhs = mk_nat_mul(tp.arena_mut(), v0, v1);
                let rhs = mk_nat_mul(tp.arena_mut(), v1, v0);
                tp.arena_mut().mk_eq_typed(n, lhs, rhs)
            };
            let r_mc = tp.ref_thm_concl(na.nat_mul_comm, mc_s);
            let e3 = tp.inst_term(r_mc, vec![(0, n, a_tm), (1, n, qm1_tm)]);
            let dist = {
                let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
                let lhs = mk_nat_mul(tp.arena_mut(), a01, v2);
                let p02 = mk_nat_mul(tp.arena_mut(), v0, v2);
                let p12 = mk_nat_mul(tp.arena_mut(), v1, v2);
                let rhs = mk_nat_add(tp.arena_mut(), p02, p12);
                let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
                let r = tp.ref_thm_concl(na.nat_mul_distrib_l, s);
                tp.inst_term(r, vec![(0, n, qm_tm), (1, n, one), (2, n, a_tm)])
            };
            // (q_inv * M) * a = (q_inv * a) * M  and  1 * a = a
            let qa_m = {
                let s_ma = {
                    let p01 = mk_nat_mul(tp.arena_mut(), v0, v1);
                    let lhs = mk_nat_mul(tp.arena_mut(), p01, v2);
                    let p12 = mk_nat_mul(tp.arena_mut(), v1, v2);
                    let rhs = mk_nat_mul(tp.arena_mut(), v0, p12);
                    tp.arena_mut().mk_eq_typed(n, lhs, rhs)
                };
                let r_ma = tp.ref_thm_concl(na.nat_mul_assoc, s_ma);
                let t1 = tp.inst_term(r_ma, vec![(0, n, q_inv), (1, n, m), (2, n, a_tm)]);
                let rq = tp.refl(q_inv);
                let cm_ma = tp.inst_term(r_mc, vec![(0, n, m), (1, n, a_tm)]);
                let t2 = tp.app2_eq(mul_c, rq, cm_ma);
                let t3_raw = tp.inst_term(r_ma, vec![(0, n, q_inv), (1, n, a_tm), (2, n, m)]);
                let t3 = tp.sym(t3_raw);
                tp.trans_chain(&[t1, t2, t3])
            };
            let one_a = {
                let cm = tp.inst_term(r_mc, vec![(0, n, one), (1, n, a_tm)]);
                let s0_eq_1 = prove_nat_suc(tp, &na, 0);
                let one_eq_s0 = tp.sym(s0_eq_1);
                let t1 = tp.app2_eq(mul_c, ra, one_eq_s0);
                let t2 = ref_na_mul_one_r(tp, &na, a_tm);
                tp.trans_chain(&[cm, t1, t2])
            };
            let e4 = tp.app2_eq(add_c, qa_m, one_a);
            let full_eq = tp.trans_chain(&[ma, e2, e3, dist, e4]); // (a*C)*k = (q*a)*M + a

            let ac_k = {
                let ac = mk_nat_mul(tp.arena_mut(), a_tm, c);
                mk_nat_mul(tp.arena_mut(), ac, k_inv)
            };
            let qa_tm = mk_nat_mul(tp.arena_mut(), q_inv, a_tm);
            let dm_u = {
                let v3 = tp.arena_mut().mk_fvar(3, n);
                let nz = mk_nat_zero(tp.arena_mut());
                let dh1 = mk_nat_lt(tp.arena_mut(), nz, v1);
                let dh2 = mk_nat_lt(tp.arena_mut(), v3, v1);
                let qb = mk_nat_mul(tp.arena_mut(), v2, v1);
                let qbr = mk_nat_add(tp.arena_mut(), qb, v3);
                let dh3 = tp.arena_mut().mk_eq_typed(n, v0, qbr);
                let d01 = mk_nat_div(tp.arena_mut(), v0, v1);
                let m01 = mk_nat_mod(tp.arena_mut(), v0, v1);
                let eq_q = tp.arena_mut().mk_eq_typed(n, d01, v2);
                let eq_r = tp.arena_mut().mk_eq_typed(n, m01, v3);
                let conj = mk_c_and(tp.arena_mut(), eq_q, eq_r);
                let i3 = mk_c_imp(tp.arena_mut(), dh3, conj);
                let i2 = mk_c_imp(tp.arena_mut(), dh2, i3);
                let s = mk_c_imp(tp.arena_mut(), dh1, i2);
                let r = tp.ref_thm_concl(na.nat_div_mod_unique, s);
                let inst = tp.inst_term(
                    r,
                    vec![(0, n, ac_k), (1, n, m), (2, n, qa_tm), (3, n, a_tm)],
                );
                let both = tp.mp_many(&l, inst, &[p_m, h_lt, full_eq]);
                tp.conj_r(&l, both)
            };
            let _ = mod_c;
            dm_u
        };

        let red1 = prove_reduce(tp, va1, a1);
        let red2 = prove_reduce(tp, va2, a2);
        let sred1 = tp.sym(red1);
        let eq_a = tp.trans_chain(&[sred1, mod_mul_k, red2]);
        tp.disch_many(&l, &[h1, h2, h3], eq_a)
    })?;

    // mix_list_inj_acc: (a1 < M) -> (a2 < M) -> (MIX_LIST a1 xs = MIX_LIST a2 xs) -> (a1 = a2)
    let mix_list_inj_acc = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let ln = ty_list(tp.arena_mut(), n);
        let m = mk_nat_numeral(tp.arena_mut(), MIX_NAT_PRIME_MOD);
        let vxs = tp.arena_mut().mk_fvar(0, ln);
        let va1 = tp.arena_mut().mk_fvar(1, n);
        let va2 = tp.arena_mut().mk_fvar(2, n);
        let h1 = mk_nat_lt(tp.arena_mut(), va1, m);
        let h2 = mk_nat_lt(tp.arena_mut(), va2, m);
        let ml1 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[va1, vxs]);
        let ml2 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[va2, vxs]);
        let h3 = tp.arena_mut().mk_eq_typed(n, ml1, ml2);
        let eq12 = tp.arena_mut().mk_eq_typed(n, va1, va2);
        let i3 = mk_c_imp(tp.arena_mut(), h3, eq12);
        let i2 = mk_c_imp(tp.arena_mut(), h2, i3);
        let i1 = mk_c_imp(tp.arena_mut(), h1, i2);
        let all = mk_forall_many(tp.arena_mut(), &[(1, n), (2, n)], i1);
        let pred = mk_lam(tp.arena_mut(), 0, ln, all);

        let ref_mna_inj = |tp: &mut TheoryProof<'_>,
                           x1: TermId,
                           x2: TermId,
                           x: TermId,
                           p1: Step,
                           p2: Step,
                           p3: Step|
         -> Step {
            let z0 = tp.arena_mut().mk_fvar(0, n);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let z2 = tp.arena_mut().mk_fvar(2, n);
            let q1 = mk_nat_lt(tp.arena_mut(), z0, m);
            let q2 = mk_nat_lt(tp.arena_mut(), z1, m);
            let mn1 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z0, z2]);
            let mn2 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z1, z2]);
            let q3 = tp.arena_mut().mk_eq_typed(n, mn1, mn2);
            let qc = tp.arena_mut().mk_eq_typed(n, z0, z1);
            let qi3 = mk_c_imp(tp.arena_mut(), q3, qc);
            let qi2 = mk_c_imp(tp.arena_mut(), q2, qi3);
            let s = mk_c_imp(tp.arena_mut(), q1, qi2);
            let r = tp.ref_thm_concl(mix_nat_inj_acc, s);
            let inst = tp.inst_term(r, vec![(0, n, x1), (1, n, x2), (2, n, x)]);
            tp.mp_many(&l, inst, &[p1, p2, p3])
        };

        let base = {
            let nil = mk_nil(tp.arena_mut(), n);
            let nz = mk_nat_zero(tp.arena_mut());
            let b1 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[va1, nil]);
            let b2 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[va2, nil]);
            let bh3 = tp.arena_mut().mk_eq_typed(n, b1, b2);
            let a1 = tp.assume(h1);
            let a2 = tp.assume(h2);
            let a3 = tp.assume(bh3);
            let ref_nil = |tp: &mut TheoryProof<'_>, acc: TermId| -> Step {
                let z0 = tp.arena_mut().mk_fvar(0, n);
                let l0 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[z0, nil]);
                let r0 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z0, nz]);
                let s = tp.arena_mut().mk_eq_typed(n, l0, r0);
                let r = tp.ref_thm_concl(mix_list_nil, s);
                tp.inst_term(r, vec![(0, n, acc)])
            };
            let n1 = ref_nil(tp, va1);
            let n2 = ref_nil(tp, va2);
            let sn1 = tp.sym(n1);
            let mn_eq = tp.trans_chain(&[sn1, a3, n2]);
            let res = ref_mna_inj(tp, va1, va2, nz, a1, a2, mn_eq);
            let d = tp.disch_many(&l, &[h1, h2, bh3], res);
            let al = tp.forall_intro_many(&l, &[(1, n), (2, n)], d);
            let b = tp.beta(pred, nil);
            tp.eq_mp_rev(b, al)
        };
        let step = {
            let vx = tp.arena_mut().mk_fvar(10, n);
            let vt = tp.arena_mut().mk_fvar(11, ln);
            let pt_app = tp.arena_mut().mk_app(pred, vt);
            let a_pt = tp.assume(pt_app);
            let b_pt = tp.beta(pred, vt);
            let ih = tp.eq_mp(b_pt, a_pt);
            let cxt = mk_cons(tp.arena_mut(), n, vx, vt);
            let ch1 = h1;
            let ch2 = h2;
            let mlc1 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[va1, cxt]);
            let mlc2 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[va2, cxt]);
            let ch3 = tp.arena_mut().mk_eq_typed(n, mlc1, mlc2);
            let a1 = tp.assume(ch1);
            let a2 = tp.assume(ch2);
            let a3 = tp.assume(ch3);
            let one = mk_nat_numeral(tp.arena_mut(), 1);
            let vx1 = mk_nat_add(tp.arena_mut(), vx, one);
            let ref_cons = |tp: &mut TheoryProof<'_>, acc: TermId| -> Step {
                let z0 = tp.arena_mut().mk_fvar(0, n);
                let z1 = tp.arena_mut().mk_fvar(1, n);
                let z2 = tp.arena_mut().mk_fvar(2, ln);
                let cz = mk_cons(tp.arena_mut(), n, z1, z2);
                let l0 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[z0, cz]);
                let z1_1 = mk_nat_add(tp.arena_mut(), z1, one);
                let mn = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z0, z1_1]);
                let r0 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[mn, z2]);
                let s = tp.arena_mut().mk_eq_typed(n, l0, r0);
                let r = tp.ref_thm_concl(mix_list_cons, s);
                tp.inst_term(r, vec![(0, n, acc), (1, n, vx), (2, ln, vt)])
            };
            let c1 = ref_cons(tp, va1);
            let c2 = ref_cons(tp, va2);
            let sc1 = tp.sym(c1);
            let tail_eq = tp.trans_chain(&[sc1, a3, c2]);
            let mn1 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[va1, vx1]);
            let mn2 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[va2, vx1]);
            let ref_mlt = |tp: &mut TheoryProof<'_>, acc: TermId| -> Step {
                let z0 = tp.arena_mut().mk_fvar(0, n);
                let z1 = tp.arena_mut().mk_fvar(1, n);
                let mn = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z0, z1]);
                let s = mk_nat_lt(tp.arena_mut(), mn, m);
                let r = tp.ref_thm_concl(mix_nat_lt, s);
                tp.inst_term(r, vec![(0, n, acc), (1, n, vx1)])
            };
            let lt1 = ref_mlt(tp, va1);
            let lt2 = ref_mlt(tp, va2);
            let ih_i = tp.forall_elim_many(&l, ih, &[mn1, mn2]);
            let mn_eq = tp.mp_many(&l, ih_i, &[lt1, lt2, tail_eq]);
            let res = ref_mna_inj(tp, va1, va2, vx1, a1, a2, mn_eq);
            let d = tp.disch_many(&l, &[ch1, ch2, ch3], res);
            let al = tp.forall_intro_many(&l, &[(1, n), (2, n)], d);
            let b_pc = tp.beta(pred, cxt);
            let pc = tp.eq_mp_rev(b_pc, al);
            let imp = tp.disch(&l, pt_app, pc);
            tp.forall_intro_many(&l, &[(10, n), (11, ln)], imp)
        };
        let ind = list_induction_step(tp, &na.nl, n, pred, base, step);
        let p_xs = tp.forall_elim(&l, ind, vxs);
        tp.forall_elim_many(&l, p_xs, &[va1, va2])
    })?;

    // 3. hashWorker
    let mk_hw_rhs = |a: &mut HolArena| -> TermId {
        let w = ty_worker(a);
        let vw = a.mk_fvar(0, w);
        let k11 = mk_nat_numeral(a, 11);
        let wid = mk_c0(a, C_WORKER_ID, &[vw]);
        let wcost = mk_c0(a, C_WORKER_COST_PER_JOB, &[vw]);
        let wsch = mk_c0(a, C_WORKER_STATE_SCHEMA, &[vw]);
        let wbeh = mk_c0(a, C_WORKER_BEHAVIOR_ID, &[vw]);
        let h0 = mk_c0(a, C_MIX_NAT, &[k11, wid]);
        let h1 = mk_c0(a, C_MIX_NAT, &[h0, wcost]);
        let h2 = mk_c0(a, C_MIX_NAT, &[h1, wsch]);
        let h3 = mk_c0(a, C_MIX_NAT, &[h2, wbeh]);
        mk_lam(a, 0, w, h3)
    };
    let hash_worker_def = admit_or_reuse_def_const(core, C_HASH_WORKER, 0, register_godel_switch_sigs, mk_hw_rhs)?;
    let hash_worker_unfold = admit_unfold_eq(
        core,
        C_HASH_WORKER,
        0,
        hash_worker_def,
        |a| vec![ty_worker(a)],
        register_godel_switch_sigs,
        mk_hw_rhs,
    )?;

    // 4. hashPolicy
    let mk_hp_rhs = |a: &mut HolArena| -> TermId {
        let pol = ty_search_policy(a);
        let vp = a.mk_fvar(0, pol);
        let k23 = mk_nat_numeral(a, 23);
        let pid = mk_c0(a, C_POLICY_ID, &[vp]);
        let psc = mk_c0(a, C_POLICY_STEP_COST, &[vp]);
        let pcap = mk_c0(a, C_POLICY_SEARCH_BUDGET_CAP, &[vp]);
        let pord = mk_c0(a, C_POLICY_ORDER, &[vp]);
        let pwts = mk_c0(a, C_POLICY_PRIOR_WEIGHTS, &[vp]);
        let h0a = mk_c0(a, C_MIX_NAT, &[k23, pid]);
        let h0b = mk_c0(a, C_MIX_NAT, &[h0a, psc]);
        let h0 = mk_c0(a, C_MIX_NAT, &[h0b, pcap]);
        let h1 = mk_c0(a, C_MIX_LIST, &[h0, pord]);
        let h2 = mk_c0(a, C_MIX_LIST, &[h1, pwts]);
        mk_lam(a, 0, pol, h2)
    };
    let hash_policy_def = admit_or_reuse_def_const(core, C_HASH_POLICY, 0, register_godel_switch_sigs, mk_hp_rhs)?;
    let hash_policy_unfold = admit_unfold_eq(
        core,
        C_HASH_POLICY,
        0,
        hash_policy_def,
        |a| vec![ty_search_policy(a)],
        register_godel_switch_sigs,
        mk_hp_rhs,
    )?;

    // 5. snapshotId
    let mk_sid_rhs = |a: &mut HolArena| -> TermId {
        let snap = ty_snapshot(a);
        let vs = a.mk_fvar(0, snap);
        let k37 = mk_nat_numeral(a, 37);
        let aw = mk_c0(a, C_SNAP_ACTIVE_WORKER, &[vs]);
        let ap = mk_c0(a, C_SNAP_ACTIVE_POLICY, &[vs]);
        let ah = mk_c0(a, C_SNAP_APP_STATE_HASH, &[vs]);
        let sc = mk_c0(a, C_SNAP_SEARCH_CURSOR, &[vs]);
        let ae = mk_c0(a, C_SNAP_ARCHIVE_EVIDENCE, &[vs]);
        let rf = mk_c0(a, C_SNAP_REMAINING_FUEL, &[vs]);
        let hw = mk_c0(a, C_HASH_WORKER, &[aw]);
        let hp = mk_c0(a, C_HASH_POLICY, &[ap]);
        let h0 = mk_c0(a, C_MIX_NAT, &[k37, hw]);
        let h1 = mk_c0(a, C_MIX_NAT, &[h0, hp]);
        let h2 = mk_c0(a, C_MIX_NAT, &[h1, ah]);
        let h3 = mk_c0(a, C_MIX_NAT, &[h2, sc]);
        let h4 = mk_c0(a, C_MIX_LIST, &[h3, ae]);
        let h5 = mk_c0(a, C_MIX_NAT, &[h4, rf]);
        mk_lam(a, 0, snap, h5)
    };
    let snapshot_id_def = admit_or_reuse_def_const(core, C_SNAPSHOT_ID, 0, register_godel_switch_sigs, mk_sid_rhs)?;
    let snapshot_id_unfold = admit_unfold_eq(
        core,
        C_SNAPSHOT_ID,
        0,
        snapshot_id_def,
        |a| vec![ty_snapshot(a)],
        register_godel_switch_sigs,
        mk_sid_rhs,
    )?;

    // 6. patchHash
    let mk_ph_rhs = |a: &mut HolArena| -> TermId {
        let n = ty_nat(a);
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let op = ty_option(a, pol);
        let pat = ty_patch(a);
        let vp = a.mk_fvar(0, pat);
        let pk = mk_c0(a, C_PATCH_KIND, &[vp]);
        let vw = a.mk_fvar(1, w);
        let vm = a.mk_fvar(2, n);
        let vnp = a.mk_fvar(3, op);
        let k53 = mk_nat_numeral(a, 53);
        let k71 = mk_nat_numeral(a, 71);
        let nz = mk_nat_zero(a);
        let one = mk_nat_numeral(a, 1);
        let h_w = mk_c0(a, C_HASH_WORKER, &[vw]);
        let hw0 = mk_c0(a, C_MIX_NAT, &[k53, h_w]);
        let hw = mk_c0(a, C_MIX_NAT, &[hw0, vm]);
        let br_none = mk_c0(a, C_MIX_NAT, &[hw, nz]);
        let zpol = a.mk_fvar(4, pol);
        let h_zpol = mk_c0(a, C_HASH_POLICY, &[zpol]);
        let h_zpol1 = mk_nat_add(a, h_zpol, one);
        let br_some_body = mk_c0(a, C_MIX_NAT, &[hw, h_zpol1]);
        let br_some = mk_lam(a, 4, pol, br_some_body);
        let wu_body = mk_opt_case(a, pol, n, vnp, br_none, br_some);
        let f_wu = mk_lam_many(a, &[(1, w), (2, n), (3, op)], wu_body);

        let vpol2 = a.mk_fvar(5, pol);
        let h_pol2 = mk_c0(a, C_HASH_POLICY, &[vpol2]);
        let psu_body = mk_c0(a, C_MIX_NAT, &[k71, h_pol2]);
        let f_psu = mk_lam(a, 5, pol, psu_body);
        let h_kind = mk_pk_case(a, n, pk, f_wu, f_psu);

        let pid = mk_c0(a, C_PATCH_ID, &[vp]);
        let ic = mk_c0(a, C_PATCH_INSTALL_COST, &[vp]);
        let mc = mk_c0(a, C_PATCH_MIGRATION_COST, &[vp]);
        let pc = mk_c0(a, C_PATCH_PROOF_CHECK_COST, &[vp]);
        let h1 = mk_c0(a, C_MIX_NAT, &[h_kind, pid]);
        let h2 = mk_c0(a, C_MIX_NAT, &[h1, ic]);
        let h3 = mk_c0(a, C_MIX_NAT, &[h2, mc]);
        let h4 = mk_c0(a, C_MIX_NAT, &[h3, pc]);
        mk_lam(a, 0, pat, h4)
    };
    let patch_hash_def = admit_or_reuse_def_const(core, C_PATCH_HASH, 0, register_godel_switch_sigs, mk_ph_rhs)?;
    let patch_hash_unfold = admit_unfold_eq(
        core,
        C_PATCH_HASH,
        0,
        patch_hash_def,
        |a| vec![ty_patch(a)],
        register_godel_switch_sigs,
        mk_ph_rhs,
    )?;

    // 7. computeCertDigest
    let mk_ccd_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let n = ty_nat(a);
        let dep = ty_deployment(a);
        let snap = ty_snapshot(a);
        let pat = ty_patch(a);
        let vd = a.mk_fvar(0, dep);
        let vs = a.mk_fvar(1, snap);
        let vp = a.mk_fvar(2, pat);
        let vmig = a.mk_fvar(3, b);
        let vlb = a.mk_fvar(4, n);
        let vub = a.mk_fvar(5, n);
        let k97 = mk_nat_numeral(a, 97);
        let one = mk_nat_numeral(a, 1);
        let nz = mk_nat_zero(a);
        let did = mk_c0(a, C_DEP_ID, &[vd]);
        let sbeh = mk_c0(a, C_DEP_SPEC_BEHAVIOR_ID, &[vd]);
        let sid = mk_c0(a, C_SNAPSHOT_ID, &[vs]);
        let sc = mk_c0(a, C_SNAP_SEARCH_CURSOR, &[vs]);
        let rf = mk_c0(a, C_SNAP_REMAINING_FUEL, &[vs]);
        let ph = mk_c0(a, C_PATCH_HASH, &[vp]);
        let mig_n = mk_c_cond(a, n, vmig, one, nz);
        let h0a = mk_c0(a, C_MIX_NAT, &[k97, did]);
        let h0 = mk_c0(a, C_MIX_NAT, &[h0a, sbeh]);
        let h1 = mk_c0(a, C_MIX_NAT, &[h0, sid]);
        let h2 = mk_c0(a, C_MIX_NAT, &[h1, sc]);
        let h3 = mk_c0(a, C_MIX_NAT, &[h2, rf]);
        let h4 = mk_c0(a, C_MIX_NAT, &[h3, ph]);
        let h5 = mk_c0(a, C_MIX_NAT, &[h4, mig_n]);
        let h6 = mk_c0(a, C_MIX_NAT, &[h5, vlb]);
        let h7 = mk_c0(a, C_MIX_NAT, &[h6, vub]);
        mk_lam_many(a, &[(0, dep), (1, snap), (2, pat), (3, b), (4, n), (5, n)], h7)
    };
    let compute_cert_digest_def = admit_or_reuse_def_const(
        core,
        C_COMPUTE_CERT_DIGEST,
        0,
        register_godel_switch_sigs,
        mk_ccd_rhs,
    )?;
    let compute_cert_digest_unfold = admit_unfold_eq(
        core,
        C_COMPUTE_CERT_DIGEST,
        0,
        compute_cert_digest_def,
        |a| {
            let n = ty_nat(a);
            vec![
                ty_deployment(a),
                ty_snapshot(a),
                ty_patch(a),
                a.ty_bool(),
                n,
                n,
            ]
        },
        register_godel_switch_sigs,
        mk_ccd_rhs,
    )?;

    // 8. effSwitchCheckCost
    let mk_eff_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let vd = a.mk_fvar(0, dep);
        let one = mk_nat_numeral(a, 1);
        let scc = mk_c0(a, C_DEP_SWITCH_CHECK_COST, &[vd]);
        let body = mk_nat_max(a, one, scc);
        mk_lam(a, 0, dep, body)
    };
    let eff_switch_check_cost_def = admit_or_reuse_def_const(
        core,
        C_EFF_SWITCH_CHECK_COST,
        0,
        register_godel_switch_sigs,
        mk_eff_rhs,
    )?;
    let eff_switch_check_cost_unfold = admit_unfold_eq(
        core,
        C_EFF_SWITCH_CHECK_COST,
        0,
        eff_switch_check_cost_def,
        |a| vec![ty_deployment(a)],
        register_godel_switch_sigs,
        mk_eff_rhs,
    )?;

    // 9. patchApplyCost
    let mk_pac_rhs = |a: &mut HolArena| -> TermId {
        let pat = ty_patch(a);
        let vp = a.mk_fvar(0, pat);
        let pc = mk_c0(a, C_PATCH_PROOF_CHECK_COST, &[vp]);
        let mc = mk_c0(a, C_PATCH_MIGRATION_COST, &[vp]);
        let ic = mk_c0(a, C_PATCH_INSTALL_COST, &[vp]);
        let s1 = mk_nat_add(a, pc, mc);
        let body = mk_nat_add(a, s1, ic);
        mk_lam(a, 0, pat, body)
    };
    let patch_apply_cost_def = admit_or_reuse_def_const(
        core,
        C_PATCH_APPLY_COST,
        0,
        register_godel_switch_sigs,
        mk_pac_rhs,
    )?;
    let patch_apply_cost_unfold = admit_unfold_eq(
        core,
        C_PATCH_APPLY_COST,
        0,
        patch_apply_cost_def,
        |a| vec![ty_patch(a)],
        register_godel_switch_sigs,
        mk_pac_rhs,
    )?;

    // 10 & 11. PolicyWellFormed & policyWellFormedBool
    let mk_pwf_rhs = |a: &mut HolArena| -> TermId {
        let n = ty_nat(a);
        let pol = ty_search_policy(a);
        let vp = a.mk_fvar(0, pol);
        let nz = mk_nat_zero(a);
        let sc = mk_c0(a, C_POLICY_STEP_COST, &[vp]);
        let c1 = mk_nat_lt(a, nz, sc);
        let pw = mk_c0(a, C_POLICY_PRIOR_WEIGHTS, &[vp]);
        let po = mk_c0(a, C_POLICY_ORDER, &[vp]);
        let lw = mk_list_len(a, n, pw);
        let lo = mk_list_len(a, n, po);
        let c2 = a.mk_eq_typed(n, lw, lo);
        let body = mk_c_and(a, c1, c2);
        mk_lam(a, 0, pol, body)
    };
    let policy_well_formed_def = admit_or_reuse_def_const(
        core,
        C_POLICY_WELL_FORMED,
        0,
        register_godel_switch_sigs,
        mk_pwf_rhs,
    )?;
    let policy_well_formed_unfold = admit_unfold_eq(
        core,
        C_POLICY_WELL_FORMED,
        0,
        policy_well_formed_def,
        |a| vec![ty_search_policy(a)],
        register_godel_switch_sigs,
        mk_pwf_rhs,
    )?;
    let policy_well_formed_bool_def = admit_or_reuse_def_const(
        core,
        C_POLICY_WELL_FORMED_BOOL,
        0,
        register_godel_switch_sigs,
        mk_pwf_rhs,
    )?;
    let policy_well_formed_bool_unfold = admit_unfold_eq(
        core,
        C_POLICY_WELL_FORMED_BOOL,
        0,
        policy_well_formed_bool_def,
        |a| vec![ty_search_policy(a)],
        register_godel_switch_sigs,
        mk_pwf_rhs,
    )?;

    // 12. SafeMigrationAndBehavior
    let mk_smb_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let n = ty_nat(a);
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let op = ty_option(a, pol);
        let dep = ty_deployment(a);
        let snap = ty_snapshot(a);
        let pat = ty_patch(a);
        let vd = a.mk_fvar(0, dep);
        let vs = a.mk_fvar(1, snap);
        let vp = a.mk_fvar(2, pat);
        let pk = mk_c0(a, C_PATCH_KIND, &[vp]);
        let act_w = mk_c0(a, C_SNAP_ACTIVE_WORKER, &[vs]);
        let sbeh = mk_c0(a, C_DEP_SPEC_BEHAVIOR_ID, &[vd]);
        let ct = mk_c_true(a);
        let nz = mk_nat_zero(a);

        // workerUpgrade branch
        let vnw = a.mk_fvar(3, w);
        let vmig = a.mk_fvar(4, n);
        let vnp = a.mk_fvar(5, op);
        let nw_beh = mk_c0(a, C_WORKER_BEHAVIOR_ID, &[vnw]);
        let c1 = a.mk_eq_typed(n, nw_beh, sbeh);
        let nw_cost = mk_c0(a, C_WORKER_COST_PER_JOB, &[vnw]);
        let c2 = mk_nat_lt(a, nz, nw_cost);
        let act_sch = mk_c0(a, C_WORKER_STATE_SCHEMA, &[act_w]);
        let nw_sch = mk_c0(a, C_WORKER_STATE_SCHEMA, &[vnw]);
        let vm_fn = mk_c0(a, C_DEP_VALID_MIGRATION, &[vd]);
        let vm_res = mk_app3(a, vm_fn, act_sch, nw_sch, vmig);
        let c3 = a.mk_eq_typed(b, vm_res, ct);
        let zpol = a.mk_fvar(6, pol);
        let some_z = mk_some(a, pol, zpol);
        let h_np = a.mk_eq_typed(op, vnp, some_z);
        let pwf_z = mk_c0(a, C_POLICY_WELL_FORMED, &[zpol]);
        let imp_z = mk_c_imp(a, h_np, pwf_z);
        let c4 = mk_c_forall(a, 6, pol, imp_z);
        let c34 = mk_c_and(a, c3, c4);
        let c234 = mk_c_and(a, c2, c34);
        let wu_body = mk_c_and(a, c1, c234);
        let f_wu = mk_lam_many(a, &[(3, w), (4, n), (5, op)], wu_body);

        // policySelfUpgrade branch
        let vnp2 = a.mk_fvar(7, pol);
        let aw_beh = mk_c0(a, C_WORKER_BEHAVIOR_ID, &[act_w]);
        let p1 = a.mk_eq_typed(n, aw_beh, sbeh);
        let p2 = mk_c0(a, C_POLICY_WELL_FORMED, &[vnp2]);
        let psu_body = mk_c_and(a, p1, p2);
        let f_psu = mk_lam(a, 7, pol, psu_body);

        let body = mk_pk_case(a, b, pk, f_wu, f_psu);
        mk_lam_many(a, &[(0, dep), (1, snap), (2, pat)], body)
    };
    let safe_migration_def = admit_or_reuse_def_const(
        core,
        C_SAFE_MIGRATION_AND_BEHAVIOR,
        0,
        register_godel_switch_sigs,
        mk_smb_rhs,
    )?;
    let safe_migration_unfold = admit_unfold_eq(
        core,
        C_SAFE_MIGRATION_AND_BEHAVIOR,
        0,
        safe_migration_def,
        |a| vec![ty_deployment(a), ty_snapshot(a), ty_patch(a)],
        register_godel_switch_sigs,
        mk_smb_rhs,
    )?;

    // 13. safePatchBool
    let mk_spb_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let n = ty_nat(a);
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let op = ty_option(a, pol);
        let dep = ty_deployment(a);
        let pat = ty_patch(a);
        let vd = a.mk_fvar(0, dep);
        let vw = a.mk_fvar(1, w);
        let vp = a.mk_fvar(2, pat);
        let pk = mk_c0(a, C_PATCH_KIND, &[vp]);
        let sbeh = mk_c0(a, C_DEP_SPEC_BEHAVIOR_ID, &[vd]);
        let ct = mk_c_true(a);
        let nz = mk_nat_zero(a);

        // workerUpgrade branch
        let vnw = a.mk_fvar(3, w);
        let vmig = a.mk_fvar(4, n);
        let vnp = a.mk_fvar(5, op);
        let nw_beh = mk_c0(a, C_WORKER_BEHAVIOR_ID, &[vnw]);
        let c1 = a.mk_eq_typed(n, nw_beh, sbeh);
        let nw_cost = mk_c0(a, C_WORKER_COST_PER_JOB, &[vnw]);
        let c2 = mk_nat_lt(a, nz, nw_cost);
        let act_sch = mk_c0(a, C_WORKER_STATE_SCHEMA, &[vw]);
        let nw_sch = mk_c0(a, C_WORKER_STATE_SCHEMA, &[vnw]);
        let vm_fn = mk_c0(a, C_DEP_VALID_MIGRATION, &[vd]);
        let c3 = mk_app3(a, vm_fn, act_sch, nw_sch, vmig);
        let zpol = a.mk_fvar(6, pol);
        let pwf_z = mk_c0(a, C_POLICY_WELL_FORMED_BOOL, &[zpol]);
        let lam_z = mk_lam(a, 6, pol, pwf_z);
        let c4 = mk_opt_case(a, pol, b, vnp, ct, lam_z);
        let c12 = mk_c_and(a, c1, c2);
        let c123 = mk_c_and(a, c12, c3);
        let wu_body = mk_c_and(a, c123, c4);
        let f_wu = mk_lam_many(a, &[(3, w), (4, n), (5, op)], wu_body);

        // policySelfUpgrade branch
        let vnp2 = a.mk_fvar(7, pol);
        let w_beh = mk_c0(a, C_WORKER_BEHAVIOR_ID, &[vw]);
        let p1 = a.mk_eq_typed(n, w_beh, sbeh);
        let p2 = mk_c0(a, C_POLICY_WELL_FORMED_BOOL, &[vnp2]);
        let psu_body = mk_c_and(a, p1, p2);
        let f_psu = mk_lam(a, 7, pol, psu_body);

        let body = mk_pk_case(a, b, pk, f_wu, f_psu);
        mk_lam_many(a, &[(0, dep), (1, w), (2, pat)], body)
    };
    let safe_patch_bool_def = admit_or_reuse_def_const(
        core,
        C_SAFE_PATCH_BOOL,
        0,
        register_godel_switch_sigs,
        mk_spb_rhs,
    )?;
    let safe_patch_bool_unfold = admit_unfold_eq(
        core,
        C_SAFE_PATCH_BOOL,
        0,
        safe_patch_bool_def,
        |a| vec![ty_deployment(a), ty_worker(a), ty_patch(a)],
        register_godel_switch_sigs,
        mk_spb_rhs,
    )?;

    // 14. frozenJobs
    let mk_fj_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let w = ty_worker(a);
        let n = ty_nat(a);
        let vd = a.mk_fvar(0, dep);
        let vw = a.mk_fvar(1, w);
        let vfuel = a.mk_fvar(2, n);
        let one = mk_nat_numeral(a, 1);
        let cpj = mk_c0(a, C_WORKER_COST_PER_JOB, &[vw]);
        let step = mk_nat_max(a, one, cpj);
        let jobs = mk_nat_div(a, vfuel, step);
        let rew = mk_c0(a, C_DEP_JOB_REWARD, &[vd]);
        let body = mk_nat_mul(a, jobs, rew);
        mk_lam_many(a, &[(0, dep), (1, w), (2, n)], body)
    };
    let frozen_jobs_def = admit_or_reuse_def_const(
        core,
        C_FROZEN_JOBS,
        0,
        register_godel_switch_sigs,
        mk_fj_rhs,
    )?;
    let frozen_jobs_unfold = admit_unfold_eq(
        core,
        C_FROZEN_JOBS,
        0,
        frozen_jobs_def,
        |a| vec![ty_deployment(a), ty_worker(a), ty_nat(a)],
        register_godel_switch_sigs,
        mk_fj_rhs,
    )?;

    // 15. applyPatchState
    let mk_aps_rhs = |a: &mut HolArena| -> TermId {
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let n = ty_nat(a);
        let pat = ty_patch(a);
        let op = ty_option(a, pol);
        let st_ty = ty_rollout_state(a);
        let vw = a.mk_fvar(0, w);
        let vpol = a.mk_fvar(1, pol);
        let vcur = a.mk_fvar(2, n);
        let vp = a.mk_fvar(3, pat);
        let pk = mk_c0(a, C_PATCH_KIND, &[vp]);
        let nz = mk_nat_zero(a);

        let vnw = a.mk_fvar(4, w);
        let _vmig = a.mk_fvar(5, n);
        let vnp = a.mk_fvar(6, op);
        let br_none = mk_tuple(a, &[w, pol, n], &[vnw, vpol, vcur]);
        let zpol = a.mk_fvar(7, pol);
        let br_some_body = mk_tuple(a, &[w, pol, n], &[vnw, zpol, nz]);
        let br_some = mk_lam(a, 7, pol, br_some_body);
        let wu_body = mk_opt_case(a, pol, st_ty, vnp, br_none, br_some);
        let f_wu = mk_lam_many(a, &[(4, w), (5, n), (6, op)], wu_body);

        let vnp2 = a.mk_fvar(8, pol);
        let psu_body = mk_tuple(a, &[w, pol, n], &[vw, vnp2, nz]);
        let f_psu = mk_lam(a, 8, pol, psu_body);
        let body = mk_pk_case(a, st_ty, pk, f_wu, f_psu);
        mk_lam_many(a, &[(0, w), (1, pol), (2, n), (3, pat)], body)
    };
    let apply_patch_state_def = admit_or_reuse_def_const(
        core,
        C_APPLY_PATCH_STATE,
        0,
        register_godel_switch_sigs,
        mk_aps_rhs,
    )?;
    let apply_patch_state_unfold = admit_unfold_eq(
        core,
        C_APPLY_PATCH_STATE,
        0,
        apply_patch_state_def,
        |a| vec![ty_worker(a), ty_search_policy(a), ty_nat(a), ty_patch(a)],
        register_godel_switch_sigs,
        mk_aps_rhs,
    )?;

    // 16. applyPatchSnapshot
    let mk_apsnap_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let snap = ty_snapshot(a);
        let pat = ty_patch(a);
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let n = ty_nat(a);
        let op = ty_option(a, pol);
        let pol_n = ty_pair(a, pol, n);
        let vd = a.mk_fvar(0, dep);
        let vs = a.mk_fvar(1, snap);
        let vp = a.mk_fvar(2, pat);

        let rf = mk_c0(a, C_SNAP_REMAINING_FUEL, &[vs]);
        let eff = mk_c0(a, C_EFF_SWITCH_CHECK_COST, &[vd]);
        let pac = mk_c0(a, C_PATCH_APPLY_COST, &[vp]);
        let rem1 = mk_nat_sub(a, rf, eff);
        let rem = mk_nat_sub(a, rem1, pac);

        let aw = mk_c0(a, C_SNAP_ACTIVE_WORKER, &[vs]);
        let ap = mk_c0(a, C_SNAP_ACTIVE_POLICY, &[vs]);
        let sc = mk_c0(a, C_SNAP_SEARCH_CURSOR, &[vs]);
        let st = mk_c0(a, C_APPLY_PATCH_STATE, &[aw, ap, sc, vp]);
        let w_n = mk_fst(a, w, pol_n, st);
        let pn = mk_snd(a, w, pol_n, st);
        let pol_n_v = mk_fst(a, pol, n, pn);
        let cur_n = mk_snd(a, pol, n, pn);

        let ah = mk_c0(a, C_SNAP_APP_STATE_HASH, &[vs]);
        let pk = mk_c0(a, C_PATCH_KIND, &[vp]);
        let vmig = a.mk_fvar(4, n);
        let wu_ah = mk_c0(a, C_MIX_NAT, &[ah, vmig]);
        let f_wu = mk_lam_many(a, &[(3, w), (4, n), (5, op)], wu_ah);
        let f_psu = mk_lam(a, 6, pol, ah);
        let next_ah = mk_pk_case(a, n, pk, f_wu, f_psu);

        let pid = mk_c0(a, C_PATCH_ID, &[vp]);
        let ae = mk_c0(a, C_SNAP_ARCHIVE_EVIDENCE, &[vs]);
        let next_ae = mk_cons(a, n, pid, ae);

        let body = mk_c0(
            a,
            C_MK_SNAPSHOT,
            &[w_n, pol_n_v, next_ah, cur_n, next_ae, rem],
        );
        mk_lam_many(a, &[(0, dep), (1, snap), (2, pat)], body)
    };
    let apply_patch_snapshot_def = admit_or_reuse_def_const(
        core,
        C_APPLY_PATCH_SNAPSHOT,
        0,
        register_godel_switch_sigs,
        mk_apsnap_rhs,
    )?;
    let apply_patch_snapshot_unfold = admit_unfold_eq(
        core,
        C_APPLY_PATCH_SNAPSHOT,
        0,
        apply_patch_snapshot_def,
        |a| vec![ty_deployment(a), ty_snapshot(a), ty_patch(a)],
        register_godel_switch_sigs,
        mk_apsnap_rhs,
    )?;

    // 17a. evalRolloutStep (one-step functional)
    let mk_ers_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let rfn = ty_rollout_fn(a);
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let n = ty_nat(a);
        let vd = a.mk_fvar(0, dep);
        let vrec = a.mk_fvar(1, rfn);
        let vw = a.mk_fvar(2, w);
        let vpol = a.mk_fvar(3, pol);
        let vcur = a.mk_fvar(4, n);
        let vfuel = a.mk_fvar(5, n);
        let body = mk_eval_rollout_step_body(a, vd, vrec, vw, vpol, vcur, vfuel);
        mk_lam_many(
            a,
            &[(0, dep), (1, rfn), (2, w), (3, pol), (4, n), (5, n)],
            body,
        )
    };
    let eval_rollout_step_def = admit_or_reuse_def_const(
        core,
        C_EVAL_ROLLOUT_STEP,
        0,
        register_godel_switch_sigs,
        mk_ers_rhs,
    )?;
    let eval_rollout_step_unfold = admit_unfold_eq(
        core,
        C_EVAL_ROLLOUT_STEP,
        0,
        eval_rollout_step_def,
        |a| {
            let n = ty_nat(a);
            vec![
                ty_deployment(a),
                ty_rollout_fn(a),
                ty_worker(a),
                ty_search_policy(a),
                n,
                n,
            ]
        },
        register_godel_switch_sigs,
        mk_ers_rhs,
    )?;

    // 17b. evalRolloutFuel
    let mk_erf_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let rfn = ty_rollout_fn(a);
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let n = ty_nat(a);
        let vd = a.mk_fvar(0, dep);
        let vsteps = a.mk_fvar(1, n);
        let zw = a.mk_fvar(2, w);
        let zfuel = a.mk_fvar(5, n);
        let base_body = mk_c0(a, C_FROZEN_JOBS, &[vd, zw, zfuel]);
        let base = mk_lam_many(a, &[(2, w), (3, pol), (4, n), (5, n)], base_body);
        let zrec = a.mk_fvar(7, rfn);
        let step_body = mk_c0(a, C_EVAL_ROLLOUT_STEP, &[vd, zrec]);
        let step = mk_lam_many(a, &[(6, n), (7, rfn)], step_body);
        let body = mk_nat_rec(a, rfn, base, step, vsteps);
        mk_lam_many(a, &[(0, dep), (1, n)], body)
    };
    let eval_rollout_fuel_def = admit_or_reuse_def_const(
        core,
        C_EVAL_ROLLOUT_FUEL,
        0,
        register_godel_switch_sigs,
        mk_erf_rhs,
    )?;
    let eval_rollout_fuel_unfold = admit_unfold_eq(
        core,
        C_EVAL_ROLLOUT_FUEL,
        0,
        eval_rollout_fuel_def,
        |a| vec![ty_deployment(a), ty_nat(a)],
        register_godel_switch_sigs,
        mk_erf_rhs,
    )?;

    let eval_rollout_fuel_zero = admit_thm_gs(core, |tp| {
        let dep = ty_deployment(tp.arena_mut());
        let rfn = ty_rollout_fn(tp.arena_mut());
        let w = ty_worker(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vw = tp.arena_mut().mk_fvar(1, w);
        let vpol = tp.arena_mut().mk_fvar(2, pol);
        let vcur = tp.arena_mut().mk_fvar(3, n);
        let vfuel = tp.arena_mut().mk_fvar(4, n);
        let nz = mk_nat_zero(tp.arena_mut());

        let zw = tp.arena_mut().mk_fvar(12, w);
        let zfuel = tp.arena_mut().mk_fvar(15, n);
        let base_body = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[vd, zw, zfuel]);
        let base = mk_lam_many(tp.arena_mut(), &[(12, w), (13, pol), (14, n), (15, n)], base_body);
        let zrec = tp.arena_mut().mk_fvar(17, rfn);
        let step_body = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[vd, zrec]);
        let step = mk_lam_many(tp.arena_mut(), &[(16, n), (17, rfn)], step_body);

        let u = {
            let z0 = tp.arena_mut().mk_fvar(0, dep);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[z0, z1]);
            let rhs = mk_nat_rec(tp.arena_mut(), rfn, base, step, z1);
            let s = tp.arena_mut().mk_eq_typed(rfn, lhs, rhs);
            let r = tp.ref_thm_concl(eval_rollout_fuel_unfold, s);
            tp.inst_term(r, vec![(0, dep, vd), (1, n, nz)])
        };
        let nrz = {
            let tv0 = tp.arena_mut().ty_var(0);
            let a_a = tp.arena_mut().ty_fun(tv0, tv0);
            let fty = tp.arena_mut().ty_fun(n, a_a);
            let zz = tp.arena_mut().mk_fvar(0, tv0);
            let zf = tp.arena_mut().mk_fvar(1, fty);
            let lhs = mk_nat_rec(tp.arena_mut(), tv0, zz, zf, nz);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, zz);
            let r = tp.ref_thm_concl(na.nat_rec_zero, s);
            let rt = tp.inst_type(r, vec![(0, rfn)]);
            let rfn_rfn = tp.arena_mut().ty_fun(rfn, rfn);
            let fty_c = tp.arena_mut().ty_fun(n, rfn_rfn);
            tp.inst_term(rt, vec![(0, rfn, base), (1, fty_c, step)])
        };
        let fn_eq = tp.trans(u, nrz);
        let r1 = tp.refl(vw);
        let e1 = tp.mk_comb(fn_eq, r1);
        let r2 = tp.refl(vpol);
        let e2 = tp.mk_comb(e1, r2);
        let r3 = tp.refl(vcur);
        let e3 = tp.mk_comb(e2, r3);
        let r4 = tp.refl(vfuel);
        let e4 = tp.mk_comb(e3, r4);
        let b = tp.beta_n(base, &[vw, vpol, vcur, vfuel]);
        tp.trans(e4, b)
    })?;

    let eval_rollout_fuel_suc = admit_thm_gs(core, |tp| {
        let dep = ty_deployment(tp.arena_mut());
        let rfn = ty_rollout_fn(tp.arena_mut());
        let w = ty_worker(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vk = tp.arena_mut().mk_fvar(1, n);
        let vw = tp.arena_mut().mk_fvar(2, w);
        let vpol = tp.arena_mut().mk_fvar(3, pol);
        let vcur = tp.arena_mut().mk_fvar(4, n);
        let vfuel = tp.arena_mut().mk_fvar(5, n);
        let sk = mk_nat_suc(tp.arena_mut(), vk);

        let zw = tp.arena_mut().mk_fvar(12, w);
        let zfuel = tp.arena_mut().mk_fvar(15, n);
        let base_body = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[vd, zw, zfuel]);
        let base = mk_lam_many(tp.arena_mut(), &[(12, w), (13, pol), (14, n), (15, n)], base_body);
        let zrec = tp.arena_mut().mk_fvar(17, rfn);
        let step_body = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[vd, zrec]);
        let step = mk_lam_many(tp.arena_mut(), &[(16, n), (17, rfn)], step_body);

        let u_r = {
            let z0 = tp.arena_mut().mk_fvar(0, dep);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[z0, z1]);
            let rhs = mk_nat_rec(tp.arena_mut(), rfn, base, step, z1);
            let s = tp.arena_mut().mk_eq_typed(rfn, lhs, rhs);
            tp.ref_thm_concl(eval_rollout_fuel_unfold, s)
        };
        let u1 = tp.inst_term(u_r, vec![(0, dep, vd), (1, n, sk)]);
        let nrs = {
            let tv0 = tp.arena_mut().ty_var(0);
            let a_a = tp.arena_mut().ty_fun(tv0, tv0);
            let fty = tp.arena_mut().ty_fun(n, a_a);
            let zz = tp.arena_mut().mk_fvar(0, tv0);
            let zf = tp.arena_mut().mk_fvar(1, fty);
            let zn = tp.arena_mut().mk_fvar(2, n);
            let szn = mk_nat_suc(tp.arena_mut(), zn);
            let lhs = mk_nat_rec(tp.arena_mut(), tv0, zz, zf, szn);
            let rec_n = mk_nat_rec(tp.arena_mut(), tv0, zz, zf, zn);
            let rhs = mk_app2(tp.arena_mut(), zf, zn, rec_n);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_rec_suc, s);
            let rt = tp.inst_type(r, vec![(0, rfn)]);
            let rfn_rfn = tp.arena_mut().ty_fun(rfn, rfn);
            let fty_c = tp.arena_mut().ty_fun(n, rfn_rfn);
            tp.inst_term(rt, vec![(0, rfn, base), (1, fty_c, step), (2, n, vk)])
        };
        let rec_k = mk_nat_rec(tp.arena_mut(), rfn, base, step, vk);
        let b = tp.beta_n(step, &[vk, rec_k]);
        let u2 = tp.inst_term(u_r, vec![(0, dep, vd), (1, n, vk)]);
        let su2 = tp.sym(u2);
        let ers_d = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[vd]);
        let back = tp.app_eq(ers_d, su2);
        let fn_eq = tp.trans_chain(&[u1, nrs, b, back]);
        let r1 = tp.refl(vw);
        let e1 = tp.mk_comb(fn_eq, r1);
        let r2 = tp.refl(vpol);
        let e2 = tp.mk_comb(e1, r2);
        let r3 = tp.refl(vcur);
        let e3 = tp.mk_comb(e2, r3);
        let r4 = tp.refl(vfuel);
        tp.mk_comb(e3, r4)
    })?;

    // 18. evalRollout
    let mk_er_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let n = ty_nat(a);
        let vd = a.mk_fvar(0, dep);
        let vw = a.mk_fvar(1, w);
        let vpol = a.mk_fvar(2, pol);
        let vcur = a.mk_fvar(3, n);
        let vfuel = a.mk_fvar(4, n);
        let body = mk_c0(a, C_EVAL_ROLLOUT_FUEL, &[vd, vfuel, vw, vpol, vcur, vfuel]);
        mk_lam_many(a, &[(0, dep), (1, w), (2, pol), (3, n), (4, n)], body)
    };
    let eval_rollout_def = admit_or_reuse_def_const(
        core,
        C_EVAL_ROLLOUT,
        0,
        register_godel_switch_sigs,
        mk_er_rhs,
    )?;
    let eval_rollout_unfold_def = admit_unfold_eq(
        core,
        C_EVAL_ROLLOUT,
        0,
        eval_rollout_def,
        |a| {
            let n = ty_nat(a);
            vec![ty_deployment(a), ty_worker(a), ty_search_policy(a), n, n]
        },
        register_godel_switch_sigs,
        mk_er_rhs,
    )?;

    // 19. rolloutValue
    let mk_rv_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let snap = ty_snapshot(a);
        let arm = ty_switch_arm(a);
        let pat = ty_patch(a);
        let w = ty_worker(a);
        let pol = ty_search_policy(a);
        let n = ty_nat(a);
        let pol_n = ty_pair(a, pol, n);
        let vd = a.mk_fvar(0, dep);
        let vs = a.mk_fvar(1, snap);
        let varm = a.mk_fvar(2, arm);

        let nz = mk_nat_zero(a);
        let chk = mk_c0(a, C_EFF_SWITCH_CHECK_COST, &[vd]);
        let rf = mk_c0(a, C_SNAP_REMAINING_FUEL, &[vs]);
        let chk_le = mk_nat_le(a, chk, rf);
        let after_chk = mk_nat_sub(a, rf, chk);
        let aw = mk_c0(a, C_SNAP_ACTIVE_WORKER, &[vs]);
        let ap = mk_c0(a, C_SNAP_ACTIVE_POLICY, &[vs]);
        let sc = mk_c0(a, C_SNAP_SEARCH_CURSOR, &[vs]);

        let cont_br = mk_c0(a, C_EVAL_ROLLOUT, &[vd, aw, ap, sc, after_chk]);

        let vp = a.mk_fvar(3, pat);
        let app_cost = mk_c0(a, C_PATCH_APPLY_COST, &[vp]);
        let app_le = mk_nat_le(a, app_cost, after_chk);
        let st = mk_c0(a, C_APPLY_PATCH_STATE, &[aw, ap, sc, vp]);
        let st_w = mk_fst(a, w, pol_n, st);
        let st_pn = mk_snd(a, w, pol_n, st);
        let st_pol = mk_fst(a, pol, n, st_pn);
        let st_cur = mk_snd(a, pol, n, st_pn);
        let rem = mk_nat_sub(a, after_chk, app_cost);
        let ev_inst = mk_c0(a, C_EVAL_ROLLOUT, &[vd, st_w, st_pol, st_cur, rem]);
        let inst_body = mk_c_cond(a, n, app_le, ev_inst, nz);
        let f_inst = mk_lam(a, 3, pat, inst_body);
        let arm_val = mk_arm_case(a, n, varm, f_inst, cont_br);
        let body = mk_c_cond(a, n, chk_le, arm_val, nz);
        mk_lam_many(a, &[(0, dep), (1, snap), (2, arm)], body)
    };
    let rollout_value_def = admit_or_reuse_def_const(
        core,
        C_ROLLOUT_VALUE,
        0,
        register_godel_switch_sigs,
        mk_rv_rhs,
    )?;
    let rollout_value_unfold = admit_unfold_eq(
        core,
        C_ROLLOUT_VALUE,
        0,
        rollout_value_def,
        |a| vec![ty_deployment(a), ty_snapshot(a), ty_switch_arm(a)],
        register_godel_switch_sigs,
        mk_rv_rhs,
    )?;

    // 20. Authorize
    let mk_auth_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let snap = ty_snapshot(a);
        let pat = ty_patch(a);
        let vd = a.mk_fvar(0, dep);
        let vs = a.mk_fvar(1, snap);
        let vp = a.mk_fvar(2, pat);
        let safe = mk_c0(a, C_SAFE_MIGRATION_AND_BEHAVIOR, &[vd, vs, vp]);
        let arm_inst = mk_c0(a, C_ARM_INSTALL_NOW, &[vp]);
        let arm_cont = a.mk_const0(C_ARM_CONTINUE_CURRENT);
        let v_inst = mk_c0(a, C_ROLLOUT_VALUE, &[vd, vs, arm_inst]);
        let v_cont = mk_c0(a, C_ROLLOUT_VALUE, &[vd, vs, arm_cont]);
        let gt = mk_nat_lt(a, v_cont, v_inst);
        let body = mk_c_and(a, safe, gt);
        mk_lam_many(a, &[(0, dep), (1, snap), (2, pat)], body)
    };
    let authorize_def = admit_or_reuse_def_const(
        core,
        C_AUTHORIZE,
        0,
        register_godel_switch_sigs,
        mk_auth_rhs,
    )?;
    let authorize_unfold = admit_unfold_eq(
        core,
        C_AUTHORIZE,
        0,
        authorize_def,
        |a| vec![ty_deployment(a), ty_snapshot(a), ty_patch(a)],
        register_godel_switch_sigs,
        mk_auth_rhs,
    )?;

    // 21. checkSwitch
    let mk_cs_rhs = |a: &mut HolArena| -> TermId {
        let dep = ty_deployment(a);
        let snap = ty_snapshot(a);
        let pat = ty_patch(a);
        let cert_ty = ty_switch_cert(a);
        let dec = ty_switch_decision(a);
        let n = ty_nat(a);
        let vd = a.mk_fvar(0, dep);
        let vs = a.mk_fvar(1, snap);
        let vp = a.mk_fvar(2, pat);
        let vc = a.mk_fvar(3, cert_ty);

        let exp_sid = mk_c0(a, C_CERT_EXPECTED_SNAPSHOT_ID, &[vc]);
        let sid = mk_c0(a, C_SNAPSHOT_ID, &[vs]);
        let snap_ok = a.mk_eq_typed(n, exp_sid, sid);

        let exp_cur = mk_c0(a, C_CERT_EXPECTED_CURSOR, &[vc]);
        let cur = mk_c0(a, C_SNAP_SEARCH_CURSOR, &[vs]);
        let cur_ok = a.mk_eq_typed(n, exp_cur, cur);

        let exp_hor = mk_c0(a, C_CERT_EXPECTED_HORIZON, &[vc]);
        let hor = mk_c0(a, C_SNAP_REMAINING_FUEL, &[vs]);
        let hor_ok = a.mk_eq_typed(n, exp_hor, hor);

        let c_ph = mk_c0(a, C_CERT_PATCH_HASH, &[vc]);
        let ph = mk_c0(a, C_PATCH_HASH, &[vp]);
        let patch_ok = a.mk_eq_typed(n, c_ph, ph);

        let c_mig = mk_c0(a, C_CERT_MIGRATION_VERIFIED, &[vc]);
        let c_lb = mk_c0(a, C_CERT_PROVEN_INSTALL_LB, &[vc]);
        let c_ub = mk_c0(a, C_CERT_PROVEN_CONTINUE_UB, &[vc]);
        let c_dig = mk_c0(a, C_CERT_DIGEST, &[vc]);
        let exp_dig = mk_c0(a, C_COMPUTE_CERT_DIGEST, &[vd, vs, vp, c_mig, c_lb, c_ub]);
        let dig_ok = a.mk_eq_typed(n, c_dig, exp_dig);

        let aw = mk_c0(a, C_SNAP_ACTIVE_WORKER, &[vs]);
        let spb = mk_c0(a, C_SAFE_PATCH_BOOL, &[vd, aw, vp]);
        let safety_ok = mk_c_and(a, c_mig, spb);

        let arm_inst = mk_c0(a, C_ARM_INSTALL_NOW, &[vp]);
        let arm_cont = a.mk_const0(C_ARM_CONTINUE_CURRENT);
        let inst_val = mk_c0(a, C_ROLLOUT_VALUE, &[vd, vs, arm_inst]);
        let cont_val = mk_c0(a, C_ROLLOUT_VALUE, &[vd, vs, arm_cont]);
        let b1 = mk_nat_le(a, c_lb, inst_val);
        let b2 = mk_nat_le(a, cont_val, c_ub);
        let b3 = mk_nat_lt(a, c_ub, c_lb);
        let b12 = mk_c_and(a, b1, b2);
        let bounds_ok = mk_c_and(a, b12, b3);

        let g1 = mk_c_and(a, snap_ok, cur_ok);
        let g2 = mk_c_and(a, g1, hor_ok);
        let g3 = mk_c_and(a, g2, patch_ok);
        let g4 = mk_c_and(a, g3, dig_ok);
        let g5 = mk_c_and(a, g4, safety_ok);
        let all_ok = mk_c_and(a, g5, bounds_ok);

        let acc = a.mk_const0(C_DEC_ACCEPT);
        let rej = a.mk_const0(C_DEC_REJECT);
        let body = mk_c_cond(a, dec, all_ok, acc, rej);
        mk_lam_many(a, &[(0, dep), (1, snap), (2, pat), (3, cert_ty)], body)
    };
    let check_switch_def = admit_or_reuse_def_const(
        core,
        C_CHECK_SWITCH,
        0,
        register_godel_switch_sigs,
        mk_cs_rhs,
    )?;
    let check_switch_unfold = admit_unfold_eq(
        core,
        C_CHECK_SWITCH,
        0,
        check_switch_def,
        |a| {
            vec![
                ty_deployment(a),
                ty_snapshot(a),
                ty_patch(a),
                ty_switch_cert(a),
            ]
        },
        register_godel_switch_sigs,
        mk_cs_rhs,
    )?;

    // 22. mkSwitchCert
    let mk_msc_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let n = ty_nat(a);
        let dep = ty_deployment(a);
        let snap = ty_snapshot(a);
        let pat = ty_patch(a);
        let vd = a.mk_fvar(0, dep);
        let vs = a.mk_fvar(1, snap);
        let vp = a.mk_fvar(2, pat);
        let vmig = a.mk_fvar(3, b);
        let vlb = a.mk_fvar(4, n);
        let vub = a.mk_fvar(5, n);
        let sid = mk_c0(a, C_SNAPSHOT_ID, &[vs]);
        let cur = mk_c0(a, C_SNAP_SEARCH_CURSOR, &[vs]);
        let hor = mk_c0(a, C_SNAP_REMAINING_FUEL, &[vs]);
        let ph = mk_c0(a, C_PATCH_HASH, &[vp]);
        let dig = mk_c0(a, C_COMPUTE_CERT_DIGEST, &[vd, vs, vp, vmig, vlb, vub]);
        let body = mk_c0(
            a,
            C_MK_SWITCH_CERT,
            &[sid, cur, hor, ph, vmig, vlb, vub, dig],
        );
        mk_lam_many(a, &[(0, dep), (1, snap), (2, pat), (3, b), (4, n), (5, n)], body)
    };
    let mk_switch_cert_fn_def = admit_or_reuse_def_const(
        core,
        C_MK_SWITCH_CERT_FN,
        0,
        register_godel_switch_sigs,
        mk_msc_rhs,
    )?;
    let mk_switch_cert_fn_unfold = admit_unfold_eq(
        core,
        C_MK_SWITCH_CERT_FN,
        0,
        mk_switch_cert_fn_def,
        |a| {
            let n = ty_nat(a);
            vec![
                ty_deployment(a),
                ty_snapshot(a),
                ty_patch(a),
                a.ty_bool(),
                n,
                n,
            ]
        },
        register_godel_switch_sigs,
        mk_msc_rhs,
    )?;

    Ok(GodelSwitchModelHashes {
        na,
        worker,
        policy,
        is_pk_rep_def,
        is_pk_rep_unfold,
        pk_bij,
        pk_wu_def,
        pk_wu_unfold,
        pk_psu_def,
        pk_psu_unfold,
        pk_case_def,
        pk_case_unfold,
        pk_case_wu,
        pk_case_psu,
        pk_cases,
        patch,
        snapshot,
        deployment,
        arm_bij,
        arm_rep_abs_eq,
        arm_install_def,
        arm_install_unfold,
        arm_continue_def,
        arm_case_def,
        arm_case_unfold,
        arm_case_install,
        arm_case_continue,
        arm_cases,
        dec_bij,
        dec_rep_abs_eq,
        dec_accept_def,
        dec_reject_def,
        dec_accept_neq_reject,
        dec_cases,
        cert,
        mix_nat_def,
        mix_nat_unfold,
        mix_list_def,
        mix_list_unfold,
        mix_list_nil,
        mix_list_cons,
        mix_nat_lt,
        mix_list_lt,
        mix_nat_inj_x,
        mix_nat_inj_acc,
        mix_list_inj_acc,
        hash_worker_def,
        hash_worker_unfold,
        hash_policy_def,
        hash_policy_unfold,
        snapshot_id_def,
        snapshot_id_unfold,
        patch_hash_def,
        patch_hash_unfold,
        compute_cert_digest_def,
        compute_cert_digest_unfold,
        eff_switch_check_cost_def,
        eff_switch_check_cost_unfold,
        patch_apply_cost_def,
        patch_apply_cost_unfold,
        policy_well_formed_def,
        policy_well_formed_unfold,
        policy_well_formed_bool_def,
        policy_well_formed_bool_unfold,
        safe_migration_def,
        safe_migration_unfold,
        safe_patch_bool_def,
        safe_patch_bool_unfold,
        frozen_jobs_def,
        frozen_jobs_unfold,
        apply_patch_state_def,
        apply_patch_state_unfold,
        apply_patch_snapshot_def,
        apply_patch_snapshot_unfold,
        eval_rollout_step_def,
        eval_rollout_step_unfold,
        eval_rollout_fuel_def,
        eval_rollout_fuel_unfold,
        eval_rollout_fuel_zero,
        eval_rollout_fuel_suc,
        eval_rollout_def,
        eval_rollout_unfold_def,
        rollout_value_def,
        rollout_value_unfold,
        authorize_def,
        authorize_unfold,
        check_switch_def,
        check_switch_unfold,
        mk_switch_cert_fn_def,
        mk_switch_cert_fn_unfold,
    })
}

// ============================================================================
// Layer 2.3: Core `GodelSwitch.lean` Theorems (#1–#13) & Archive-Native Gate Theorems
// ============================================================================

#[derive(Debug, Clone)]
pub struct GodelSwitchCoreTheorems {
    pub model: GodelSwitchModelHashes,

    /// #1 `policyWellFormedBool_eq_true_iff`
    pub policy_well_formed_bool_eq_true_iff: Hash,
    /// #2 `safePatchBool_eq_true_iff`
    pub safe_patch_bool_eq_true_iff: Hash,
    /// Helper: `evalRolloutFuel D s w pol cur 0 = frozenJobs D w 0`
    pub eval_rollout_fuel_zero_fuel: Hash,
    /// #3 `evalRolloutFuel_eq_of_ge`
    pub eval_rollout_fuel_eq_of_ge: Hash,
    /// Helper: `evalRollout D w pol cur fuel = evalRolloutStep D (evalRollout D) w pol cur fuel`
    pub eval_rollout_unfold_step: Hash,
    /// #4 `evalRollout_unfold` (exact expanded one-step recurrence)
    pub eval_rollout_unfold: Hash,
    /// #5 `checkSwitch_sound`
    pub check_switch_sound: Hash,
    /// #6 `checkSwitch_reject_stale_snapshot`
    pub check_switch_reject_stale_snapshot: Hash,
    /// #7 `checkSwitch_reject_stale_cursor`
    pub check_switch_reject_stale_cursor: Hash,
    /// #8 `checkSwitch_reject_stale_horizon`
    pub check_switch_reject_stale_horizon: Hash,
    /// #9 `checkSwitch_reject_patch_hash_mismatch`
    pub check_switch_reject_patch_hash_mismatch: Hash,
    /// #10 `checkSwitch_reject_forged_digest`
    pub check_switch_reject_forged_digest: Hash,
    /// #11 `checkSwitch_reject_unverified_migration`
    pub check_switch_reject_unverified_migration: Hash,
    /// #12 `checkSwitch_reject_unsafe_patch`
    pub check_switch_reject_unsafe_patch: Hash,
    /// #13 `checkSwitch_reject_tie_or_worse`
    pub check_switch_reject_tie_or_worse: Hash,

    /// Archive-native: `checkSwitch = accept -> rolloutValue(installNow p) > rolloutValue(continueCurrentPolicy)`
    pub switch_strict_improvement: Hash,
    /// Archive-native: `checkSwitch = accept -> Authorize ∧ ∀ arm ∈ {installNow p, continueCurrentPolicy}. rolloutValue arm <= rolloutValue (installNow p)`
    pub switch_gate_optimal: Hash,
}

fn ref_na_bool_eq_true_iff(tp: &mut TheoryProof<'_>, na: &NatArithHashes, p: TermId) -> Step {
    let b = tp.arena().ty_bool();
    let v0 = tp.arena_mut().mk_fvar(0, b);
    let ct = mk_c_true(tp.arena_mut());
    let lhs = tp.arena_mut().mk_eq_typed(b, v0, ct);
    let s = tp.arena_mut().mk_eq_typed(b, lhs, v0);
    let r = tp.ref_thm_concl(na.bool_eq_true_iff, s);
    tp.inst_term(r, vec![(0, b, p)])
}

fn ref_na_le_refl(tp: &mut TheoryProof<'_>, na: &NatArithHashes, x: TermId) -> Step {
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let s = mk_nat_le(tp.arena_mut(), v0, v0);
    let r = tp.ref_thm_concl(na.nat_le_refl, s);
    tp.inst_term(r, vec![(0, n, x)])
}

fn ref_na_le_trans(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    b: TermId,
    c: TermId,
    hab: Step,
    hbc: Step,
) -> Step {
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let v1 = tp.arena_mut().mk_fvar(1, n);
    let v2 = tp.arena_mut().mk_fvar(2, n);
    let p1 = mk_nat_le(tp.arena_mut(), v0, v1);
    let p2 = mk_nat_le(tp.arena_mut(), v1, v2);
    let p3 = mk_nat_le(tp.arena_mut(), v0, v2);
    let i2 = mk_c_imp(tp.arena_mut(), p2, p3);
    let s = mk_c_imp(tp.arena_mut(), p1, i2);
    let r = tp.ref_thm_concl(na.nat_le_trans, s);
    let inst = tp.inst_term(r, vec![(0, n, a), (1, n, b), (2, n, c)]);
    tp.mp_many(&na.nl.logic, inst, &[hab, hbc])
}

fn ref_na_le_lt_trans(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    b: TermId,
    c: TermId,
    hab: Step,
    hbc: Step,
) -> Step {
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let v1 = tp.arena_mut().mk_fvar(1, n);
    let v2 = tp.arena_mut().mk_fvar(2, n);
    let p1 = mk_nat_le(tp.arena_mut(), v0, v1);
    let p2 = mk_nat_lt(tp.arena_mut(), v1, v2);
    let p3 = mk_nat_lt(tp.arena_mut(), v0, v2);
    let i2 = mk_c_imp(tp.arena_mut(), p2, p3);
    let s = mk_c_imp(tp.arena_mut(), p1, i2);
    let r = tp.ref_thm_concl(na.nat_le_lt_trans, s);
    let inst = tp.inst_term(r, vec![(0, n, a), (1, n, b), (2, n, c)]);
    tp.mp_many(&na.nl.logic, inst, &[hab, hbc])
}

fn ref_na_lt_le_trans(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    b: TermId,
    c: TermId,
    hab: Step,
    hbc: Step,
) -> Step {
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let v1 = tp.arena_mut().mk_fvar(1, n);
    let v2 = tp.arena_mut().mk_fvar(2, n);
    let p1 = mk_nat_lt(tp.arena_mut(), v0, v1);
    let p2 = mk_nat_le(tp.arena_mut(), v1, v2);
    let p3 = mk_nat_lt(tp.arena_mut(), v0, v2);
    let i2 = mk_c_imp(tp.arena_mut(), p2, p3);
    let s = mk_c_imp(tp.arena_mut(), p1, i2);
    let r = tp.ref_thm_concl(na.nat_lt_le_trans, s);
    let inst = tp.inst_term(r, vec![(0, n, a), (1, n, b), (2, n, c)]);
    tp.mp_many(&na.nl.logic, inst, &[hab, hbc])
}

fn ref_na_le_suc_r(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    b: TermId,
    hab: Step,
) -> Step {
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let v1 = tp.arena_mut().mk_fvar(1, n);
    let sv1 = mk_nat_suc(tp.arena_mut(), v1);
    let p1 = mk_nat_le(tp.arena_mut(), v0, v1);
    let p2 = mk_nat_le(tp.arena_mut(), v0, sv1);
    let s = mk_c_imp(tp.arena_mut(), p1, p2);
    let r = tp.ref_thm_concl(na.nat_le_suc_r, s);
    let inst = tp.inst_term(r, vec![(0, n, a), (1, n, b)]);
    tp.mp(&na.nl.logic, inst, hab)
}

fn ref_na_lt_succ_le(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: TermId, b: TermId) -> Step {
    let bt = tp.arena().ty_bool();
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let v1 = tp.arena_mut().mk_fvar(1, n);
    let sv1 = mk_nat_suc(tp.arena_mut(), v1);
    let lhs = mk_nat_lt(tp.arena_mut(), v0, sv1);
    let rhs = mk_nat_le(tp.arena_mut(), v0, v1);
    let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
    let r = tp.ref_thm_concl(na.nat_lt_succ_le, s);
    tp.inst_term(r, vec![(0, n, a), (1, n, b)])
}

fn ref_na_sub_le(tp: &mut TheoryProof<'_>, na: &NatArithHashes, a: TermId, b: TermId) -> Step {
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let v1 = tp.arena_mut().mk_fvar(1, n);
    let sab = mk_nat_sub(tp.arena_mut(), v0, v1);
    let s = mk_nat_le(tp.arena_mut(), sab, v0);
    let r = tp.ref_thm_concl(na.nat_sub_le, s);
    tp.inst_term(r, vec![(0, n, a), (1, n, b)])
}

fn ref_na_sub_lt_of_pos_le(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    b: TermId,
    h_pos: Step,
    h_le: Step,
) -> Step {
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let v1 = tp.arena_mut().mk_fvar(1, n);
    let nz = mk_nat_zero(tp.arena_mut());
    let p1 = mk_nat_lt(tp.arena_mut(), nz, v1);
    let p2 = mk_nat_le(tp.arena_mut(), v1, v0);
    let sab = mk_nat_sub(tp.arena_mut(), v0, v1);
    let p3 = mk_nat_lt(tp.arena_mut(), sab, v0);
    let i2 = mk_c_imp(tp.arena_mut(), p2, p3);
    let s = mk_c_imp(tp.arena_mut(), p1, i2);
    let r = tp.ref_thm_concl(na.nat_sub_lt_of_pos_le, s);
    let inst = tp.inst_term(r, vec![(0, n, a), (1, n, b)]);
    tp.mp_many(&na.nl.logic, inst, &[h_pos, h_le])
}

/// Proves `0 < MAX (num 1) x`.
fn prove_max_one_pos(tp: &mut TheoryProof<'_>, na: &NatArithHashes, x: TermId) -> Step {
    let n = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, n);
    let nz = mk_nat_zero(tp.arena_mut());
    let s0 = mk_nat_suc(tp.arena_mut(), nz);
    let max_s0 = mk_nat_max(tp.arena_mut(), s0, v0);
    let s = mk_nat_lt(tp.arena_mut(), nz, max_s0);
    let r = tp.ref_thm_concl(na.nat_max_pos_l, s);
    let th_s0 = tp.inst_term(r, vec![(0, n, x)]);
    let s0_eq_1 = prove_nat_suc(tp, na, 0);
    let max_c = tp.arena_mut().mk_const0(C_NAT_MAX);
    let rx = tp.refl(x);
    let m_eq = tp.app2_eq(max_c, s0_eq_1, rx);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let r0 = tp.refl(nz);
    let lt_eq = tp.app2_eq(lt_c, r0, m_eq);
    tp.eq_mp(lt_eq, th_s0)
}

fn ref_check_switch_unfold(
    tp: &mut TheoryProof<'_>,
    m: &GodelSwitchModelHashes,
    vd: TermId,
    vs: TermId,
    vp: TermId,
    vc: TermId,
) -> (Step, TermId, [TermId; 7]) {
    let dep = ty_deployment(tp.arena_mut());
    let snap = ty_snapshot(tp.arena_mut());
    let pat = ty_patch(tp.arena_mut());
    let cert_ty = ty_switch_cert(tp.arena_mut());
    let dec = ty_switch_decision(tp.arena_mut());
    let n = ty_nat(tp.arena_mut());

    let build_parts = |a: &mut HolArena, d: TermId, s: TermId, p: TermId, c: TermId| {
        let exp_sid = mk_c0(a, C_CERT_EXPECTED_SNAPSHOT_ID, &[c]);
        let sid = mk_c0(a, C_SNAPSHOT_ID, &[s]);
        let snap_ok = a.mk_eq_typed(n, exp_sid, sid);

        let exp_cur = mk_c0(a, C_CERT_EXPECTED_CURSOR, &[c]);
        let cur = mk_c0(a, C_SNAP_SEARCH_CURSOR, &[s]);
        let cur_ok = a.mk_eq_typed(n, exp_cur, cur);

        let exp_hor = mk_c0(a, C_CERT_EXPECTED_HORIZON, &[c]);
        let hor = mk_c0(a, C_SNAP_REMAINING_FUEL, &[s]);
        let hor_ok = a.mk_eq_typed(n, exp_hor, hor);

        let c_ph = mk_c0(a, C_CERT_PATCH_HASH, &[c]);
        let ph = mk_c0(a, C_PATCH_HASH, &[p]);
        let patch_ok = a.mk_eq_typed(n, c_ph, ph);

        let c_mig = mk_c0(a, C_CERT_MIGRATION_VERIFIED, &[c]);
        let c_lb = mk_c0(a, C_CERT_PROVEN_INSTALL_LB, &[c]);
        let c_ub = mk_c0(a, C_CERT_PROVEN_CONTINUE_UB, &[c]);
        let c_dig = mk_c0(a, C_CERT_DIGEST, &[c]);
        let exp_dig = mk_c0(a, C_COMPUTE_CERT_DIGEST, &[d, s, p, c_mig, c_lb, c_ub]);
        let dig_ok = a.mk_eq_typed(n, c_dig, exp_dig);

        let aw = mk_c0(a, C_SNAP_ACTIVE_WORKER, &[s]);
        let spb = mk_c0(a, C_SAFE_PATCH_BOOL, &[d, aw, p]);
        let safety_ok = mk_c_and(a, c_mig, spb);

        let arm_inst = mk_c0(a, C_ARM_INSTALL_NOW, &[p]);
        let arm_cont = a.mk_const0(C_ARM_CONTINUE_CURRENT);
        let inst_val = mk_c0(a, C_ROLLOUT_VALUE, &[d, s, arm_inst]);
        let cont_val = mk_c0(a, C_ROLLOUT_VALUE, &[d, s, arm_cont]);
        let b1 = mk_nat_le(a, c_lb, inst_val);
        let b2 = mk_nat_le(a, cont_val, c_ub);
        let b3 = mk_nat_lt(a, c_ub, c_lb);
        let b12 = mk_c_and(a, b1, b2);
        let bounds_ok = mk_c_and(a, b12, b3);

        let g1 = mk_c_and(a, snap_ok, cur_ok);
        let g2 = mk_c_and(a, g1, hor_ok);
        let g3 = mk_c_and(a, g2, patch_ok);
        let g4 = mk_c_and(a, g3, dig_ok);
        let g5 = mk_c_and(a, g4, safety_ok);
        let all_ok = mk_c_and(a, g5, bounds_ok);
        let acc = a.mk_const0(C_DEC_ACCEPT);
        let rej = a.mk_const0(C_DEC_REJECT);
        let rhs = mk_c_cond(a, dec, all_ok, acc, rej);
        (
            rhs,
            all_ok,
            [snap_ok, cur_ok, hor_ok, patch_ok, dig_ok, safety_ok, bounds_ok],
        )
    };

    let z0 = tp.arena_mut().mk_fvar(0, dep);
    let z1 = tp.arena_mut().mk_fvar(1, snap);
    let z2 = tp.arena_mut().mk_fvar(2, pat);
    let z3 = tp.arena_mut().mk_fvar(3, cert_ty);
    let lhs_s = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[z0, z1, z2, z3]);
    let (rhs_s, _, _) = build_parts(tp.arena_mut(), z0, z1, z2, z3);
    let schema = tp.arena_mut().mk_eq_typed(dec, lhs_s, rhs_s);
    let r = tp.ref_thm_concl(m.check_switch_unfold, schema);
    let inst = tp.inst_term(r, vec![(0, dep, vd), (1, snap, vs), (2, pat, vp), (3, cert_ty, vc)]);
    let (_, all_ok, parts) = build_parts(tp.arena_mut(), vd, vs, vp, vc);
    (inst, all_ok, parts)
}

pub fn admit_godel_switch_core_theorems(
    core: &mut Core,
) -> Result<GodelSwitchCoreTheorems, CoreError> {
    let m = admit_godel_switch_model(core)?;
    let na = &m.na;
    let l = na.nl.logic;

    // #1 policyWellFormedBool_eq_true_iff: (policyWellFormedBool pol = TRUE) = PolicyWellFormed pol
    let policy_well_formed_bool_eq_true_iff = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let n = ty_nat(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let vp = tp.arena_mut().mk_fvar(0, pol);
        let nz = mk_nat_zero(tp.arena_mut());
        let sc = mk_c0(tp.arena_mut(), C_POLICY_STEP_COST, &[vp]);
        let c1 = mk_nat_lt(tp.arena_mut(), nz, sc);
        let pw = mk_c0(tp.arena_mut(), C_POLICY_PRIOR_WEIGHTS, &[vp]);
        let po = mk_c0(tp.arena_mut(), C_POLICY_ORDER, &[vp]);
        let lw = mk_list_len(tp.arena_mut(), n, pw);
        let lo = mk_list_len(tp.arena_mut(), n, po);
        let c2 = tp.arena_mut().mk_eq_typed(n, lw, lo);
        let body = mk_c_and(tp.arena_mut(), c1, c2);
        let lhs_b = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[vp]);
        let lhs_p = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED, &[vp]);
        let sb = tp.arena_mut().mk_eq_typed(b, lhs_b, body);
        let sp = tp.arena_mut().mk_eq_typed(b, lhs_p, body);
        let ub = tp.ref_thm_concl(m.policy_well_formed_bool_unfold, sb);
        let up = tp.ref_thm_concl(m.policy_well_formed_unfold, sp);
        let sup = tp.sym(up);
        let eq_bp = tp.trans(ub, sup);
        let iff = ref_na_bool_eq_true_iff(tp, na, lhs_b);
        tp.trans(iff, eq_bp)
    })?;

    // #2 safePatchBool_eq_true_iff:
    //    (safePatchBool D (SNAP_ACTIVE_WORKER s) p = TRUE) = SafeMigrationAndBehavior D s p
    let safe_patch_bool_eq_true_iff = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let n = ty_nat(tp.arena_mut());
        let w = ty_worker(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let op = ty_option(tp.arena_mut(), pol);
        let pk_ty = ty_patch_kind(tp.arena_mut());
        let dep = ty_deployment(tp.arena_mut());
        let snap = ty_snapshot(tp.arena_mut());
        let pat = ty_patch(tp.arena_mut());
        let ct = mk_c_true(tp.arena_mut());
        let nz = mk_nat_zero(tp.arena_mut());

        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vs = tp.arena_mut().mk_fvar(1, snap);
        let vp = tp.arena_mut().mk_fvar(2, pat);
        let act_w = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_WORKER, &[vs]);
        let sbeh = mk_c0(tp.arena_mut(), C_DEP_SPEC_BEHAVIOR_ID, &[vd]);
        let pk = mk_c0(tp.arena_mut(), C_PATCH_KIND, &[vp]);

        let spb_tm = mk_c0(tp.arena_mut(), C_SAFE_PATCH_BOOL, &[vd, act_w, vp]);
        let smb_tm = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[vd, vs, vp]);

        // Unfold safePatchBool & SafeMigrationAndBehavior
        let f_wu_spb = {
            let vnw = tp.arena_mut().mk_fvar(3, w);
            let vmig = tp.arena_mut().mk_fvar(4, n);
            let vnp = tp.arena_mut().mk_fvar(5, op);
            let nw_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[vnw]);
            let c1 = tp.arena_mut().mk_eq_typed(n, nw_beh, sbeh);
            let nw_cost = mk_c0(tp.arena_mut(), C_WORKER_COST_PER_JOB, &[vnw]);
            let c2 = mk_nat_lt(tp.arena_mut(), nz, nw_cost);
            let act_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[act_w]);
            let nw_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[vnw]);
            let vm_fn = mk_c0(tp.arena_mut(), C_DEP_VALID_MIGRATION, &[vd]);
            let c3 = mk_app3(tp.arena_mut(), vm_fn, act_sch, nw_sch, vmig);
            let zpol = tp.arena_mut().mk_fvar(6, pol);
            let pwf_z = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[zpol]);
            let lam_z = mk_lam(tp.arena_mut(), 6, pol, pwf_z);
            let c4 = mk_opt_case(tp.arena_mut(), pol, b, vnp, ct, lam_z);
            let c12 = mk_c_and(tp.arena_mut(), c1, c2);
            let c123 = mk_c_and(tp.arena_mut(), c12, c3);
            let body = mk_c_and(tp.arena_mut(), c123, c4);
            mk_lam_many(tp.arena_mut(), &[(3, w), (4, n), (5, op)], body)
        };
        let f_psu_spb = {
            let vnp2 = tp.arena_mut().mk_fvar(7, pol);
            let w_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[act_w]);
            let p1 = tp.arena_mut().mk_eq_typed(n, w_beh, sbeh);
            let p2 = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[vnp2]);
            let body = mk_c_and(tp.arena_mut(), p1, p2);
            mk_lam(tp.arena_mut(), 7, pol, body)
        };
        let spb_u = {
            let zd = tp.arena_mut().mk_fvar(0, dep);
            let zw = tp.arena_mut().mk_fvar(1, w);
            let zp = tp.arena_mut().mk_fvar(2, pat);
            let zpk = mk_c0(tp.arena_mut(), C_PATCH_KIND, &[zp]);
            let zsbeh = mk_c0(tp.arena_mut(), C_DEP_SPEC_BEHAVIOR_ID, &[zd]);
            let vnw = tp.arena_mut().mk_fvar(3, w);
            let vmig = tp.arena_mut().mk_fvar(4, n);
            let vnp = tp.arena_mut().mk_fvar(5, op);
            let nw_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[vnw]);
            let c1 = tp.arena_mut().mk_eq_typed(n, nw_beh, zsbeh);
            let nw_cost = mk_c0(tp.arena_mut(), C_WORKER_COST_PER_JOB, &[vnw]);
            let c2 = mk_nat_lt(tp.arena_mut(), nz, nw_cost);
            let act_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[zw]);
            let nw_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[vnw]);
            let vm_fn = mk_c0(tp.arena_mut(), C_DEP_VALID_MIGRATION, &[zd]);
            let c3 = mk_app3(tp.arena_mut(), vm_fn, act_sch, nw_sch, vmig);
            let zpol = tp.arena_mut().mk_fvar(6, pol);
            let pwf_z = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[zpol]);
            let lam_z = mk_lam(tp.arena_mut(), 6, pol, pwf_z);
            let c4 = mk_opt_case(tp.arena_mut(), pol, b, vnp, ct, lam_z);
            let c12 = mk_c_and(tp.arena_mut(), c1, c2);
            let c123 = mk_c_and(tp.arena_mut(), c12, c3);
            let body = mk_c_and(tp.arena_mut(), c123, c4);
            let fw = mk_lam_many(tp.arena_mut(), &[(3, w), (4, n), (5, op)], body);
            let vnp2 = tp.arena_mut().mk_fvar(7, pol);
            let w_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[zw]);
            let p1 = tp.arena_mut().mk_eq_typed(n, w_beh, zsbeh);
            let p2 = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[vnp2]);
            let pb = mk_c_and(tp.arena_mut(), p1, p2);
            let fp = mk_lam(tp.arena_mut(), 7, pol, pb);
            let rhs = mk_pk_case(tp.arena_mut(), b, zpk, fw, fp);
            let lhs = mk_c0(tp.arena_mut(), C_SAFE_PATCH_BOOL, &[zd, zw, zp]);
            let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
            let r = tp.ref_thm_concl(m.safe_patch_bool_unfold, s);
            tp.inst_term(r, vec![(0, dep, vd), (1, w, act_w), (2, pat, vp)])
        };

        let f_wu_smb = {
            let vnw = tp.arena_mut().mk_fvar(3, w);
            let vmig = tp.arena_mut().mk_fvar(4, n);
            let vnp = tp.arena_mut().mk_fvar(5, op);
            let nw_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[vnw]);
            let c1 = tp.arena_mut().mk_eq_typed(n, nw_beh, sbeh);
            let nw_cost = mk_c0(tp.arena_mut(), C_WORKER_COST_PER_JOB, &[vnw]);
            let c2 = mk_nat_lt(tp.arena_mut(), nz, nw_cost);
            let act_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[act_w]);
            let nw_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[vnw]);
            let vm_fn = mk_c0(tp.arena_mut(), C_DEP_VALID_MIGRATION, &[vd]);
            let vm_res = mk_app3(tp.arena_mut(), vm_fn, act_sch, nw_sch, vmig);
            let c3 = tp.arena_mut().mk_eq_typed(b, vm_res, ct);
            let zpol = tp.arena_mut().mk_fvar(6, pol);
            let some_z = mk_some(tp.arena_mut(), pol, zpol);
            let h_np = tp.arena_mut().mk_eq_typed(op, vnp, some_z);
            let pwf_z = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED, &[zpol]);
            let imp_z = mk_c_imp(tp.arena_mut(), h_np, pwf_z);
            let c4 = mk_c_forall(tp.arena_mut(), 6, pol, imp_z);
            let c34 = mk_c_and(tp.arena_mut(), c3, c4);
            let c234 = mk_c_and(tp.arena_mut(), c2, c34);
            let body = mk_c_and(tp.arena_mut(), c1, c234);
            mk_lam_many(tp.arena_mut(), &[(3, w), (4, n), (5, op)], body)
        };
        let f_psu_smb = {
            let vnp2 = tp.arena_mut().mk_fvar(7, pol);
            let aw_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[act_w]);
            let p1 = tp.arena_mut().mk_eq_typed(n, aw_beh, sbeh);
            let p2 = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED, &[vnp2]);
            let body = mk_c_and(tp.arena_mut(), p1, p2);
            mk_lam(tp.arena_mut(), 7, pol, body)
        };
        let smb_u = {
            let rhs = mk_pk_case(tp.arena_mut(), b, pk, f_wu_smb, f_psu_smb);
            let s = tp.arena_mut().mk_eq_typed(b, smb_tm, rhs);
            tp.ref_thm_concl(m.safe_migration_unfold, s)
        };

        let ref_pwf_iff = |tp: &mut TheoryProof<'_>, pol_tm: TermId| -> Step {
            let zp = tp.arena_mut().mk_fvar(0, pol);
            let lb = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[zp]);
            let eq_t = tp.arena_mut().mk_eq_typed(b, lb, ct);
            let lp = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED, &[zp]);
            let s = tp.arena_mut().mk_eq_typed(b, eq_t, lp);
            let r = tp.ref_thm_concl(policy_well_formed_bool_eq_true_iff, s);
            tp.inst_term(r, vec![(0, pol, pol_tm)])
        };

        // Prove `spb_tm = smb_tm`, then prepend `bool_eq_true_iff`!
        let cases = {
            let zpk = tp.arena_mut().mk_fvar(0, pk_ty);
            let zw = tp.arena_mut().mk_fvar(1, w);
            let zm = tp.arena_mut().mk_fvar(2, n);
            let znp = tp.arena_mut().mk_fvar(3, op);
            let zpol = tp.arena_mut().mk_fvar(4, pol);
            let wu_z = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[zw, zm, znp]);
            let eq_wu = tp.arena_mut().mk_eq_typed(pk_ty, zpk, wu_z);
            let ex3 = mk_c_exists(tp.arena_mut(), 3, op, eq_wu);
            let ex2 = mk_c_exists(tp.arena_mut(), 2, n, ex3);
            let ex_wu = mk_c_exists(tp.arena_mut(), 1, w, ex2);
            let psu_z = mk_c0(tp.arena_mut(), C_PK_POLICY_SELF_UPGRADE, &[zpol]);
            let eq_psu = tp.arena_mut().mk_eq_typed(pk_ty, zpk, psu_z);
            let ex_psu = mk_c_exists(tp.arena_mut(), 4, pol, eq_psu);
            let s = mk_c_or(tp.arena_mut(), ex_wu, ex_psu);
            let r = tp.ref_thm_concl(m.pk_cases, s);
            tp.inst_term(r, vec![(0, pk_ty, pk)])
        };

        let f_wu_ty = ty_fun_many(tp.arena_mut(), &[w, n, op], b);
        let f_psu_ty = tp.arena_mut().ty_fun(pol, b);
        let pkc_c = tp.arena_mut().mk_const(C_PK_CASE, vec![b]);

        // Case 1: pk = workerUpgrade nw mig np
        let vw = tp.arena_mut().mk_fvar(11, w);
        let vm = tp.arena_mut().mk_fvar(12, n);
        let vnp = tp.arena_mut().mk_fvar(13, op);
        let wu_tm = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[vw, vm, vnp]);
        let h_wu = tp.arena_mut().mk_eq_typed(pk_ty, pk, wu_tm);
        let ex_wu_tm = {
            let e3 = mk_c_exists(tp.arena_mut(), 13, op, h_wu);
            let e2 = mk_c_exists(tp.arena_mut(), 12, n, e3);
            mk_c_exists(tp.arena_mut(), 11, w, e2)
        };
        let case_wu = {
            let a_ex_wu = tp.assume(ex_wu_tm);
            let a_wu = tp.assume(h_wu);
            let r_fw1 = tp.refl(f_wu_spb);
            let r_fp1 = tp.refl(f_psu_spb);
            let e_spb1 = tp.app_many_eq(pkc_c, &[a_wu, r_fw1, r_fp1]);
            let pkw_r = {
                let tv0 = tp.arena_mut().ty_var(0);
                let zfw_ty = ty_fun_many(tp.arena_mut(), &[w, n, op], tv0);
                let zfp_ty = tp.arena_mut().ty_fun(pol, tv0);
                let zw = tp.arena_mut().mk_fvar(0, w);
                let zm = tp.arena_mut().mk_fvar(1, n);
                let znp = tp.arena_mut().mk_fvar(2, op);
                let zfw = tp.arena_mut().mk_fvar(3, zfw_ty);
                let zfp = tp.arena_mut().mk_fvar(4, zfp_ty);
                let zwu = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[zw, zm, znp]);
                let lhs = mk_pk_case(tp.arena_mut(), tv0, zwu, zfw, zfp);
                let rhs = mk_app3(tp.arena_mut(), zfw, zw, zm, znp);
                let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
                let r = tp.ref_thm_concl(m.pk_case_wu, s);
                tp.inst_type(r, vec![(0, b)])
            };
            let pkw1 = tp.inst_term(
                pkw_r,
                vec![
                    (0, w, vw),
                    (1, n, vm),
                    (2, op, vnp),
                    (3, f_wu_ty, f_wu_spb),
                    (4, f_psu_ty, f_psu_spb),
                ],
            );
            let b_spb = tp.beta_n(f_wu_spb, &[vw, vm, vnp]);
            let spb_red = tp.trans_chain(&[spb_u, e_spb1, pkw1, b_spb]);

            let r_fw2 = tp.refl(f_wu_smb);
            let r_fp2 = tp.refl(f_psu_smb);
            let e_smb1 = tp.app_many_eq(pkc_c, &[a_wu, r_fw2, r_fp2]);
            let pkw2 = tp.inst_term(
                pkw_r,
                vec![
                    (0, w, vw),
                    (1, n, vm),
                    (2, op, vnp),
                    (3, f_wu_ty, f_wu_smb),
                    (4, f_psu_ty, f_psu_smb),
                ],
            );
            let b_smb = tp.beta_n(f_wu_smb, &[vw, vm, vnp]);
            let smb_red = tp.trans_chain(&[smb_u, e_smb1, pkw2, b_smb]);

            let (_, _, spb_body) = tp.arena().dest_eq(spb_red.concl).unwrap();
            let (_, _, smb_body) = tp.arena().dest_eq(smb_red.concl).unwrap();

            // Helper: prove opt_case(vnp, TRUE, \p. PWF_BOOL p) = (∀ p. vnp = SOME p -> PWF p)
            let lam_pwfb = {
                let zpol = tp.arena_mut().mk_fvar(6, pol);
                let pwf_z = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[zpol]);
                mk_lam(tp.arena_mut(), 6, pol, pwf_z)
            };
            let oc_tm = mk_opt_case(tp.arena_mut(), pol, b, vnp, ct, lam_pwfb);
            let all_tm = {
                let zpol = tp.arena_mut().mk_fvar(6, pol);
                let some_z = mk_some(tp.arena_mut(), pol, zpol);
                let h_np = tp.arena_mut().mk_eq_typed(op, vnp, some_z);
                let pwf_z = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED, &[zpol]);
                let imp_z = mk_c_imp(tp.arena_mut(), h_np, pwf_z);
                mk_c_forall(tp.arena_mut(), 6, pol, imp_z)
            };
            let oc_eq_all = {
                // Forward: oc_tm -> all_tm
                let a_oc = tp.assume(oc_tm);
                let zpol = tp.arena_mut().mk_fvar(16, pol);
                let some_z = mk_some(tp.arena_mut(), pol, zpol);
                let h_eq = tp.arena_mut().mk_eq_typed(op, vnp, some_z);
                let a_eq = tp.assume(h_eq);
                let oc_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![pol, b]);
                let r_ct = tp.refl(ct);
                let r_lam = tp.refl(lam_pwfb);
                let e_oc = tp.app_many_eq(oc_c, &[a_eq, r_ct, r_lam]);
                let ocs = {
                    let tv0 = tp.arena_mut().ty_var(0);
                    let tv1 = tp.arena_mut().ty_var(1);
                    let f01 = tp.arena_mut().ty_fun(tv0, tv1);
                    let zx = tp.arena_mut().mk_fvar(0, tv0);
                    let zn = tp.arena_mut().mk_fvar(1, tv1);
                    let zs = tp.arena_mut().mk_fvar(2, f01);
                    let sx = mk_some(tp.arena_mut(), tv0, zx);
                    let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, sx, zn, zs);
                    let rhs = tp.arena_mut().mk_app(zs, zx);
                    let s = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
                    let r = tp.ref_thm_concl(na.opt_case_some, s);
                    let rt = tp.inst_type(r, vec![(0, pol), (1, b)]);
                    let pb_ty = tp.arena_mut().ty_fun(pol, b);
                    tp.inst_term(rt, vec![(0, pol, zpol), (1, b, ct), (2, pb_ty, lam_pwfb)])
                };
                let b_lam = tp.beta(lam_pwfb, zpol);
                let t_all = tp.trans_chain(&[e_oc, ocs, b_lam]);
                let th_pwfb = tp.eq_mp(t_all, a_oc);
                let pwfb_t = eq_to_true_step(tp, &l, th_pwfb);
                let iff = ref_pwf_iff(tp, zpol);
                let th_pwf = tp.eq_mp(iff, pwfb_t);
                let imp = tp.disch(&l, h_eq, th_pwf);
                let fwd = tp.forall_intro(&l, 16, pol, imp);

                // Backward: all_tm -> oc_tm (split vnp via opt_cases)
                let a_all = tp.assume(all_tm);
                let oc_cases = {
                    let tv0 = tp.arena_mut().ty_var(0);
                    let o0 = ty_option(tp.arena_mut(), tv0);
                    let vo = tp.arena_mut().mk_fvar(0, o0);
                    let vx = tp.arena_mut().mk_fvar(1, tv0);
                    let nn = mk_none(tp.arena_mut(), tv0);
                    let sx = mk_some(tp.arena_mut(), tv0, vx);
                    let e1 = tp.arena_mut().mk_eq_typed(o0, vo, nn);
                    let e2 = tp.arena_mut().mk_eq_typed(o0, vo, sx);
                    let ex = mk_c_exists(tp.arena_mut(), 1, tv0, e2);
                    let s = mk_c_or(tp.arena_mut(), e1, ex);
                    let r = tp.ref_thm_concl(na.opt_cases, s);
                    let rt = tp.inst_type(r, vec![(0, pol)]);
                    tp.inst_term(rt, vec![(0, op, vnp)])
                };
                let nn = mk_none(tp.arena_mut(), pol);
                let h_n = tp.arena_mut().mk_eq_typed(op, vnp, nn);
                let b_none = {
                    let a_n = tp.assume(h_n);
                    let e1 = tp.app_many_eq(oc_c, &[a_n, r_ct, r_lam]);
                    let ocn = {
                        let tv0 = tp.arena_mut().ty_var(0);
                        let tv1 = tp.arena_mut().ty_var(1);
                        let f01 = tp.arena_mut().ty_fun(tv0, tv1);
                        let zn = tp.arena_mut().mk_fvar(0, tv1);
                        let zs = tp.arena_mut().mk_fvar(1, f01);
                        let nn0 = mk_none(tp.arena_mut(), tv0);
                        let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, nn0, zn, zs);
                        let s = tp.arena_mut().mk_eq_typed(tv1, lhs, zn);
                        let r = tp.ref_thm_concl(na.opt_case_none, s);
                        let rt = tp.inst_type(r, vec![(0, pol), (1, b)]);
                        let pb_ty = tp.arena_mut().ty_fun(pol, b);
                        tp.inst_term(rt, vec![(0, b, ct), (1, pb_ty, lam_pwfb)])
                    };
                    let eq_t = tp.trans(e1, ocn);
                    let th_t = tp.truth(&l);
                    let th_oc = tp.eq_mp_rev(eq_t, th_t);
                    tp.disch(&l, h_n, th_oc)
                };
                let h_s = tp.arena_mut().mk_eq_typed(op, vnp, some_z);
                let ex_s = mk_c_exists(tp.arena_mut(), 16, pol, h_s);
                let b_some = {
                    let a_exs = tp.assume(ex_s);
                    let a_s = tp.assume(h_s);
                    let imp_z = tp.forall_elim(&l, a_all, zpol);
                    let th_pwf = tp.mp(&l, imp_z, a_s);
                    let iff = ref_pwf_iff(tp, zpol);
                    let pwfb_t = tp.eq_mp_rev(iff, th_pwf);
                    let th_t = tp.truth(&l);
                    let th_pwfb = tp.eq_mp_rev(pwfb_t, th_t);
                    let e1 = tp.app_many_eq(oc_c, &[a_s, r_ct, r_lam]);
                    let ocs = {
                        let tv0 = tp.arena_mut().ty_var(0);
                        let tv1 = tp.arena_mut().ty_var(1);
                        let f01 = tp.arena_mut().ty_fun(tv0, tv1);
                        let zx = tp.arena_mut().mk_fvar(0, tv0);
                        let zn = tp.arena_mut().mk_fvar(1, tv1);
                        let zs = tp.arena_mut().mk_fvar(2, f01);
                        let sx = mk_some(tp.arena_mut(), tv0, zx);
                        let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, sx, zn, zs);
                        let rhs = tp.arena_mut().mk_app(zs, zx);
                        let s = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
                        let r = tp.ref_thm_concl(na.opt_case_some, s);
                        let rt = tp.inst_type(r, vec![(0, pol), (1, b)]);
                        let pb_ty = tp.arena_mut().ty_fun(pol, b);
                        tp.inst_term(rt, vec![(0, pol, zpol), (1, b, ct), (2, pb_ty, lam_pwfb)])
                    };
                    let b_lam = tp.beta(lam_pwfb, zpol);
                    let eq_p = tp.trans_chain(&[e1, ocs, b_lam]);
                    let th_oc = tp.eq_mp_rev(eq_p, th_pwfb);
                    let elim = tp.exists_elim(&l, a_exs, 16, pol, th_oc);
                    tp.disch(&l, ex_s, elim)
                };
                let bwd = tp.or_elim(&l, oc_cases, b_none, b_some);
                tp.deduct(bwd, fwd)
            };

            // Forward: spb_body -> smb_body
            let a_spb = tp.assume(spb_body);
            let p123 = tp.conj_l(&l, a_spb);
            let p4_oc = tp.conj_r(&l, a_spb);
            let p12 = tp.conj_l(&l, p123);
            let p3_raw = tp.conj_r(&l, p123);
            let p1 = tp.conj_l(&l, p12);
            let p2 = tp.conj_r(&l, p12);
            let p3 = eq_to_true_step(tp, &l, p3_raw);
            let p4 = tp.eq_mp(oc_eq_all, p4_oc);
            let q34 = tp.conj(&l, p3, p4);
            let q234 = tp.conj(&l, p2, q34);
            let fwd_body = tp.conj(&l, p1, q234);

            // Backward: smb_body -> spb_body
            let a_smb = tp.assume(smb_body);
            let r1 = tp.conj_l(&l, a_smb);
            let r234 = tp.conj_r(&l, a_smb);
            let r2 = tp.conj_l(&l, r234);
            let r34 = tp.conj_r(&l, r234);
            let r3_t = tp.conj_l(&l, r34);
            let r4_all = tp.conj_r(&l, r34);
            let th_t = tp.truth(&l);
            let r3 = tp.eq_mp_rev(r3_t, th_t);
            let r4 = tp.eq_mp_rev(oc_eq_all, r4_all);
            let s12 = tp.conj(&l, r1, r2);
            let s123 = tp.conj(&l, s12, r3);
            let bwd_body = tp.conj(&l, s123, r4);

            let body_eq = tp.deduct(bwd_body, fwd_body);
            let s_smb_red = tp.sym(smb_red);
            let eq_top = tp.trans_chain(&[spb_red, body_eq, s_smb_red]);

            // Eliminate 3 existentials
            let e3_tm = mk_c_exists(tp.arena_mut(), 13, op, h_wu);
            let e2_tm = mk_c_exists(tp.arena_mut(), 12, n, e3_tm);
            let a_e2 = tp.assume(e2_tm);
            let a_e3 = tp.assume(e3_tm);
            let el3 = tp.exists_elim(&l, a_e3, 13, op, eq_top);
            let el2 = tp.exists_elim(&l, a_e2, 12, n, el3);
            let el1 = tp.exists_elim(&l, a_ex_wu, 11, w, el2);
            tp.disch(&l, ex_wu_tm, el1)
        };

        // Case 2: pk = policySelfUpgrade pol2
        let vpol2 = tp.arena_mut().mk_fvar(14, pol);
        let psu_tm = mk_c0(tp.arena_mut(), C_PK_POLICY_SELF_UPGRADE, &[vpol2]);
        let h_psu = tp.arena_mut().mk_eq_typed(pk_ty, pk, psu_tm);
        let ex_psu_tm = mk_c_exists(tp.arena_mut(), 14, pol, h_psu);
        let case_psu = {
            let a_ex_psu = tp.assume(ex_psu_tm);
            let a_psu = tp.assume(h_psu);
            let pkp_r = {
                let tv0 = tp.arena_mut().ty_var(0);
                let zfw_ty = ty_fun_many(tp.arena_mut(), &[w, n, op], tv0);
                let zfp_ty = tp.arena_mut().ty_fun(pol, tv0);
                let zpol = tp.arena_mut().mk_fvar(0, pol);
                let zfw = tp.arena_mut().mk_fvar(1, zfw_ty);
                let zfp = tp.arena_mut().mk_fvar(2, zfp_ty);
                let zpsu = mk_c0(tp.arena_mut(), C_PK_POLICY_SELF_UPGRADE, &[zpol]);
                let lhs = mk_pk_case(tp.arena_mut(), tv0, zpsu, zfw, zfp);
                let rhs = tp.arena_mut().mk_app(zfp, zpol);
                let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
                let r = tp.ref_thm_concl(m.pk_case_psu, s);
                tp.inst_type(r, vec![(0, b)])
            };
            let r_fw1 = tp.refl(f_wu_spb);
            let r_fp1 = tp.refl(f_psu_spb);
            let e_spb1 = tp.app_many_eq(pkc_c, &[a_psu, r_fw1, r_fp1]);
            let pkp1 = tp.inst_term(
                pkp_r,
                vec![(0, pol, vpol2), (1, f_wu_ty, f_wu_spb), (2, f_psu_ty, f_psu_spb)],
            );
            let b_spb = tp.beta(f_psu_spb, vpol2);
            let spb_red = tp.trans_chain(&[spb_u, e_spb1, pkp1, b_spb]);

            let r_fw2 = tp.refl(f_wu_smb);
            let r_fp2 = tp.refl(f_psu_smb);
            let e_smb1 = tp.app_many_eq(pkc_c, &[a_psu, r_fw2, r_fp2]);
            let pkp2 = tp.inst_term(
                pkp_r,
                vec![(0, pol, vpol2), (1, f_wu_ty, f_wu_smb), (2, f_psu_ty, f_psu_smb)],
            );
            let b_smb = tp.beta(f_psu_smb, vpol2);
            let smb_red = tp.trans_chain(&[smb_u, e_smb1, pkp2, b_smb]);

            let pwfb_tm = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[vpol2]);
            let iff_b = ref_na_bool_eq_true_iff(tp, na, pwfb_tm);
            let s_iff_b = tp.sym(iff_b);
            let iff_p = ref_pwf_iff(tp, vpol2);
            let pwf_eq = tp.trans(s_iff_b, iff_p);
            let aw_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[act_w]);
            let eq_beh = tp.arena_mut().mk_eq_typed(n, aw_beh, sbeh);
            let r_beh = tp.refl(eq_beh);
            let and_c = tp.arena_mut().mk_const0(C_AND);
            let body_eq = tp.app2_eq(and_c, r_beh, pwf_eq);
            let s_smb_red = tp.sym(smb_red);
            let eq_top = tp.trans_chain(&[spb_red, body_eq, s_smb_red]);
            let elim = tp.exists_elim(&l, a_ex_psu, 14, pol, eq_top);
            tp.disch(&l, ex_psu_tm, elim)
        };

        let spb_eq_smb = tp.or_elim(&l, cases, case_wu, case_psu);
        let iff = ref_na_bool_eq_true_iff(tp, na, spb_tm);
        tp.trans(iff, spb_eq_smb)
    })?;

    // Helper: eval_rollout_fuel_zero_fuel:
    //   EVAL_ROLLOUT_FUEL D s w pol cur 0 = FROZEN_JOBS D w 0
    let eval_rollout_fuel_zero_fuel = admit_thm_gs(core, |tp| {
        let dep = ty_deployment(tp.arena_mut());
        let w = ty_worker(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vs = tp.arena_mut().mk_fvar(1, n);
        let vw = tp.arena_mut().mk_fvar(2, w);
        let vpol = tp.arena_mut().mk_fvar(3, pol);
        let vcur = tp.arena_mut().mk_fvar(4, n);
        let nz = mk_nat_zero(tp.arena_mut());
        let frz0 = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[vd, vw, nz]);

        let cases = {
            let z0 = tp.arena_mut().mk_fvar(0, n);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let sz1 = mk_nat_suc(tp.arena_mut(), z1);
            let e1 = tp.arena_mut().mk_eq_typed(n, z0, nz);
            let e2 = tp.arena_mut().mk_eq_typed(n, z0, sz1);
            let ex = mk_c_exists(tp.arena_mut(), 1, n, e2);
            let s = mk_c_or(tp.arena_mut(), e1, ex);
            let r = tp.ref_thm_concl(na.nat_cases_zero_or_suc, s);
            tp.inst_term(r, vec![(0, n, vs)])
        };
        let erf_c = tp.arena_mut().mk_const0(C_EVAL_ROLLOUT_FUEL);
        let r_d = tp.refl(vd);
        let r_w = tp.refl(vw);
        let r_pol = tp.refl(vpol);
        let r_cur = tp.refl(vcur);
        let r_z = tp.refl(nz);

        // Case s = 0
        let h_z = tp.arena_mut().mk_eq_typed(n, vs, nz);
        let c_z = {
            let a_z = tp.assume(h_z);
            let e1 = tp.app_many_eq(erf_c, &[r_d, a_z, r_w, r_pol, r_cur, r_z]);
            let erf0 = {
                let zd = tp.arena_mut().mk_fvar(0, dep);
                let zw = tp.arena_mut().mk_fvar(1, w);
                let zpol = tp.arena_mut().mk_fvar(2, pol);
                let zcur = tp.arena_mut().mk_fvar(3, n);
                let zfuel = tp.arena_mut().mk_fvar(4, n);
                let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, nz, zw, zpol, zcur, zfuel]);
                let rhs = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[zd, zw, zfuel]);
                let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
                let r = tp.ref_thm_concl(m.eval_rollout_fuel_zero, s);
                tp.inst_term(
                    r,
                    vec![(0, dep, vd), (1, w, vw), (2, pol, vpol), (3, n, vcur), (4, n, nz)],
                )
            };
            let eq = tp.trans(e1, erf0);
            tp.disch(&l, h_z, eq)
        };

        // Case s = S k
        let vk = tp.arena_mut().mk_fvar(10, n);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let h_sk = tp.arena_mut().mk_eq_typed(n, vs, sk);
        let ex_sk = mk_c_exists(tp.arena_mut(), 10, n, h_sk);
        let c_sk = {
            let a_ex = tp.assume(ex_sk);
            let a_sk = tp.assume(h_sk);
            let e1 = tp.app_many_eq(erf_c, &[r_d, a_sk, r_w, r_pol, r_cur, r_z]);
            let erfs = {
                let zd = tp.arena_mut().mk_fvar(0, dep);
                let zk = tp.arena_mut().mk_fvar(1, n);
                let zw = tp.arena_mut().mk_fvar(2, w);
                let zpol = tp.arena_mut().mk_fvar(3, pol);
                let zcur = tp.arena_mut().mk_fvar(4, n);
                let zfuel = tp.arena_mut().mk_fvar(5, n);
                let szk = mk_nat_suc(tp.arena_mut(), zk);
                let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, szk, zw, zpol, zcur, zfuel]);
                let rec = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, zk]);
                let rhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[zd, rec, zw, zpol, zcur, zfuel]);
                let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
                let r = tp.ref_thm_concl(m.eval_rollout_fuel_suc, s);
                tp.inst_term(
                    r,
                    vec![
                        (0, dep, vd),
                        (1, n, vk),
                        (2, w, vw),
                        (3, pol, vpol),
                        (4, n, vcur),
                        (5, n, nz),
                    ],
                )
            };
            let rec_k = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[vd, vk]);
            let step_u = {
                let rfn = ty_rollout_fn(tp.arena_mut());
                let zd = tp.arena_mut().mk_fvar(0, dep);
                let zrec = tp.arena_mut().mk_fvar(1, rfn);
                let zw = tp.arena_mut().mk_fvar(2, w);
                let zpol = tp.arena_mut().mk_fvar(3, pol);
                let zcur = tp.arena_mut().mk_fvar(4, n);
                let zfuel = tp.arena_mut().mk_fvar(5, n);
                let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[zd, zrec, zw, zpol, zcur, zfuel]);
                let rhs = mk_eval_rollout_step_body(tp.arena_mut(), zd, zrec, zw, zpol, zcur, zfuel);
                let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
                let r = tp.ref_thm_concl(m.eval_rollout_step_unfold, s);
                tp.inst_term(
                    r,
                    vec![
                        (0, dep, vd),
                        (1, rfn, rec_k),
                        (2, w, vw),
                        (3, pol, vpol),
                        (4, n, vcur),
                        (5, n, nz),
                    ],
                )
            };

            // Show probeCost <= 0 is FALSE (since 0 < max 1 stepCost)
            let one = mk_nat_numeral(tp.arena_mut(), 1);
            let scost = mk_c0(tp.arena_mut(), C_POLICY_STEP_COST, &[vpol]);
            let pcost = mk_nat_max(tp.arena_mut(), one, scost);
            let p_pos = prove_max_one_pos(tp, na, scost); // 0 < pcost
            let iff_nl = ref_na_not_le_iff_lt(tp, na, pcost, nz);
            let not_le = tp.eq_mp_rev(iff_nl, p_pos);
            let le_f = not_to_eq_false(tp, &l, not_le);

            // Reduce `COND (pcost <= 0) match_cat frz0` -> `frz0`, then `OPT_CASE _ frz0 (\_. frz0)` -> `frz0`, then `COND _ frz0 frz0` -> `frz0`!
            let (_, _, step_body) = tp.arena().dest_eq(step_u.concl).unwrap();
            // Build `step_body = frz0` by rewriting `pcost <= 0 = FALSE` under the lambdas!
            let cap = mk_c0(tp.arena_mut(), C_POLICY_SEARCH_BUDGET_CAP, &[vpol]);
            let c_lt_cap = mk_nat_lt(tp.arena_mut(), vcur, cap);
            let ord = mk_c0(tp.arena_mut(), C_POLICY_ORDER, &[vpol]);
            let nth_ord = mk_list_nth(tp.arena_mut(), n, ord, vcur);
            let vcand = tp.arena_mut().mk_fvar(100, n);
            let rem1 = mk_nat_sub(tp.arena_mut(), nz, pcost);
            let cat_fn = mk_c0(tp.arena_mut(), C_DEP_CATALOG, &[vd]);
            let cat_cand = tp.arena_mut().mk_app(cat_fn, vcand);
            let next_cur = mk_nat_add(tp.arena_mut(), vcur, one);
            let rec_none = mk_app_many(tp.arena_mut(), rec_k, &[vw, vpol, next_cur, rem1]);
            let frozen_rem1 = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[vd, vw, rem1]);
            let pat = ty_patch(tp.arena_mut());
            let pol_n = ty_pair(tp.arena_mut(), pol, n);
            let vq = tp.arena_mut().mk_fvar(101, pat);
            let chk_cost = mk_c0(tp.arena_mut(), C_EFF_SWITCH_CHECK_COST, &[vd]);
            let chk_le = mk_nat_le(tp.arena_mut(), chk_cost, rem1);
            let rem2 = mk_nat_sub(tp.arena_mut(), rem1, chk_cost);
            let cont_val = mk_app_many(tp.arena_mut(), rec_k, &[vw, vpol, next_cur, rem2]);
            let app_cost = mk_c0(tp.arena_mut(), C_PATCH_APPLY_COST, &[vq]);
            let safe_q = mk_c0(tp.arena_mut(), C_SAFE_PATCH_BOOL, &[vd, vw, vq]);
            let app_le = mk_nat_le(tp.arena_mut(), app_cost, rem2);
            let can_apply = mk_c_and(tp.arena_mut(), safe_q, app_le);
            let st = mk_c0(tp.arena_mut(), C_APPLY_PATCH_STATE, &[vw, vpol, next_cur, vq]);
            let st_w = mk_fst(tp.arena_mut(), w, pol_n, st);
            let st_pn = mk_snd(tp.arena_mut(), w, pol_n, st);
            let st_pol = mk_fst(tp.arena_mut(), pol, n, st_pn);
            let st_cur = mk_snd(tp.arena_mut(), pol, n, st_pn);
            let rem3 = mk_nat_sub(tp.arena_mut(), rem2, app_cost);
            let inst_val = mk_app_many(tp.arena_mut(), rec_k, &[st_w, st_pol, st_cur, rem3]);
            let inst_gt = mk_nat_lt(tp.arena_mut(), cont_val, inst_val);
            let best_val = mk_c_cond(tp.arena_mut(), n, inst_gt, inst_val, cont_val);
            let after_safe = mk_c_cond(tp.arena_mut(), n, can_apply, best_val, cont_val);
            let after_chk = mk_c_cond(tp.arena_mut(), n, chk_le, after_safe, frozen_rem1);
            let lam_q = mk_lam(tp.arena_mut(), 101, pat, after_chk);
            let match_cat = mk_opt_case(tp.arena_mut(), pat, n, cat_cand, rec_none, lam_q);
            let cond_c = tp.arena_mut().mk_const(C_COND, vec![n]);
            let r_mc = tp.refl(match_cat);
            let r_f0 = tp.refl(frz0);
            let c_eq1 = tp.app_many_eq(cond_c, &[le_f, r_mc, r_f0]);
            let cf = tp.cond_false_step(&l, n, match_cat, frz0);
            let br_eq = tp.trans(c_eq1, cf); // after_probe = frz0
            let lam_eq = tp.abs(100, n, br_eq); // (\cand. after_probe) = (\cand. frz0)
            let oc_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![n, n]);
            let r_nth = tp.refl(nth_ord);
            let oc_eq1 = tp.app_many_eq(oc_c, &[r_nth, r_f0, lam_eq]);
            // OPT_CASE nth_ord frz0 (\_. frz0) = frz0 via opt_cases
            let const_f0 = mk_lam(tp.arena_mut(), 100, n, frz0);
            let oc_const_eq = {
                let tv0 = tp.arena_mut().ty_var(0);
                let o0 = ty_option(tp.arena_mut(), tv0);
                let vo = tp.arena_mut().mk_fvar(0, o0);
                let vx = tp.arena_mut().mk_fvar(1, tv0);
                let nn0 = mk_none(tp.arena_mut(), tv0);
                let sx = mk_some(tp.arena_mut(), tv0, vx);
                let e_n = tp.arena_mut().mk_eq_typed(o0, vo, nn0);
                let e_s = tp.arena_mut().mk_eq_typed(o0, vo, sx);
                let ex_s = mk_c_exists(tp.arena_mut(), 1, tv0, e_s);
                let s = mk_c_or(tp.arena_mut(), e_n, ex_s);
                let r = tp.ref_thm_concl(na.opt_cases, s);
                let rt = tp.inst_type(r, vec![(0, n)]);
                let on = ty_option(tp.arena_mut(), n);
                let oc_c_th = tp.inst_term(rt, vec![(0, on, nth_ord)]);
                let nn = mk_none(tp.arena_mut(), n);
                let hn = tp.arena_mut().mk_eq_typed(on, nth_ord, nn);
                let r_cf0 = tp.refl(const_f0);
                let cn = {
                    let an = tp.assume(hn);
                    let t1 = tp.app_many_eq(oc_c, &[an, r_f0, r_cf0]);
                    let ocn = {
                        let tv_a = tp.arena_mut().ty_var(0);
                        let tv_b = tp.arena_mut().ty_var(1);
                        let f01 = tp.arena_mut().ty_fun(tv_a, tv_b);
                        let zn = tp.arena_mut().mk_fvar(0, tv_b);
                        let zs = tp.arena_mut().mk_fvar(1, f01);
                        let nna = mk_none(tp.arena_mut(), tv_a);
                        let lhs = mk_opt_case(tp.arena_mut(), tv_a, tv_b, nna, zn, zs);
                        let s = tp.arena_mut().mk_eq_typed(tv_b, lhs, zn);
                        let r = tp.ref_thm_concl(na.opt_case_none, s);
                        let r_ty = tp.inst_type(r, vec![(0, n), (1, n)]);
                        let nn_ty = tp.arena_mut().ty_fun(n, n);
                        tp.inst_term(r_ty, vec![(0, n, frz0), (1, nn_ty, const_f0)])
                    };
                    let eq = tp.trans(t1, ocn);
                    tp.disch(&l, hn, eq)
                };
                let vx_c = tp.arena_mut().mk_fvar(102, n);
                let sx_c = mk_some(tp.arena_mut(), n, vx_c);
                let hs = tp.arena_mut().mk_eq_typed(on, nth_ord, sx_c);
                let exs = mk_c_exists(tp.arena_mut(), 102, n, hs);
                let cs = {
                    let aex = tp.assume(exs);
                    let as_ = tp.assume(hs);
                    let t1 = tp.app_many_eq(oc_c, &[as_, r_f0, r_cf0]);
                    let ocs = {
                        let tv_a = tp.arena_mut().ty_var(0);
                        let tv_b = tp.arena_mut().ty_var(1);
                        let f01 = tp.arena_mut().ty_fun(tv_a, tv_b);
                        let zx = tp.arena_mut().mk_fvar(0, tv_a);
                        let zn = tp.arena_mut().mk_fvar(1, tv_b);
                        let zs = tp.arena_mut().mk_fvar(2, f01);
                        let sxa = mk_some(tp.arena_mut(), tv_a, zx);
                        let lhs = mk_opt_case(tp.arena_mut(), tv_a, tv_b, sxa, zn, zs);
                        let rhs = tp.arena_mut().mk_app(zs, zx);
                        let s = tp.arena_mut().mk_eq_typed(tv_b, lhs, rhs);
                        let r = tp.ref_thm_concl(na.opt_case_some, s);
                        let r_ty = tp.inst_type(r, vec![(0, n), (1, n)]);
                        let nn_ty = tp.arena_mut().ty_fun(n, n);
                        tp.inst_term(r_ty, vec![(0, n, vx_c), (1, n, frz0), (2, nn_ty, const_f0)])
                    };
                    let b_c = tp.beta(const_f0, vx_c);
                    let eq = tp.trans_chain(&[t1, ocs, b_c]);
                    let el = tp.exists_elim(&l, aex, 102, n, eq);
                    tp.disch(&l, exs, el)
                };
                tp.or_elim(&l, oc_c_th, cn, cs)
            };
            let match_ord_eq = tp.trans(oc_eq1, oc_const_eq);
            let r_lt = tp.refl(c_lt_cap);
            let outer_eq1 = tp.app_many_eq(cond_c, &[r_lt, match_ord_eq, r_f0]);
            // COND c_lt_cap frz0 frz0 = frz0 via bool_cases
            let outer_eq2 = {
                let b = tp.arena().ty_bool();
                let ct = mk_c_true(tp.arena_mut());
                let cf = mk_c_false(tp.arena_mut());
                let vb = tp.arena_mut().mk_fvar(0, b);
                let bt = tp.arena_mut().mk_eq_typed(b, vb, ct);
                let bf = tp.arena_mut().mk_eq_typed(b, vb, cf);
                let s = mk_c_or(tp.arena_mut(), bt, bf);
                let r = tp.ref_thm_concl(l.bool_cases, s);
                let bc = tp.inst_term(r, vec![(0, b, c_lt_cap)]);
                let ht = tp.arena_mut().mk_eq_typed(b, c_lt_cap, ct);
                let c1 = {
                    let at = tp.assume(ht);
                    let t1 = tp.app_many_eq(cond_c, &[at, r_f0, r_f0]);
                    let t2 = tp.cond_true_step(&l, n, frz0, frz0);
                    let eq = tp.trans(t1, t2);
                    tp.disch(&l, ht, eq)
                };
                let hf = tp.arena_mut().mk_eq_typed(b, c_lt_cap, cf);
                let c2 = {
                    let af = tp.assume(hf);
                    let t1 = tp.app_many_eq(cond_c, &[af, r_f0, r_f0]);
                    let t2 = tp.cond_false_step(&l, n, frz0, frz0);
                    let eq = tp.trans(t1, t2);
                    tp.disch(&l, hf, eq)
                };
                tp.or_elim(&l, bc, c1, c2)
            };
            let _ = step_body;
            let eq = tp.trans_chain(&[e1, erfs, step_u, outer_eq1, outer_eq2]);
            let elim = tp.exists_elim(&l, a_ex, 10, n, eq);
            tp.disch(&l, ex_sk, elim)
        };
        tp.or_elim(&l, cases, c_z, c_sk)
    })?;

    // Helper closure for congruence across `EVAL_ROLLOUT_STEP D r1` vs `EVAL_ROLLOUT_STEP D r2`
    // given a callback proving `r1 w' pol' cur' fuel' = r2 w' pol' cur' fuel'` whenever `fuel' < fuel` (or `fuel' <= fuel` with `rem1 = fuel - probeCost`, etc.)!
    // We use this in BOTH `eval_rollout_fuel_eq_of_ge` AND `eval_rollout_unfold`!
    type StepRecEqFn<'f> =
        &'f dyn Fn(&mut TheoryProof<'_>, TermId, TermId, TermId, TermId, Step, Step) -> Step;
    let prove_step_congruence = |tp: &mut TheoryProof<'_>,
                                 vd: TermId,
                                 r1: TermId,
                                 r2: TermId,
                                 vw: TermId,
                                 vpol: TermId,
                                 vcur: TermId,
                                 vfuel: TermId,
                                 prove_rec_eq: StepRecEqFn<'_>|
     -> Step {
        let n = ty_nat(tp.arena_mut());
        let w = ty_worker(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let pat = ty_patch(tp.arena_mut());
        let rfn = ty_rollout_fn(tp.arena_mut());
        let pol_n = ty_pair(tp.arena_mut(), pol, n);

        let unfold_step = |tp: &mut TheoryProof<'_>, rec_tm: TermId| -> Step {
            let dep_ty = ty_deployment(tp.arena_mut());
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zrec = tp.arena_mut().mk_fvar(1, rfn);
            let zw = tp.arena_mut().mk_fvar(2, w);
            let zpol = tp.arena_mut().mk_fvar(3, pol);
            let zcur = tp.arena_mut().mk_fvar(4, n);
            let zfuel = tp.arena_mut().mk_fvar(5, n);
            let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[zd, zrec, zw, zpol, zcur, zfuel]);
            let rhs = mk_eval_rollout_step_body(tp.arena_mut(), zd, zrec, zw, zpol, zcur, zfuel);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(m.eval_rollout_step_unfold, s);
            let dep = ty_deployment(tp.arena_mut());
            tp.inst_term(
                r,
                vec![
                    (0, dep, vd),
                    (1, rfn, rec_tm),
                    (2, w, vw),
                    (3, pol, vpol),
                    (4, n, vcur),
                    (5, n, vfuel),
                ],
            )
        };
        let u1 = unfold_step(tp, r1);
        let u2 = unfold_step(tp, r2);

        let frz = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[vd, vw, vfuel]);
        let cap = mk_c0(tp.arena_mut(), C_POLICY_SEARCH_BUDGET_CAP, &[vpol]);
        let c_lt_cap = mk_nat_lt(tp.arena_mut(), vcur, cap);
        let ord = mk_c0(tp.arena_mut(), C_POLICY_ORDER, &[vpol]);
        let nth_ord = mk_list_nth(tp.arena_mut(), n, ord, vcur);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let scost = mk_c0(tp.arena_mut(), C_POLICY_STEP_COST, &[vpol]);
        let pcost = mk_nat_max(tp.arena_mut(), one, scost);
        let probe_le = mk_nat_le(tp.arena_mut(), pcost, vfuel);
        let rem1 = mk_nat_sub(tp.arena_mut(), vfuel, pcost);
        let next_cur = mk_nat_add(tp.arena_mut(), vcur, one);
        let cat_fn = mk_c0(tp.arena_mut(), C_DEP_CATALOG, &[vd]);
        let frz_rem1 = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[vd, vw, rem1]);
        let chk_cost = mk_c0(tp.arena_mut(), C_EFF_SWITCH_CHECK_COST, &[vd]);
        let chk_le = mk_nat_le(tp.arena_mut(), chk_cost, rem1);
        let rem2 = mk_nat_sub(tp.arena_mut(), rem1, chk_cost);

        let vcand = tp.arena_mut().mk_fvar(60, n);
        let cat_cand = tp.arena_mut().mk_app(cat_fn, vcand);
        let vq = tp.arena_mut().mk_fvar(61, pat);
        let app_cost = mk_c0(tp.arena_mut(), C_PATCH_APPLY_COST, &[vq]);
        let safe_q = mk_c0(tp.arena_mut(), C_SAFE_PATCH_BOOL, &[vd, vw, vq]);
        let app_le = mk_nat_le(tp.arena_mut(), app_cost, rem2);
        let can_apply = mk_c_and(tp.arena_mut(), safe_q, app_le);
        let st = mk_c0(tp.arena_mut(), C_APPLY_PATCH_STATE, &[vw, vpol, next_cur, vq]);
        let st_w = mk_fst(tp.arena_mut(), w, pol_n, st);
        let st_pn = mk_snd(tp.arena_mut(), w, pol_n, st);
        let st_pol = mk_fst(tp.arena_mut(), pol, n, st_pn);
        let st_cur = mk_snd(tp.arena_mut(), pol, n, st_pn);
        let rem3 = mk_nat_sub(tp.arena_mut(), rem2, app_cost);

        let build_cand_lam = |a: &mut HolArena, rec: TermId| -> TermId {
            let rn = mk_app_many(a, rec, &[vw, vpol, next_cur, rem1]);
            let cv = mk_app_many(a, rec, &[vw, vpol, next_cur, rem2]);
            let iv = mk_app_many(a, rec, &[st_w, st_pol, st_cur, rem3]);
            let igt = mk_nat_lt(a, cv, iv);
            let bv = mk_c_cond(a, n, igt, iv, cv);
            let as_ = mk_c_cond(a, n, can_apply, bv, cv);
            let ac = mk_c_cond(a, n, chk_le, as_, frz_rem1);
            let lq = mk_lam(a, 61, pat, ac);
            let mc = mk_opt_case(a, pat, n, cat_cand, rn, lq);
            let ap = mk_c_cond(a, n, probe_le, mc, frz);
            mk_lam(a, 60, n, ap)
        };
        let lam_cand1 = build_cand_lam(tp.arena_mut(), r1);
        let lam_cand2 = build_cand_lam(tp.arena_mut(), r2);

        // Under assumption `probe_le = TRUE`:
        let bt = tp.arena().ty_bool();
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());
        let probe_t = tp.arena_mut().mk_eq_typed(bt, probe_le, ct);
        let probe_f = tp.arena_mut().mk_eq_typed(bt, probe_le, cf);
        let a_probe_t = tp.assume(probe_t);
        let th_tr = tp.truth(&l);
        let a_probe = tp.eq_mp_rev(a_probe_t, th_tr);
        let p_pos = prove_max_one_pos(tp, na, scost);
        let rem1_lt = ref_na_sub_lt_of_pos_le(tp, na, vfuel, pcost, p_pos, a_probe);
        let rem1_le = ref_na_sub_le(tp, na, vfuel, pcost);

        // rem2 <= rem1 < vfuel
        let rem2_le_rem1 = ref_na_sub_le(tp, na, rem1, chk_cost);
        let rem2_lt = ref_na_le_lt_trans(tp, na, rem2, rem1, vfuel, rem2_le_rem1, rem1_lt);
        let rem2_le = ref_na_le_trans(tp, na, rem2, rem1, vfuel, rem2_le_rem1, rem1_le);

        // rem3 <= rem2 < vfuel
        let rem3_le_rem2 = ref_na_sub_le(tp, na, rem2, app_cost);
        let rem3_lt = ref_na_le_lt_trans(tp, na, rem3, rem2, vfuel, rem3_le_rem2, rem2_lt);
        let rem3_le = ref_na_le_trans(tp, na, rem3, rem2, vfuel, rem3_le_rem2, rem2_le);

        let eq_none = prove_rec_eq(tp, vw, vpol, next_cur, rem1, rem1_lt, rem1_le);
        let eq_cont = prove_rec_eq(tp, vw, vpol, next_cur, rem2, rem2_lt, rem2_le);
        let eq_inst = prove_rec_eq(tp, st_w, st_pol, st_cur, rem3, rem3_lt, rem3_le);

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![n]);
        let eq_igt = tp.app2_eq(lt_c, eq_cont, eq_inst);
        let eq_best = tp.app_many_eq(cond_c, &[eq_igt, eq_inst, eq_cont]);
        let r_can = tp.refl(can_apply);
        let eq_as = tp.app_many_eq(cond_c, &[r_can, eq_best, eq_cont]);
        let r_chk = tp.refl(chk_le);
        let r_frem1 = tp.refl(frz_rem1);
        let eq_ac = tp.app_many_eq(cond_c, &[r_chk, eq_as, r_frem1]);
        let eq_lam_q = tp.abs(61, pat, eq_ac);
        let oc_pat_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![pat, n]);
        let r_cat = tp.refl(cat_cand);
        let eq_mc = tp.app_many_eq(oc_pat_c, &[r_cat, eq_none, eq_lam_q]);

        let th_t_probe = tp.disch(&l, probe_t, eq_mc);
        let r_frz = tp.refl(frz);
        let th_f_probe = tp.disch(&l, probe_f, r_frz);
        let mc1 = {
            let rn = mk_app_many(tp.arena_mut(), r1, &[vw, vpol, next_cur, rem1]);
            let cv = mk_app_many(tp.arena_mut(), r1, &[vw, vpol, next_cur, rem2]);
            let iv = mk_app_many(tp.arena_mut(), r1, &[st_w, st_pol, st_cur, rem3]);
            let igt = mk_nat_lt(tp.arena_mut(), cv, iv);
            let bv = mk_c_cond(tp.arena_mut(), n, igt, iv, cv);
            let as_ = mk_c_cond(tp.arena_mut(), n, can_apply, bv, cv);
            let ac = mk_c_cond(tp.arena_mut(), n, chk_le, as_, frz_rem1);
            let lq = mk_lam(tp.arena_mut(), 61, pat, ac);
            mk_opt_case(tp.arena_mut(), pat, n, cat_cand, rn, lq)
        };
        let mc2 = {
            let rn = mk_app_many(tp.arena_mut(), r2, &[vw, vpol, next_cur, rem1]);
            let cv = mk_app_many(tp.arena_mut(), r2, &[vw, vpol, next_cur, rem2]);
            let iv = mk_app_many(tp.arena_mut(), r2, &[st_w, st_pol, st_cur, rem3]);
            let igt = mk_nat_lt(tp.arena_mut(), cv, iv);
            let bv = mk_c_cond(tp.arena_mut(), n, igt, iv, cv);
            let as_ = mk_c_cond(tp.arena_mut(), n, can_apply, bv, cv);
            let ac = mk_c_cond(tp.arena_mut(), n, chk_le, as_, frz_rem1);
            let lq = mk_lam(tp.arena_mut(), 61, pat, ac);
            mk_opt_case(tp.arena_mut(), pat, n, cat_cand, rn, lq)
        };
        let eq_ap = cond_cong_dep_step(tp, na, n, probe_le, mc1, mc2, frz, frz, th_t_probe, th_f_probe);
        let eq_lam_cand = tp.abs(60, n, eq_ap);
        let _ = (lam_cand1, lam_cand2);
        let oc_n_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![n, n]);
        let r_nth = tp.refl(nth_ord);
        let eq_ord = tp.app_many_eq(oc_n_c, &[r_nth, r_frz, eq_lam_cand]);
        let r_clt = tp.refl(c_lt_cap);
        let eq_body = tp.app_many_eq(cond_c, &[r_clt, eq_ord, r_frz]);
        let su2 = tp.sym(u2);
        tp.trans_chain(&[u1, eq_body, su2])
    };

    // #3 evalRolloutFuel_eq_of_ge:
    //   ∀ fuel s1 s2 w pol cur. fuel <= s1 -> fuel <= s2 ->
    //     evalRolloutFuel D s1 w pol cur fuel = evalRolloutFuel D s2 w pol cur fuel
    let eval_rollout_fuel_eq_of_ge = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dep = ty_deployment(tp.arena_mut());
        let w = ty_worker(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vfuel = tp.arena_mut().mk_fvar(1, n);
        let vs1 = tp.arena_mut().mk_fvar(2, n);
        let vs2 = tp.arena_mut().mk_fvar(3, n);
        let vw = tp.arena_mut().mk_fvar(4, w);
        let vpol = tp.arena_mut().mk_fvar(5, pol);
        let vcur = tp.arena_mut().mk_fvar(6, n);
        let nz = mk_nat_zero(tp.arena_mut());

        let mk_p_body = |a: &mut HolArena, fuel_tm: TermId| -> TermId {
            let h1 = mk_nat_le(a, fuel_tm, vs1);
            let h2 = mk_nat_le(a, fuel_tm, vs2);
            let e1 = mk_c0(a, C_EVAL_ROLLOUT_FUEL, &[vd, vs1, vw, vpol, vcur, fuel_tm]);
            let e2 = mk_c0(a, C_EVAL_ROLLOUT_FUEL, &[vd, vs2, vw, vpol, vcur, fuel_tm]);
            let eq = a.mk_eq_typed(n, e1, e2);
            let i2 = mk_c_imp(a, h2, eq);
            let i1 = mk_c_imp(a, h1, i2);
            mk_forall_many(a, &[(2, n), (3, n), (4, w), (5, pol), (6, n)], i1)
        };
        let p_body_fuel = mk_p_body(tp.arena_mut(), vfuel);
        let pred = mk_lam(tp.arena_mut(), 1, n, p_body_fuel);

        // Strong induction step: assume ∀ m. m < vfuel -> pred m; prove pred vfuel
        let vm = tp.arena_mut().mk_fvar(10, n);
        let lt_mf = mk_nat_lt(tp.arena_mut(), vm, vfuel);
        let pm = tp.arena_mut().mk_app(pred, vm);
        let ih_imp = mk_c_imp(tp.arena_mut(), lt_mf, pm);
        let ih_tm = mk_c_forall(tp.arena_mut(), 10, n, ih_imp);
        let a_ih = tp.assume(ih_tm);

        let h1 = mk_nat_le(tp.arena_mut(), vfuel, vs1);
        let h2 = mk_nat_le(tp.arena_mut(), vfuel, vs2);
        let a_h1 = tp.assume(h1);
        let a_h2 = tp.assume(h2);

        let cases_f = {
            let z0 = tp.arena_mut().mk_fvar(0, n);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let sz1 = mk_nat_suc(tp.arena_mut(), z1);
            let e1 = tp.arena_mut().mk_eq_typed(n, z0, nz);
            let e2 = tp.arena_mut().mk_eq_typed(n, z0, sz1);
            let ex = mk_c_exists(tp.arena_mut(), 1, n, e2);
            let s = mk_c_or(tp.arena_mut(), e1, ex);
            let r = tp.ref_thm_concl(na.nat_cases_zero_or_suc, s);
            tp.inst_term(r, vec![(0, n, vfuel)])
        };
        let erf_c = tp.arena_mut().mk_const0(C_EVAL_ROLLOUT_FUEL);
        let r_d = tp.refl(vd);
        let r_s1 = tp.refl(vs1);
        let r_s2 = tp.refl(vs2);
        let r_w = tp.refl(vw);
        let r_pol = tp.refl(vpol);
        let r_cur = tp.refl(vcur);

        // Case fuel = 0
        let h_fz = tp.arena_mut().mk_eq_typed(n, vfuel, nz);
        let c_fz = {
            let a_fz = tp.assume(h_fz);
            let e1 = tp.app_many_eq(erf_c, &[r_d, r_s1, r_w, r_pol, r_cur, a_fz]);
            let e2 = tp.app_many_eq(erf_c, &[r_d, r_s2, r_w, r_pol, r_cur, a_fz]);
            let ref_zf = |tp: &mut TheoryProof<'_>, s_tm: TermId| -> Step {
                let zd = tp.arena_mut().mk_fvar(0, dep);
                let zs = tp.arena_mut().mk_fvar(1, n);
                let zw = tp.arena_mut().mk_fvar(2, w);
                let zpol = tp.arena_mut().mk_fvar(3, pol);
                let zcur = tp.arena_mut().mk_fvar(4, n);
                let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, zs, zw, zpol, zcur, nz]);
                let rhs = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[zd, zw, nz]);
                let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
                let r = tp.ref_thm_concl(eval_rollout_fuel_zero_fuel, s);
                tp.inst_term(
                    r,
                    vec![(0, dep, vd), (1, n, s_tm), (2, w, vw), (3, pol, vpol), (4, n, vcur)],
                )
            };
            let zf1 = ref_zf(tp, vs1);
            let zf2 = ref_zf(tp, vs2);
            let szf2 = tp.sym(zf2);
            let se2 = tp.sym(e2);
            let eq = tp.trans_chain(&[e1, zf1, szf2, se2]);
            tp.disch(&l, h_fz, eq)
        };

        // Case fuel = S f
        let vf = tp.arena_mut().mk_fvar(20, n);
        let sf = mk_nat_suc(tp.arena_mut(), vf);
        let h_fsf = tp.arena_mut().mk_eq_typed(n, vfuel, sf);
        let ex_fsf = mk_c_exists(tp.arena_mut(), 20, n, h_fsf);
        let c_fsf = {
            let a_ex_f = tp.assume(ex_fsf);
            let a_fsf = tp.assume(h_fsf);

            // Helper: given `vfuel <= s` and `vfuel = S f`, show `∃ k. s = S k ∧ f <= k`!
            let extract_suc = |tp: &mut TheoryProof<'_>, s_tm: TermId, h_le_s: Step, k_var: u32| -> (TermId, Step) {
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let rs = tp.refl(s_tm);
                let le_eq = tp.app2_eq(le_c, a_fsf, rs);
                let sf_le_s = tp.eq_mp(le_eq, h_le_s);

                let vk = tp.arena_mut().mk_fvar(k_var, n);
                let sk = mk_nat_suc(tp.arena_mut(), vk);
                let eq_s = tp.arena_mut().mk_eq_typed(n, s_tm, sk);
                let le_fk = mk_nat_le(tp.arena_mut(), vf, vk);
                let body = mk_c_and(tp.arena_mut(), eq_s, le_fk);
                let ex_goal = mk_c_exists(tp.arena_mut(), k_var, n, body);

                let cs = {
                    let z0 = tp.arena_mut().mk_fvar(0, n);
                    let z1 = tp.arena_mut().mk_fvar(1, n);
                    let sz1 = mk_nat_suc(tp.arena_mut(), z1);
                    let e1 = tp.arena_mut().mk_eq_typed(n, z0, nz);
                    let e2 = tp.arena_mut().mk_eq_typed(n, z0, sz1);
                    let ex = mk_c_exists(tp.arena_mut(), 1, n, e2);
                    let s = mk_c_or(tp.arena_mut(), e1, ex);
                    let r = tp.ref_thm_concl(na.nat_cases_zero_or_suc, s);
                    tp.inst_term(r, vec![(0, n, s_tm)])
                };
                // s = 0 -> S f <= 0 -> S f = 0 -> FALSE
                let h_sz = tp.arena_mut().mk_eq_typed(n, s_tm, nz);
                let b0 = {
                    let a_sz = tp.assume(h_sz);
                    let r_sf = tp.refl(sf);
                    let e_le = tp.app2_eq(le_c, r_sf, a_sz);
                    let sf_le_0 = tp.eq_mp(e_le, sf_le_s);
                    let lzi = {
                        let z0 = tp.arena_mut().mk_fvar(0, n);
                        let lhs = mk_nat_le(tp.arena_mut(), z0, nz);
                        let rhs = tp.arena_mut().mk_eq_typed(n, z0, nz);
                        let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
                        let r = tp.ref_thm_concl(na.nat_le_zero_iff, s);
                        tp.inst_term(r, vec![(0, n, sf)])
                    };
                    let sf_eq_0 = tp.eq_mp(lzi, sf_le_0);
                    let neq = nat_suc_neq_zero_step(tp, &na.nl, vf);
                    let th_f = tp.not_elim(&l, neq, sf_eq_0);
                    let th_g = tp.false_elim(&l, th_f, ex_goal);
                    tp.disch(&l, h_sz, th_g)
                };
                // s = S k -> S f <= S k -> f < S k -> f <= k
                let ex_sk = mk_c_exists(tp.arena_mut(), k_var, n, eq_s);
                let bs = {
                    let a_ex_sk = tp.assume(ex_sk);
                    let a_eq_s = tp.assume(eq_s);
                    let r_sf = tp.refl(sf);
                    let e_le = tp.app2_eq(le_c, r_sf, a_eq_s);
                    let sf_le_sk = tp.eq_mp(e_le, sf_le_s);
                    let lt_unf = {
                        let z0 = tp.arena_mut().mk_fvar(0, n);
                        let z1 = tp.arena_mut().mk_fvar(1, n);
                        let sz0 = mk_nat_suc(tp.arena_mut(), z0);
                        let lhs = mk_nat_lt(tp.arena_mut(), z0, z1);
                        let rhs = mk_nat_le(tp.arena_mut(), sz0, z1);
                        let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
                        let r = tp.ref_thm_concl(na.nat_lt_unfold, s);
                        tp.inst_term(r, vec![(0, n, vf), (1, n, sk)])
                    };
                    let f_lt_sk = tp.eq_mp_rev(lt_unf, sf_le_sk);
                    let lsl = ref_na_lt_succ_le(tp, na, vf, vk);
                    let f_le_k = tp.eq_mp(lsl, f_lt_sk);
                    let conj = tp.conj(&l, a_eq_s, f_le_k);
                    let p_lam = mk_lam(tp.arena_mut(), k_var, n, body);
                    let ex_i = tp.exists_intro(&l, n, p_lam, vk, conj);
                    let el = tp.exists_elim(&l, a_ex_sk, k_var, n, ex_i);
                    tp.disch(&l, ex_sk, el)
                };
                (ex_goal, tp.or_elim(&l, cs, b0, bs))
            };

            let (ex_k1_tm, ex_k1_th) = extract_suc(tp, vs1, a_h1, 21);
            let (ex_k2_tm, ex_k2_th) = extract_suc(tp, vs2, a_h2, 22);
            let _ = (ex_k1_tm, ex_k2_tm);
            let vk1 = tp.arena_mut().mk_fvar(21, n);
            let vk2 = tp.arena_mut().mk_fvar(22, n);
            let sk1 = mk_nat_suc(tp.arena_mut(), vk1);
            let sk2 = mk_nat_suc(tp.arena_mut(), vk2);
            let eq_s1 = tp.arena_mut().mk_eq_typed(n, vs1, sk1);
            let le_f1 = mk_nat_le(tp.arena_mut(), vf, vk1);
            let h_k1 = mk_c_and(tp.arena_mut(), eq_s1, le_f1);
            let eq_s2 = tp.arena_mut().mk_eq_typed(n, vs2, sk2);
            let le_f2 = mk_nat_le(tp.arena_mut(), vf, vk2);
            let h_k2 = mk_c_and(tp.arena_mut(), eq_s2, le_f2);
            let a_k1 = tp.assume(h_k1);
            let a_k2 = tp.assume(h_k2);
            let s1_eq = tp.conj_l(&l, a_k1);
            let f_le_k1 = tp.conj_r(&l, a_k1);
            let s2_eq = tp.conj_l(&l, a_k2);
            let f_le_k2 = tp.conj_r(&l, a_k2);

            let r_f = tp.refl(vfuel);
            let e1 = tp.app_many_eq(erf_c, &[r_d, s1_eq, r_w, r_pol, r_cur, r_f]);
            let e2 = tp.app_many_eq(erf_c, &[r_d, s2_eq, r_w, r_pol, r_cur, r_f]);

            let ref_erfs = |tp: &mut TheoryProof<'_>, k_tm: TermId| -> Step {
                let zd = tp.arena_mut().mk_fvar(0, dep);
                let zk = tp.arena_mut().mk_fvar(1, n);
                let zw = tp.arena_mut().mk_fvar(2, w);
                let zpol = tp.arena_mut().mk_fvar(3, pol);
                let zcur = tp.arena_mut().mk_fvar(4, n);
                let zfuel = tp.arena_mut().mk_fvar(5, n);
                let szk = mk_nat_suc(tp.arena_mut(), zk);
                let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, szk, zw, zpol, zcur, zfuel]);
                let rec = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, zk]);
                let rhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[zd, rec, zw, zpol, zcur, zfuel]);
                let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
                let r = tp.ref_thm_concl(m.eval_rollout_fuel_suc, s);
                tp.inst_term(
                    r,
                    vec![
                        (0, dep, vd),
                        (1, n, k_tm),
                        (2, w, vw),
                        (3, pol, vpol),
                        (4, n, vcur),
                        (5, n, vfuel),
                    ],
                )
            };
            let u_k1 = ref_erfs(tp, vk1);
            let u_k2 = ref_erfs(tp, vk2);
            let rec1 = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[vd, vk1]);
            let rec2 = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[vd, vk2]);

            let step_eq = prove_step_congruence(
                tp,
                vd,
                rec1,
                rec2,
                vw,
                vpol,
                vcur,
                vfuel,
                &|tp, w_tm, pol_tm, cur_tm, rem_tm, h_rem_lt, _h_rem_le| {
                    // rem < vfuel = S f => rem <= f => rem <= k1 and rem <= k2
                    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                    let r_rem = tp.refl(rem_tm);
                    let lt_eq = tp.app2_eq(lt_c, r_rem, a_fsf);
                    let rem_lt_sf = tp.eq_mp(lt_eq, h_rem_lt);
                    let lsl = ref_na_lt_succ_le(tp, na, rem_tm, vf);
                    let rem_le_f = tp.eq_mp(lsl, rem_lt_sf);
                    let rem_le_k1 = ref_na_le_trans(tp, na, rem_tm, vf, vk1, rem_le_f, f_le_k1);
                    let rem_le_k2 = ref_na_le_trans(tp, na, rem_tm, vf, vk2, rem_le_f, f_le_k2);
                    let ih_m = tp.forall_elim(&l, a_ih, rem_tm);
                    let p_rem_app = tp.mp(&l, ih_m, h_rem_lt);
                    let b_pr = tp.beta(pred, rem_tm);
                    let p_rem = tp.eq_mp(b_pr, p_rem_app);
                    let inst = tp.forall_elim_many(&l, p_rem, &[vk1, vk2, w_tm, pol_tm, cur_tm]);
                    tp.mp_many(&l, inst, &[rem_le_k1, rem_le_k2])
                },
            );
            let su_k2 = tp.sym(u_k2);
            let se2 = tp.sym(e2);
            let eq = tp.trans_chain(&[e1, u_k1, step_eq, su_k2, se2]);
            let el2 = tp.exists_elim(&l, ex_k2_th, 22, n, eq);
            let el1 = tp.exists_elim(&l, ex_k1_th, 21, n, el2);
            let el0 = tp.exists_elim(&l, a_ex_f, 20, n, el1);
            tp.disch(&l, ex_fsf, el0)
        };

        let body_eq = tp.or_elim(&l, cases_f, c_fz, c_fsf);
        let imp = tp.disch_many(&l, &[h1, h2], body_eq);
        let all_body = tp.forall_intro_many(&l, &[(2, n), (3, n), (4, w), (5, pol), (6, n)], imp);
        let b_pf = tp.beta(pred, vfuel);
        let pf = tp.eq_mp_rev(b_pf, all_body);
        let step_imp = tp.disch(&l, ih_tm, pf);
        let strong_hyp = tp.forall_intro(&l, 1, n, step_imp);

        // Apply na.nat_strong_ind
        let si_s = {
            let pty = tp.arena_mut().ty_fun(n, b);
            let zp = tp.arena_mut().mk_fvar(0, pty);
            let zn = tp.arena_mut().mk_fvar(1, n);
            let zm = tp.arena_mut().mk_fvar(2, n);
            let lt_mn = mk_nat_lt(tp.arena_mut(), zm, zn);
            let pzm = tp.arena_mut().mk_app(zp, zm);
            let imp_m = mk_c_imp(tp.arena_mut(), lt_mn, pzm);
            let ih = mk_c_forall(tp.arena_mut(), 2, n, imp_m);
            let pzn = tp.arena_mut().mk_app(zp, zn);
            let imp_n = mk_c_imp(tp.arena_mut(), ih, pzn);
            let hyp = mk_c_forall(tp.arena_mut(), 1, n, imp_n);
            let concl = mk_c_forall_pred(tp.arena_mut(), n, zp);
            mk_c_imp(tp.arena_mut(), hyp, concl)
        };
        let si_r = tp.ref_thm_concl(na.nat_strong_ind, si_s);
        let pty = tp.arena_mut().ty_fun(n, b);
        let si_i = tp.inst_term(si_r, vec![(0, pty, pred)]);
        let all_pred = tp.mp(&l, si_i, strong_hyp);
        let pf_final = tp.forall_elim(&l, all_pred, vfuel);
        tp.forall_elim_many(&l, pf_final, &[vs1, vs2, vw, vpol, vcur])
    })?;

    // #4a eval_rollout_unfold_step:
    //   EVAL_ROLLOUT D w pol cur fuel = EVAL_ROLLOUT_STEP D (EVAL_ROLLOUT D) w pol cur fuel
    let eval_rollout_unfold_step = admit_thm_gs(core, |tp| {
        let dep = ty_deployment(tp.arena_mut());
        let w = ty_worker(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vw = tp.arena_mut().mk_fvar(1, w);
        let vpol = tp.arena_mut().mk_fvar(2, pol);
        let vcur = tp.arena_mut().mk_fvar(3, n);
        let vfuel = tp.arena_mut().mk_fvar(4, n);
        let sfuel = mk_nat_suc(tp.arena_mut(), vfuel);

        let ref_er_u = |tp: &mut TheoryProof<'_>, w_t: TermId, p_t: TermId, c_t: TermId, f_t: TermId| -> Step {
            let zd = tp.arena_mut().mk_fvar(0, dep);
            let zw = tp.arena_mut().mk_fvar(1, w);
            let zpol = tp.arena_mut().mk_fvar(2, pol);
            let zcur = tp.arena_mut().mk_fvar(3, n);
            let zfuel = tp.arena_mut().mk_fvar(4, n);
            let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, zw, zpol, zcur, zfuel]);
            let rhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, zfuel, zw, zpol, zcur, zfuel]);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(m.eval_rollout_unfold_def, s);
            tp.inst_term(r, vec![(0, dep, vd), (1, w, w_t), (2, pol, p_t), (3, n, c_t), (4, n, f_t)])
        };
        let ref_eq_ge = |tp: &mut TheoryProof<'_>,
                         f_t: TermId,
                         s1: TermId,
                         s2: TermId,
                         w_t: TermId,
                         p_t: TermId,
                         c_t: TermId,
                         h1: Step,
                         h2: Step|
         -> Step {
            let zd = tp.arena_mut().mk_fvar(0, dep);
            let zf = tp.arena_mut().mk_fvar(1, n);
            let zs1 = tp.arena_mut().mk_fvar(2, n);
            let zs2 = tp.arena_mut().mk_fvar(3, n);
            let zw = tp.arena_mut().mk_fvar(4, w);
            let zpol = tp.arena_mut().mk_fvar(5, pol);
            let zcur = tp.arena_mut().mk_fvar(6, n);
            let p1 = mk_nat_le(tp.arena_mut(), zf, zs1);
            let p2 = mk_nat_le(tp.arena_mut(), zf, zs2);
            let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, zs1, zw, zpol, zcur, zf]);
            let rhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, zs2, zw, zpol, zcur, zf]);
            let eq = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let i2 = mk_c_imp(tp.arena_mut(), p2, eq);
            let s = mk_c_imp(tp.arena_mut(), p1, i2);
            let r = tp.ref_thm_concl(eval_rollout_fuel_eq_of_ge, s);
            let inst = tp.inst_term(
                r,
                vec![
                    (0, dep, vd),
                    (1, n, f_t),
                    (2, n, s1),
                    (3, n, s2),
                    (4, w, w_t),
                    (5, pol, p_t),
                    (6, n, c_t),
                ],
            );
            tp.mp_many(&l, inst, &[h1, h2])
        };

        let u0 = ref_er_u(tp, vw, vpol, vcur, vfuel);
        let le_ff = ref_na_le_refl(tp, na, vfuel);
        let le_fsf = ref_na_le_suc_r(tp, na, vfuel, vfuel, le_ff);
        let eq_ge_top = ref_eq_ge(tp, vfuel, vfuel, sfuel, vw, vpol, vcur, le_ff, le_fsf);

        let erfs = {
            let zd = tp.arena_mut().mk_fvar(0, dep);
            let zk = tp.arena_mut().mk_fvar(1, n);
            let zw = tp.arena_mut().mk_fvar(2, w);
            let zpol = tp.arena_mut().mk_fvar(3, pol);
            let zcur = tp.arena_mut().mk_fvar(4, n);
            let zfuel = tp.arena_mut().mk_fvar(5, n);
            let szk = mk_nat_suc(tp.arena_mut(), zk);
            let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, szk, zw, zpol, zcur, zfuel]);
            let rec = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[zd, zk]);
            let rhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[zd, rec, zw, zpol, zcur, zfuel]);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(m.eval_rollout_fuel_suc, s);
            tp.inst_term(
                r,
                vec![
                    (0, dep, vd),
                    (1, n, vfuel),
                    (2, w, vw),
                    (3, pol, vpol),
                    (4, n, vcur),
                    (5, n, vfuel),
                ],
            )
        };
        let r1 = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_FUEL, &[vd, vfuel]);
        let r2 = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[vd]);
        let step_eq = prove_step_congruence(
            tp,
            vd,
            r1,
            r2,
            vw,
            vpol,
            vcur,
            vfuel,
            &|tp, w_t, p_t, c_t, rem_t, _h_lt, h_le| {
                let le_rr = ref_na_le_refl(tp, na, rem_t);
                let eq1 = ref_eq_ge(tp, rem_t, vfuel, rem_t, w_t, p_t, c_t, h_le, le_rr);
                let er_u = ref_er_u(tp, w_t, p_t, c_t, rem_t);
                let s_er = tp.sym(er_u);
                tp.trans(eq1, s_er)
            },
        );
        tp.trans_chain(&[u0, eq_ge_top, erfs, step_eq])
    })?;

    // #4 evalRollout_unfold: exact expanded recurrence matching Lean verbatim
    let eval_rollout_unfold = admit_thm_gs(core, |tp| {
        let dep = ty_deployment(tp.arena_mut());
        let rfn = ty_rollout_fn(tp.arena_mut());
        let w = ty_worker(tp.arena_mut());
        let pol = ty_search_policy(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vw = tp.arena_mut().mk_fvar(1, w);
        let vpol = tp.arena_mut().mk_fvar(2, pol);
        let vcur = tp.arena_mut().mk_fvar(3, n);
        let vfuel = tp.arena_mut().mk_fvar(4, n);
        let er_d = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[vd]);
        let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[vd, vw, vpol, vcur, vfuel]);
        let mid = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[vd, er_d, vw, vpol, vcur, vfuel]);
        let s1 = tp.arena_mut().mk_eq_typed(n, lhs, mid);
        let t1 = tp.ref_thm_concl(eval_rollout_unfold_step, s1);
        let t2 = {
            let zd = tp.arena_mut().mk_fvar(0, dep);
            let zrec = tp.arena_mut().mk_fvar(1, rfn);
            let zw = tp.arena_mut().mk_fvar(2, w);
            let zpol = tp.arena_mut().mk_fvar(3, pol);
            let zcur = tp.arena_mut().mk_fvar(4, n);
            let zfuel = tp.arena_mut().mk_fvar(5, n);
            let l2 = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT_STEP, &[zd, zrec, zw, zpol, zcur, zfuel]);
            let r2 = mk_eval_rollout_step_body(tp.arena_mut(), zd, zrec, zw, zpol, zcur, zfuel);
            let s2 = tp.arena_mut().mk_eq_typed(n, l2, r2);
            let r = tp.ref_thm_concl(m.eval_rollout_step_unfold, s2);
            tp.inst_term(
                r,
                vec![
                    (0, dep, vd),
                    (1, rfn, er_d),
                    (2, w, vw),
                    (3, pol, vpol),
                    (4, n, vcur),
                    (5, n, vfuel),
                ],
            )
        };
        tp.trans(t1, t2)
    })?;

    // #5 checkSwitch_sound: (checkSwitch D s p cert = ACCEPT) -> Authorize D s p
    let check_switch_sound = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dep = ty_deployment(tp.arena_mut());
        let snap = ty_snapshot(tp.arena_mut());
        let pat = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec = ty_switch_decision(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vs = tp.arena_mut().mk_fvar(1, snap);
        let vp = tp.arena_mut().mk_fvar(2, pat);
        let vc = tp.arena_mut().mk_fvar(3, cert_ty);
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());

        let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[vd, vs, vp, vc]);
        let h_acc = tp.arena_mut().mk_eq_typed(dec, cs, acc);
        let a_acc = tp.assume(h_acc);
        let auth = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[vd, vs, vp]);

        let (cs_u, all_ok, _parts) = ref_check_switch_unfold(tp, &m, vd, vs, vp, vc);
        let bc = {
            let vb = tp.arena_mut().mk_fvar(0, b);
            let e1 = tp.arena_mut().mk_eq_typed(b, vb, ct);
            let e2 = tp.arena_mut().mk_eq_typed(b, vb, cf);
            let s = mk_c_or(tp.arena_mut(), e1, e2);
            let r = tp.ref_thm_concl(l.bool_cases, s);
            tp.inst_term(r, vec![(0, b, all_ok)])
        };
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![dec]);
        let r_acc = tp.refl(acc);
        let r_rej = tp.refl(rej);

        // Case all_ok = FALSE -> checkSwitch = REJECT -> ACCEPT = REJECT -> FALSE -> Authorize
        let hf = tp.arena_mut().mk_eq_typed(b, all_ok, cf);
        let case_f = {
            let a_f = tp.assume(hf);
            let t1 = tp.app_many_eq(cond_c, &[a_f, r_acc, r_rej]);
            let t2 = tp.cond_false_step(&l, dec, acc, rej);
            let cs_rej = tp.trans_chain(&[cs_u, t1, t2]);
            let s_acc = tp.sym(a_acc);
            let acc_eq_rej = tp.trans(s_acc, cs_rej);
            let neq_s = {
                let eq = tp.arena_mut().mk_eq_typed(dec, acc, rej);
                mk_c_not(tp.arena_mut(), eq)
            };
            let neq = tp.ref_thm_concl(m.dec_accept_neq_reject, neq_s);
            let th_f = tp.not_elim(&l, neq, acc_eq_rej);
            let th_a = tp.false_elim(&l, th_f, auth);
            tp.disch(&l, hf, th_a)
        };

        // Case all_ok = TRUE -> extract safetyOk and boundsOk
        let ht = tp.arena_mut().mk_eq_typed(b, all_ok, ct);
        let case_t = {
            let a_t = tp.assume(ht);
            let th_t = tp.truth(&l);
            let th_all = tp.eq_mp_rev(a_t, th_t);
            let g5 = tp.conj_l(&l, th_all);
            let bounds_ok = tp.conj_r(&l, th_all);
            let safety_ok = tp.conj_r(&l, g5);
            let spb_th = tp.conj_r(&l, safety_ok);
            let spb_t = eq_to_true_step(tp, &l, spb_th);
            let spb_iff = {
                let zd = tp.arena_mut().mk_fvar(0, dep);
                let zs = tp.arena_mut().mk_fvar(1, snap);
                let zp = tp.arena_mut().mk_fvar(2, pat);
                let aw = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_WORKER, &[zs]);
                let spb = mk_c0(tp.arena_mut(), C_SAFE_PATCH_BOOL, &[zd, aw, zp]);
                let lhs = tp.arena_mut().mk_eq_typed(b, spb, ct);
                let rhs = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[zd, zs, zp]);
                let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
                let r = tp.ref_thm_concl(safe_patch_bool_eq_true_iff, s);
                tp.inst_term(r, vec![(0, dep, vd), (1, snap, vs), (2, pat, vp)])
            };
            let smb_th = tp.eq_mp(spb_iff, spb_t);

            let b12 = tp.conj_l(&l, bounds_ok);
            let b3 = tp.conj_r(&l, bounds_ok); // ub < lb
            let b1 = tp.conj_l(&l, b12); // lb <= inst
            let b2 = tp.conj_r(&l, b12); // cont <= ub
            let c_lb = mk_c0(tp.arena_mut(), C_CERT_PROVEN_INSTALL_LB, &[vc]);
            let c_ub = mk_c0(tp.arena_mut(), C_CERT_PROVEN_CONTINUE_UB, &[vc]);
            let arm_inst = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[vp]);
            let arm_cont = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
            let inst_val = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_inst]);
            let cont_val = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_cont]);
            let cont_lt_lb = ref_na_le_lt_trans(tp, na, cont_val, c_ub, c_lb, b2, b3);
            let cont_lt_inst = ref_na_lt_le_trans(tp, na, cont_val, c_lb, inst_val, cont_lt_lb, b1);

            let conj_auth = tp.conj(&l, smb_th, cont_lt_inst);
            let auth_u = {
                let safe = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[vd, vs, vp]);
                let gt = mk_nat_lt(tp.arena_mut(), cont_val, inst_val);
                let rhs = mk_c_and(tp.arena_mut(), safe, gt);
                let s = tp.arena_mut().mk_eq_typed(b, auth, rhs);
                tp.ref_thm_concl(m.authorize_unfold, s)
            };
            let th_auth = tp.eq_mp_rev(auth_u, conj_auth);
            tp.disch(&l, ht, th_auth)
        };
        let th_auth = tp.or_elim(&l, bc, case_t, case_f);
        tp.disch(&l, h_acc, th_auth)
    })?;

    // Helper for rejection theorems #6–#11: project out failing conjunct of `all_ok`
    let admit_reject_from_conjunct = |core: &mut Core,
                                      proj_idx: usize,
                                      is_mig_false: bool|
     -> Result<Hash, CoreError> {
        admit_thm_gs(core, |tp| {
            let b = tp.arena().ty_bool();
            let dep = ty_deployment(tp.arena_mut());
            let snap = ty_snapshot(tp.arena_mut());
            let pat = ty_patch(tp.arena_mut());
            let cert_ty = ty_switch_cert(tp.arena_mut());
            let dec = ty_switch_decision(tp.arena_mut());
            let vd = tp.arena_mut().mk_fvar(0, dep);
            let vs = tp.arena_mut().mk_fvar(1, snap);
            let vp = tp.arena_mut().mk_fvar(2, pat);
            let vc = tp.arena_mut().mk_fvar(3, cert_ty);
            let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
            let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
            let cf = mk_c_false(tp.arena_mut());

            let (cs_u, all_ok, parts) = ref_check_switch_unfold(tp, &m, vd, vs, vp, vc);
            let hyp = if is_mig_false {
                let c_mig = mk_c0(tp.arena_mut(), C_CERT_MIGRATION_VERIFIED, &[vc]);
                tp.arena_mut().mk_eq_typed(b, c_mig, cf)
            } else {
                mk_c_not(tp.arena_mut(), parts[proj_idx])
            };
            let a_hyp = tp.assume(hyp);
            let a_all = tp.assume(all_ok);
            // all_ok = ((((((p0 ∧ p1) ∧ p2) ∧ p3) ∧ p4) ∧ p5) ∧ p6)
            let g5 = tp.conj_l(&l, a_all);
            let g4 = tp.conj_l(&l, g5);
            let g3 = tp.conj_l(&l, g4);
            let g2 = tp.conj_l(&l, g3);
            let g1 = tp.conj_l(&l, g2);
            let th_f = if is_mig_false {
                let safety_ok = tp.conj_r(&l, g5);
                let c_mig_th = tp.conj_l(&l, safety_ok);
                tp.eq_mp(a_hyp, c_mig_th)
            } else {
                let p_th = match proj_idx {
                    0 => tp.conj_l(&l, g1),
                    1 => tp.conj_r(&l, g1),
                    2 => tp.conj_r(&l, g2),
                    3 => tp.conj_r(&l, g3),
                    4 => tp.conj_r(&l, g4),
                    _ => unreachable!(),
                };
                tp.not_elim(&l, a_hyp, p_th)
            };
            let not_all = tp.not_intro(&l, all_ok, th_f);
            let all_f = not_to_eq_false(tp, &l, not_all);
            let cond_c = tp.arena_mut().mk_const(C_COND, vec![dec]);
            let r_acc = tp.refl(acc);
            let r_rej = tp.refl(rej);
            let t1 = tp.app_many_eq(cond_c, &[all_f, r_acc, r_rej]);
            let t2 = tp.cond_false_step(&l, dec, acc, rej);
            let eq = tp.trans_chain(&[cs_u, t1, t2]);
            tp.disch(&l, hyp, eq)
        })
    };

    // #6–#11
    let check_switch_reject_stale_snapshot = admit_reject_from_conjunct(core, 0, false)?;
    let check_switch_reject_stale_cursor = admit_reject_from_conjunct(core, 1, false)?;
    let check_switch_reject_stale_horizon = admit_reject_from_conjunct(core, 2, false)?;
    let check_switch_reject_patch_hash_mismatch = admit_reject_from_conjunct(core, 3, false)?;
    let check_switch_reject_forged_digest = admit_reject_from_conjunct(core, 4, false)?;
    let check_switch_reject_unverified_migration = admit_reject_from_conjunct(core, 5, true)?;

    // #12 checkSwitch_reject_unsafe_patch:
    //   (¬SafeMigrationAndBehavior D s p) -> (checkSwitch D s p cert = REJECT)
    let check_switch_reject_unsafe_patch = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dep = ty_deployment(tp.arena_mut());
        let snap = ty_snapshot(tp.arena_mut());
        let pat = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec = ty_switch_decision(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vs = tp.arena_mut().mk_fvar(1, snap);
        let vp = tp.arena_mut().mk_fvar(2, pat);
        let vc = tp.arena_mut().mk_fvar(3, cert_ty);
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[vd, vs, vp, vc]);
        let smb = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[vd, vs, vp]);
        let hyp = mk_c_not(tp.arena_mut(), smb);
        let a_hyp = tp.assume(hyp);
        let goal = tp.arena_mut().mk_eq_typed(dec, cs, rej);

        let dc = {
            let z = tp.arena_mut().mk_fvar(0, dec);
            let e1 = tp.arena_mut().mk_eq_typed(dec, z, acc);
            let e2 = tp.arena_mut().mk_eq_typed(dec, z, rej);
            let s = mk_c_or(tp.arena_mut(), e1, e2);
            let r = tp.ref_thm_concl(m.dec_cases, s);
            tp.inst_term(r, vec![(0, dec, cs)])
        };
        let h_acc = tp.arena_mut().mk_eq_typed(dec, cs, acc);
        let c_acc = {
            let a_acc = tp.assume(h_acc);
            let auth = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[vd, vs, vp]);
            let s_snd = mk_c_imp(tp.arena_mut(), h_acc, auth);
            let snd = tp.ref_thm_concl(check_switch_sound, s_snd);
            let th_auth = tp.mp(&l, snd, a_acc);
            let arm_inst = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[vp]);
            let arm_cont = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
            let inst_v = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_inst]);
            let cont_v = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_cont]);
            let gt = mk_nat_lt(tp.arena_mut(), cont_v, inst_v);
            let rhs = mk_c_and(tp.arena_mut(), smb, gt);
            let au_s = tp.arena_mut().mk_eq_typed(b, auth, rhs);
            let au = tp.ref_thm_concl(m.authorize_unfold, au_s);
            let both = tp.eq_mp(au, th_auth);
            let th_smb = tp.conj_l(&l, both);
            let th_f = tp.not_elim(&l, a_hyp, th_smb);
            let th_g = tp.false_elim(&l, th_f, goal);
            tp.disch(&l, h_acc, th_g)
        };
        let c_rej = {
            let a_rej = tp.assume(goal);
            tp.disch(&l, goal, a_rej)
        };
        let res = tp.or_elim(&l, dc, c_acc, c_rej);
        tp.disch(&l, hyp, res)
    })?;

    // #13 checkSwitch_reject_tie_or_worse:
    //   (rolloutValue D s (installNow p) <= rolloutValue D s continueCurrentPolicy) ->
    //     (checkSwitch D s p cert = REJECT)
    let check_switch_reject_tie_or_worse = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dep = ty_deployment(tp.arena_mut());
        let snap = ty_snapshot(tp.arena_mut());
        let pat = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec = ty_switch_decision(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vs = tp.arena_mut().mk_fvar(1, snap);
        let vp = tp.arena_mut().mk_fvar(2, pat);
        let vc = tp.arena_mut().mk_fvar(3, cert_ty);
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[vd, vs, vp, vc]);
        let arm_inst = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[vp]);
        let arm_cont = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let inst_v = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_inst]);
        let cont_v = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_cont]);
        let hyp = mk_nat_le(tp.arena_mut(), inst_v, cont_v);
        let a_hyp = tp.assume(hyp);
        let goal = tp.arena_mut().mk_eq_typed(dec, cs, rej);

        let dc = {
            let z = tp.arena_mut().mk_fvar(0, dec);
            let e1 = tp.arena_mut().mk_eq_typed(dec, z, acc);
            let e2 = tp.arena_mut().mk_eq_typed(dec, z, rej);
            let s = mk_c_or(tp.arena_mut(), e1, e2);
            let r = tp.ref_thm_concl(m.dec_cases, s);
            tp.inst_term(r, vec![(0, dec, cs)])
        };
        let h_acc = tp.arena_mut().mk_eq_typed(dec, cs, acc);
        let c_acc = {
            let a_acc = tp.assume(h_acc);
            let auth = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[vd, vs, vp]);
            let s_snd = mk_c_imp(tp.arena_mut(), h_acc, auth);
            let snd = tp.ref_thm_concl(check_switch_sound, s_snd);
            let th_auth = tp.mp(&l, snd, a_acc);
            let smb = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[vd, vs, vp]);
            let gt = mk_nat_lt(tp.arena_mut(), cont_v, inst_v);
            let rhs = mk_c_and(tp.arena_mut(), smb, gt);
            let au_s = tp.arena_mut().mk_eq_typed(b, auth, rhs);
            let au = tp.ref_thm_concl(m.authorize_unfold, au_s);
            let both = tp.eq_mp(au, th_auth);
            let th_gt = tp.conj_r(&l, both);
            let iff = ref_na_not_le_iff_lt(tp, na, inst_v, cont_v);
            let not_le = tp.eq_mp_rev(iff, th_gt);
            let th_f = tp.not_elim(&l, not_le, a_hyp);
            let th_g = tp.false_elim(&l, th_f, goal);
            tp.disch(&l, h_acc, th_g)
        };
        let c_rej = {
            let a_rej = tp.assume(goal);
            tp.disch(&l, goal, a_rej)
        };
        let res = tp.or_elim(&l, dc, c_acc, c_rej);
        tp.disch(&l, hyp, res)
    })?;

    // Archive-native: switch_strict_improvement
    let switch_strict_improvement = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dep = ty_deployment(tp.arena_mut());
        let snap = ty_snapshot(tp.arena_mut());
        let pat = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec = ty_switch_decision(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vs = tp.arena_mut().mk_fvar(1, snap);
        let vp = tp.arena_mut().mk_fvar(2, pat);
        let vc = tp.arena_mut().mk_fvar(3, cert_ty);
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[vd, vs, vp, vc]);
        let h_acc = tp.arena_mut().mk_eq_typed(dec, cs, acc);
        let a_acc = tp.assume(h_acc);
        let auth = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[vd, vs, vp]);
        let s_snd = mk_c_imp(tp.arena_mut(), h_acc, auth);
        let snd = tp.ref_thm_concl(check_switch_sound, s_snd);
        let th_auth = tp.mp(&l, snd, a_acc);
        let smb = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[vd, vs, vp]);
        let arm_inst = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[vp]);
        let arm_cont = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let inst_v = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_inst]);
        let cont_v = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_cont]);
        let gt = mk_nat_lt(tp.arena_mut(), cont_v, inst_v);
        let rhs = mk_c_and(tp.arena_mut(), smb, gt);
        let au_s = tp.arena_mut().mk_eq_typed(b, auth, rhs);
        let au = tp.ref_thm_concl(m.authorize_unfold, au_s);
        let both = tp.eq_mp(au, th_auth);
        let th_gt = tp.conj_r(&l, both);
        tp.disch(&l, h_acc, th_gt)
    })?;

    // Archive-native: switch_gate_optimal
    //   (checkSwitch D s p cert = ACCEPT) ->
    //     Authorize D s p ∧
    //     ∀ arm. (arm = INSTALL_NOW p ∨ arm = CONTINUE_CURRENT) ->
    //       rolloutValue D s arm <= rolloutValue D s (INSTALL_NOW p)
    let switch_gate_optimal = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dep = ty_deployment(tp.arena_mut());
        let snap = ty_snapshot(tp.arena_mut());
        let pat = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let arm_ty = ty_switch_arm(tp.arena_mut());
        let dec = ty_switch_decision(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep);
        let vs = tp.arena_mut().mk_fvar(1, snap);
        let vp = tp.arena_mut().mk_fvar(2, pat);
        let vc = tp.arena_mut().mk_fvar(3, cert_ty);
        let varm = tp.arena_mut().mk_fvar(4, arm_ty);
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[vd, vs, vp, vc]);
        let h_acc = tp.arena_mut().mk_eq_typed(dec, cs, acc);
        let a_acc = tp.assume(h_acc);
        let auth = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[vd, vs, vp]);
        let s_snd = mk_c_imp(tp.arena_mut(), h_acc, auth);
        let snd = tp.ref_thm_concl(check_switch_sound, s_snd);
        let th_auth = tp.mp(&l, snd, a_acc);

        let arm_inst = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[vp]);
        let arm_cont = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let inst_v = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_inst]);
        let cont_v = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, arm_cont]);
        let smb = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[vd, vs, vp]);
        let gt = mk_nat_lt(tp.arena_mut(), cont_v, inst_v);
        let au_rhs = mk_c_and(tp.arena_mut(), smb, gt);
        let au_s = tp.arena_mut().mk_eq_typed(b, auth, au_rhs);
        let au = tp.ref_thm_concl(m.authorize_unfold, au_s);
        let both = tp.eq_mp(au, th_auth);
        let th_gt = tp.conj_r(&l, both); // cont_v < inst_v

        // Derive cont_v <= inst_v from cont_v < inst_v (S cont_v <= inst_v and cont_v <= S cont_v)
        let n = ty_nat(tp.arena_mut());
        let lt_u = {
            let z0 = tp.arena_mut().mk_fvar(0, n);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let sz0 = mk_nat_suc(tp.arena_mut(), z0);
            let lhs = mk_nat_lt(tp.arena_mut(), z0, z1);
            let rhs = mk_nat_le(tp.arena_mut(), sz0, z1);
            let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_lt_unfold, s);
            tp.inst_term(r, vec![(0, n, cont_v), (1, n, inst_v)])
        };
        let scont_le_inst = tp.eq_mp(lt_u, th_gt);
        let refl_c = ref_na_le_refl(tp, na, cont_v);
        let cont_le_scont = ref_na_le_suc_r(tp, na, cont_v, cont_v, refl_c);
        let scont = mk_nat_suc(tp.arena_mut(), cont_v);
        let cont_le_inst = ref_na_le_trans(tp, na, cont_v, scont, inst_v, cont_le_scont, scont_le_inst);

        let h_inst = tp.arena_mut().mk_eq_typed(arm_ty, varm, arm_inst);
        let h_cont = tp.arena_mut().mk_eq_typed(arm_ty, varm, arm_cont);
        let h_arm = mk_c_or(tp.arena_mut(), h_inst, h_cont);
        let a_arm = tp.assume(h_arm);
        let rv_c = tp.arena_mut().mk_const0(C_ROLLOUT_VALUE);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let r_d = tp.refl(vd);
        let r_s = tp.refl(vs);
        let r_iv = tp.refl(inst_v);

        let c_inst = {
            let a_i = tp.assume(h_inst);
            let rv_eq = tp.app_many_eq(rv_c, &[r_d, r_s, a_i]);
            let le_eq = tp.app2_eq(le_c, rv_eq, r_iv);
            let refl_iv = ref_na_le_refl(tp, na, inst_v);
            let th = tp.eq_mp_rev(le_eq, refl_iv);
            tp.disch(&l, h_inst, th)
        };
        let c_cont = {
            let a_c = tp.assume(h_cont);
            let rv_eq = tp.app_many_eq(rv_c, &[r_d, r_s, a_c]);
            let le_eq = tp.app2_eq(le_c, rv_eq, r_iv);
            let th = tp.eq_mp_rev(le_eq, cont_le_inst);
            tp.disch(&l, h_cont, th)
        };
        let le_arm = tp.or_elim(&l, a_arm, c_inst, c_cont);
        let imp_arm = tp.disch(&l, h_arm, le_arm);
        let all_arm = tp.forall_intro(&l, 4, arm_ty, imp_arm);
        let res = tp.conj(&l, th_auth, all_arm);
        tp.disch(&l, h_acc, res)
    })?;

    Ok(GodelSwitchCoreTheorems {
        model: m,
        policy_well_formed_bool_eq_true_iff,
        safe_patch_bool_eq_true_iff,
        eval_rollout_fuel_zero_fuel,
        eval_rollout_fuel_eq_of_ge,
        eval_rollout_unfold_step,
        eval_rollout_unfold,
        check_switch_sound,
        check_switch_reject_stale_snapshot,
        check_switch_reject_stale_cursor,
        check_switch_reject_stale_horizon,
        check_switch_reject_patch_hash_mismatch,
        check_switch_reject_forged_digest,
        check_switch_reject_unverified_migration,
        check_switch_reject_unsafe_patch,
        check_switch_reject_tie_or_worse,
        switch_strict_improvement,
        switch_gate_optimal,
    })
}

// ============================================================================
// Layer 2.4: Concrete Examples, Theorems #14–#23, Archive-Native Negative
//            Theorems, `NAT_TO_SW` Bridge, and Complete Lean-to-HOL-W Inventory
// ============================================================================

#[derive(Debug, Clone)]
pub struct GodelSwitchHashes {
    pub switch_gate_base: SwitchGateBaseHashes,
    pub core: GodelSwitchCoreTheorems,

    // WrongBaselineExample definitions
    pub wb_incumbent_worker_def: Hash,
    pub wb_worker_a_def: Hash,
    pub wb_worker_b_def: Hash,
    pub wb_halt_policy_def: Hash,
    pub wb_pending_b_policy_def: Hash,
    pub wb_patch_a_def: Hash,
    pub wb_patch_b_def: Hash,
    pub wb_deployment_def: Hash,
    pub wb_snapshot_def: Hash,
    pub wb_snapshot_unfold: Hash,

    // SelfModificationAndNegativeExamples definitions
    pub sm_base_worker_def: Hash,
    pub sm_slow_worker_def: Hash,
    pub sm_unsafe_worker_def: Hash,
    pub sm_fast_worker_def: Hash,
    pub sm_fast_migrated_worker_def: Hash,
    pub sm_halt_policy_def: Hash,
    pub sm_flat_levin_policy_def: Hash,
    pub sm_adaptive_levin_policy_def: Hash,
    pub sm_slow_patch_def: Hash,
    pub sm_unsafe_patch_def: Hash,
    pub sm_fast_worker_patch_def: Hash,
    pub sm_self_upgrade_patch_def: Hash,
    pub sm_bad_migration_patch_def: Hash,
    pub sm_deployment_def: Hash,
    pub sm_snapshot_def: Hash,
    pub sm_valid_cert_def: Hash,

    // Private helper theorems in GodelSwitch.lean
    pub wb_install_a_value: Hash,
    pub wb_continue_value: Hash,

    // Lean exported theorems #14–#23
    pub wrong_baseline_for_all_horizon: Hash,
    pub wrong_baseline_counterexample: Hash,
    pub wrong_baseline_tie_rejected: Hash,
    pub positive_self_modification_accepted: Hash,
    pub stale_snapshot_rejected: Hash,
    pub stale_cursor_rejected: Hash,
    pub stale_horizon_rejected: Hash,
    pub forged_cert_rejected: Hash,
    pub forged_bounds_cert_rejected: Hash,
    pub unverified_migration_rejected: Hash,

    // Archive-native negative & bridge theorems
    pub single_sample_rollout_does_not_entail_dominance: Hash,
    pub frozen_baseline_does_not_entail_dominance: Hash,
    pub nat_to_sw_def: Hash,
    pub nat_to_sw_zero: Hash,
    pub nat_to_sw_suc: Hash,
    pub nat_to_sw_add: Hash,
    pub nat_to_sw_le: Hash,
    pub nat_to_sw_lt: Hash,
}

// ---- Concrete Mirror Specs for Proof-Producing Rollout Evaluation ----

#[derive(Clone)]
struct ConcWorker {
    const_id: u32,
    def_hash: Hash,
    worker_id: u128,
    cost_per_job: u128,
    state_schema: u128,
    behavior_id: u128,
}

#[derive(Clone)]
struct ConcPolicy {
    const_id: u32,
    def_hash: Hash,
    policy_id: u128,
    order: Vec<u128>,
    prior_weights: Vec<u128>,
    step_cost: u128,
    search_budget_cap: u128,
}

#[derive(Clone)]
enum ConcPatchKind {
    WorkerUpgrade {
        new_worker: ConcWorker,
        migration_id: u128,
        next_policy: Option<ConcPolicy>,
    },
    PolicySelfUpgrade {
        new_policy: ConcPolicy,
    },
}

#[derive(Clone)]
struct ConcPatch {
    const_id: u32,
    def_hash: Hash,
    patch_id: u128,
    kind: ConcPatchKind,
    install_cost: u128,
    migration_cost: u128,
    proof_check_cost: u128,
}

#[derive(Clone)]
struct ConcDeployment {
    const_id: u32,
    def_hash: Hash,
    deployment_id: u128,
    spec_behavior_id: u128,
    job_reward: u128,
    switch_check_cost: u128,
    base_proof_check_cost: u128,
    allow_0_to_1_mig_42: bool,
    catalog: Vec<(u128, ConcPatch)>,
}

impl ConcWorker {
    fn mk_rhs(&self, a: &mut HolArena) -> TermId {
        let f0 = mk_nat_numeral(a, self.worker_id);
        let f1 = mk_nat_numeral(a, self.cost_per_job);
        let f2 = mk_nat_numeral(a, self.state_schema);
        let f3 = mk_nat_numeral(a, self.behavior_id);
        mk_c0(a, C_MK_WORKER, &[f0, f1, f2, f3])
    }
    fn prove_proj(&self, tp: &mut TheoryProof<'_>, m: &GodelSwitchModelHashes, field_id: u32, idx: usize) -> Step {
        let w_ty = ty_worker(tp.arena_mut());
        let c_tm = tp.arena_mut().mk_const0(self.const_id);
        let rhs = self.mk_rhs(tp.arena_mut());
        let s_def = tp.arena_mut().mk_eq_typed(w_ty, c_tm, rhs);
        let def_th = tp.ref_thm_concl(self.def_hash, s_def);
        let fc = tp.arena_mut().mk_const0(field_id);
        let t1 = tp.app_eq(fc, def_th);
        let ftys = ty_worker_fields(tp.arena_mut());
        let f0 = mk_nat_numeral(tp.arena_mut(), self.worker_id);
        let f1 = mk_nat_numeral(tp.arena_mut(), self.cost_per_job);
        let f2 = mk_nat_numeral(tp.arena_mut(), self.state_schema);
        let f3 = mk_nat_numeral(tp.arena_mut(), self.behavior_id);
        let t2 = ref_rec_proj(tp, &m.worker, C_MK_WORKER, field_id, idx, &ftys, &[f0, f1, f2, f3]);
        tp.trans(t1, t2)
    }
}

impl ConcPolicy {
    fn mk_rhs(&self, a: &mut HolArena) -> TermId {
        let f0 = mk_nat_numeral(a, self.policy_id);
        let f1 = mk_nat_list_lit(a, &self.order);
        let f2 = mk_nat_list_lit(a, &self.prior_weights);
        let f3 = mk_nat_numeral(a, self.step_cost);
        let f4 = mk_nat_numeral(a, self.search_budget_cap);
        mk_c0(a, C_MK_POLICY, &[f0, f1, f2, f3, f4])
    }
    fn prove_proj(&self, tp: &mut TheoryProof<'_>, m: &GodelSwitchModelHashes, field_id: u32, idx: usize) -> Step {
        let p_ty = ty_search_policy(tp.arena_mut());
        let c_tm = tp.arena_mut().mk_const0(self.const_id);
        let rhs = self.mk_rhs(tp.arena_mut());
        let s_def = tp.arena_mut().mk_eq_typed(p_ty, c_tm, rhs);
        let def_th = tp.ref_thm_concl(self.def_hash, s_def);
        let fc = tp.arena_mut().mk_const0(field_id);
        let t1 = tp.app_eq(fc, def_th);
        let ftys = ty_policy_fields(tp.arena_mut());
        let f0 = mk_nat_numeral(tp.arena_mut(), self.policy_id);
        let f1 = mk_nat_list_lit(tp.arena_mut(), &self.order);
        let f2 = mk_nat_list_lit(tp.arena_mut(), &self.prior_weights);
        let f3 = mk_nat_numeral(tp.arena_mut(), self.step_cost);
        let f4 = mk_nat_numeral(tp.arena_mut(), self.search_budget_cap);
        let t2 = ref_rec_proj(tp, &m.policy, C_MK_POLICY, field_id, idx, &ftys, &[f0, f1, f2, f3, f4]);
        tp.trans(t1, t2)
    }
}

impl ConcPatch {
    fn mk_kind_tm(&self, a: &mut HolArena) -> TermId {
        let pol_ty = ty_search_policy(a);
        match &self.kind {
            ConcPatchKind::WorkerUpgrade {
                new_worker,
                migration_id,
                next_policy,
            } => {
                let w_tm = a.mk_const0(new_worker.const_id);
                let m_tm = mk_nat_numeral(a, *migration_id);
                let np_tm = match next_policy {
                    None => mk_none(a, pol_ty),
                    Some(p) => {
                        let p_tm = a.mk_const0(p.const_id);
                        mk_some(a, pol_ty, p_tm)
                    }
                };
                mk_c0(a, C_PK_WORKER_UPGRADE, &[w_tm, m_tm, np_tm])
            }
            ConcPatchKind::PolicySelfUpgrade { new_policy } => {
                let p_tm = a.mk_const0(new_policy.const_id);
                mk_c0(a, C_PK_POLICY_SELF_UPGRADE, &[p_tm])
            }
        }
    }
    fn mk_rhs(&self, a: &mut HolArena) -> TermId {
        let f0 = mk_nat_numeral(a, self.patch_id);
        let f1 = self.mk_kind_tm(a);
        let f2 = mk_nat_numeral(a, self.install_cost);
        let f3 = mk_nat_numeral(a, self.migration_cost);
        let f4 = mk_nat_numeral(a, self.proof_check_cost);
        mk_c0(a, C_MK_PATCH, &[f0, f1, f2, f3, f4])
    }
    fn prove_proj(&self, tp: &mut TheoryProof<'_>, m: &GodelSwitchModelHashes, field_id: u32, idx: usize) -> Step {
        let pat_ty = ty_patch(tp.arena_mut());
        let c_tm = tp.arena_mut().mk_const0(self.const_id);
        let rhs = self.mk_rhs(tp.arena_mut());
        let s_def = tp.arena_mut().mk_eq_typed(pat_ty, c_tm, rhs);
        let def_th = tp.ref_thm_concl(self.def_hash, s_def);
        let fc = tp.arena_mut().mk_const0(field_id);
        let t1 = tp.app_eq(fc, def_th);
        let ftys = ty_patch_fields(tp.arena_mut());
        let f0 = mk_nat_numeral(tp.arena_mut(), self.patch_id);
        let f1 = self.mk_kind_tm(tp.arena_mut());
        let f2 = mk_nat_numeral(tp.arena_mut(), self.install_cost);
        let f3 = mk_nat_numeral(tp.arena_mut(), self.migration_cost);
        let f4 = mk_nat_numeral(tp.arena_mut(), self.proof_check_cost);
        let t2 = ref_rec_proj(tp, &m.patch, C_MK_PATCH, field_id, idx, &ftys, &[f0, f1, f2, f3, f4]);
        tp.trans(t1, t2)
    }
    fn apply_cost(&self) -> u128 {
        self.proof_check_cost + self.migration_cost + self.install_cost
    }
    fn prove_apply_cost(&self, tp: &mut TheoryProof<'_>, m: &GodelSwitchModelHashes) -> Step {
        let n = ty_nat(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let p_tm = tp.arena_mut().mk_const0(self.const_id);
        let u = {
            let zp = tp.arena_mut().mk_fvar(0, pat_ty);
            let pc = mk_c0(tp.arena_mut(), C_PATCH_PROOF_CHECK_COST, &[zp]);
            let mc = mk_c0(tp.arena_mut(), C_PATCH_MIGRATION_COST, &[zp]);
            let ic = mk_c0(tp.arena_mut(), C_PATCH_INSTALL_COST, &[zp]);
            let s1 = mk_nat_add(tp.arena_mut(), pc, mc);
            let rhs = mk_nat_add(tp.arena_mut(), s1, ic);
            let lhs = mk_c0(tp.arena_mut(), C_PATCH_APPLY_COST, &[zp]);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(m.patch_apply_cost_unfold, s);
            tp.inst_term(r, vec![(0, pat_ty, p_tm)])
        };
        let e_pc = self.prove_proj(tp, m, C_PATCH_PROOF_CHECK_COST, 4);
        let e_mc = self.prove_proj(tp, m, C_PATCH_MIGRATION_COST, 3);
        let e_ic = self.prove_proj(tp, m, C_PATCH_INSTALL_COST, 2);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let t1 = tp.app2_eq(add_c, e_pc, e_mc);
        let t2 = prove_nat_add(tp, &m.na, self.proof_check_cost, self.migration_cost);
        let t12 = tp.trans(t1, t2);
        let t3 = tp.app2_eq(add_c, t12, e_ic);
        let t4 = prove_nat_add(tp, &m.na, self.proof_check_cost + self.migration_cost, self.install_cost);
        tp.trans_chain(&[u, t3, t4])
    }
}

impl ConcDeployment {
    fn mk_vm_lam(&self, a: &mut HolArena) -> TermId {
        let n = ty_nat(a);
        let v0 = a.mk_fvar(0, n);
        let v1 = a.mk_fvar(1, n);
        let v2 = a.mk_fvar(2, n);
        let nz = mk_nat_zero(a);
        let eq01 = a.mk_eq_typed(n, v0, v1);
        let eq2z = a.mk_eq_typed(n, v2, nz);
        let br1 = mk_c_and(a, eq01, eq2z);
        let body = if self.allow_0_to_1_mig_42 {
            let one = mk_nat_numeral(a, 1);
            let k42 = mk_nat_numeral(a, 42);
            let e0z = a.mk_eq_typed(n, v0, nz);
            let e11 = a.mk_eq_typed(n, v1, one);
            let e242 = a.mk_eq_typed(n, v2, k42);
            let a1 = mk_c_and(a, e0z, e11);
            let br2 = mk_c_and(a, a1, e242);
            mk_c_or(a, br1, br2)
        } else {
            br1
        };
        mk_lam_many(a, &[(0, n), (1, n), (2, n)], body)
    }
    fn mk_cat_lam(&self, a: &mut HolArena) -> TermId {
        let n = ty_nat(a);
        let pat_ty = ty_patch(a);
        let op_pat = ty_option(a, pat_ty);
        let vid = a.mk_fvar(0, n);
        let mut body = mk_none(a, pat_ty);
        for (cid, patch) in self.catalog.iter().rev() {
            let k = mk_nat_numeral(a, *cid);
            let cond = a.mk_eq_typed(n, vid, k);
            let p_tm = a.mk_const0(patch.const_id);
            let sp = mk_some(a, pat_ty, p_tm);
            body = mk_c_cond(a, op_pat, cond, sp, body);
        }
        mk_lam(a, 0, n, body)
    }
    fn mk_rhs(&self, a: &mut HolArena) -> TermId {
        let f0 = mk_nat_numeral(a, self.deployment_id);
        let f1 = mk_nat_numeral(a, self.spec_behavior_id);
        let f2 = mk_nat_numeral(a, self.job_reward);
        let f3 = mk_nat_numeral(a, self.switch_check_cost);
        let f4 = mk_nat_numeral(a, self.base_proof_check_cost);
        let f5 = self.mk_vm_lam(a);
        let f6 = self.mk_cat_lam(a);
        mk_c0(a, C_MK_DEPLOYMENT, &[f0, f1, f2, f3, f4, f5, f6])
    }
    fn prove_proj(&self, tp: &mut TheoryProof<'_>, m: &GodelSwitchModelHashes, field_id: u32, idx: usize) -> Step {
        let dep_ty = ty_deployment(tp.arena_mut());
        let c_tm = tp.arena_mut().mk_const0(self.const_id);
        let rhs = self.mk_rhs(tp.arena_mut());
        let s_def = tp.arena_mut().mk_eq_typed(dep_ty, c_tm, rhs);
        let def_th = tp.ref_thm_concl(self.def_hash, s_def);
        let fc = tp.arena_mut().mk_const0(field_id);
        let t1 = tp.app_eq(fc, def_th);
        let ftys = ty_deployment_fields(tp.arena_mut());
        let f0 = mk_nat_numeral(tp.arena_mut(), self.deployment_id);
        let f1 = mk_nat_numeral(tp.arena_mut(), self.spec_behavior_id);
        let f2 = mk_nat_numeral(tp.arena_mut(), self.job_reward);
        let f3 = mk_nat_numeral(tp.arena_mut(), self.switch_check_cost);
        let f4 = mk_nat_numeral(tp.arena_mut(), self.base_proof_check_cost);
        let f5 = self.mk_vm_lam(tp.arena_mut());
        let f6 = self.mk_cat_lam(tp.arena_mut());
        let t2 = ref_rec_proj(
            tp,
            &m.deployment,
            C_MK_DEPLOYMENT,
            field_id,
            idx,
            &ftys,
            &[f0, f1, f2, f3, f4, f5, f6],
        );
        tp.trans(t1, t2)
    }
    fn eff_check_cost(&self) -> u128 {
        1u128.max(self.switch_check_cost)
    }
    fn prove_eff_check_cost(&self, tp: &mut TheoryProof<'_>, m: &GodelSwitchModelHashes) -> Step {
        let n = ty_nat(tp.arena_mut());
        let dep_ty = ty_deployment(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(self.const_id);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let u = {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let scc = mk_c0(tp.arena_mut(), C_DEP_SWITCH_CHECK_COST, &[zd]);
            let rhs = mk_nat_max(tp.arena_mut(), one, scc);
            let lhs = mk_c0(tp.arena_mut(), C_EFF_SWITCH_CHECK_COST, &[zd]);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(m.eff_switch_check_cost_unfold, s);
            tp.inst_term(r, vec![(0, dep_ty, d_tm)])
        };
        let e_scc = self.prove_proj(tp, m, C_DEP_SWITCH_CHECK_COST, 3);
        let max_c = tp.arena_mut().mk_const0(C_NAT_MAX);
        let r1 = tp.refl(one);
        let t1 = tp.app2_eq(max_c, r1, e_scc);
        let t2 = prove_nat_max(tp, &m.na, 1, self.switch_check_cost);
        tp.trans_chain(&[u, t1, t2])
    }
    fn prove_vm(
        &self,
        tp: &mut TheoryProof<'_>,
        m: &GodelSwitchModelHashes,
        old_s: u128,
        new_s: u128,
        mig: u128,
    ) -> (bool, Step) {
        let vm_proj = self.prove_proj(tp, m, C_DEP_VALID_MIGRATION, 5);
        let a0 = mk_nat_numeral(tp.arena_mut(), old_s);
        let a1 = mk_nat_numeral(tp.arena_mut(), new_s);
        let a2 = mk_nat_numeral(tp.arena_mut(), mig);
        let r0 = tp.refl(a0);
        let r1 = tp.refl(a1);
        let r2 = tp.refl(a2);
        let e1 = tp.mk_comb(vm_proj, r0);
        let e2 = tp.mk_comb(e1, r1);
        let e3 = tp.mk_comb(e2, r2);
        let lam = self.mk_vm_lam(tp.arena_mut());
        let b = tp.beta_n(lam, &[a0, a1, a2]);
        let eq01 = prove_nat_eq_bool(tp, &m.na, old_s, new_s);
        let eq2z = prove_nat_eq_bool(tp, &m.na, mig, 0);
        let and_c = tp.arena_mut().mk_const0(C_AND);
        let br1_a = tp.app2_eq(and_c, eq01, eq2z);
        let br1_val = old_s == new_s && mig == 0;
        let br1_b = prove_bool_and(tp, &m.na, old_s == new_s, mig == 0);
        let br1_eq = tp.trans(br1_a, br1_b);
        if !self.allow_0_to_1_mig_42 {
            return (br1_val, tp.trans_chain(&[e3, b, br1_eq]));
        }
        let e0z = prove_nat_eq_bool(tp, &m.na, old_s, 0);
        let e11 = prove_nat_eq_bool(tp, &m.na, new_s, 1);
        let e242 = prove_nat_eq_bool(tp, &m.na, mig, 42);
        let a1_eq1 = tp.app2_eq(and_c, e0z, e11);
        let a1_val = old_s == 0 && new_s == 1;
        let a1_eq2 = prove_bool_and(tp, &m.na, old_s == 0, new_s == 1);
        let a1_eq = tp.trans(a1_eq1, a1_eq2);
        let br2_a = tp.app2_eq(and_c, a1_eq, e242);
        let br2_val = a1_val && mig == 42;
        let br2_b = prove_bool_and(tp, &m.na, a1_val, mig == 42);
        let br2_eq = tp.trans(br2_a, br2_b);
        let or_c = tp.arena_mut().mk_const0(C_OR);
        let o1 = tp.app2_eq(or_c, br1_eq, br2_eq);
        let o2 = prove_bool_or(tp, &m.na, br1_val, br2_val);
        (br1_val || br2_val, tp.trans_chain(&[e3, b, o1, o2]))
    }
    fn prove_catalog(
        &self,
        tp: &mut TheoryProof<'_>,
        m: &GodelSwitchModelHashes,
        cand_id: u128,
    ) -> (Option<ConcPatch>, Step) {
        let l = &m.na.nl.logic;
        let pat_ty = ty_patch(tp.arena_mut());
        let op_pat = ty_option(tp.arena_mut(), pat_ty);
        let cat_proj = self.prove_proj(tp, m, C_DEP_CATALOG, 6);
        let cid_tm = mk_nat_numeral(tp.arena_mut(), cand_id);
        let rc = tp.refl(cid_tm);
        let e1 = tp.mk_comb(cat_proj, rc);
        let lam = self.mk_cat_lam(tp.arena_mut());
        let b = tp.beta(lam, cid_tm);

        // Build chain of conditionals from outer to inner until match or NONE
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![op_pat]);
        let mut cur_eq = tp.trans(e1, b);
        for idx in 0..self.catalog.len() {
            let (entry_id, ref patch) = self.catalog[idx];
            let p_tm = tp.arena_mut().mk_const0(patch.const_id);
            let sp = mk_some(tp.arena_mut(), pat_ty, p_tm);
            // Build remaining else-branch term
            let mut else_tm = mk_none(tp.arena_mut(), pat_ty);
            for (eid, ep) in self.catalog[idx + 1..].iter().rev() {
                let k = mk_nat_numeral(tp.arena_mut(), *eid);
                let nat_ty = ty_nat(tp.arena_mut());
                let cnd = tp.arena_mut().mk_eq_typed(nat_ty, cid_tm, k);
                let ep_tm = tp.arena_mut().mk_const0(ep.const_id);
                let sep = mk_some(tp.arena_mut(), pat_ty, ep_tm);
                else_tm = mk_c_cond(tp.arena_mut(), op_pat, cnd, sep, else_tm);
            }
            let eq_b = prove_nat_eq_bool(tp, &m.na, cand_id, entry_id);
            let r_sp = tp.refl(sp);
            let r_el = tp.refl(else_tm);
            let c_eq = tp.app_many_eq(cond_c, &[eq_b, r_sp, r_el]);
            if cand_id == entry_id {
                let ct_s = tp.cond_true_step(l, op_pat, sp, else_tm);
                let full = tp.trans_chain(&[cur_eq, c_eq, ct_s]);
                return (Some(patch.clone()), full);
            } else {
                let cf_s = tp.cond_false_step(l, op_pat, sp, else_tm);
                cur_eq = tp.trans_chain(&[cur_eq, c_eq, cf_s]);
            }
        }
        (None, cur_eq)
    }
}

fn prove_conc_frozen_jobs(
    tp: &mut TheoryProof<'_>,
    m: &GodelSwitchModelHashes,
    dep: &ConcDeployment,
    worker: &ConcWorker,
    fuel: u128,
) -> (u128, Step) {
    let n = ty_nat(tp.arena_mut());
    let dep_ty = ty_deployment(tp.arena_mut());
    let w_ty = ty_worker(tp.arena_mut());
    let d_tm = tp.arena_mut().mk_const0(dep.const_id);
    let w_tm = tp.arena_mut().mk_const0(worker.const_id);
    let f_tm = mk_nat_numeral(tp.arena_mut(), fuel);
    let one = mk_nat_numeral(tp.arena_mut(), 1);
    let u = {
        let zd = tp.arena_mut().mk_fvar(0, dep_ty);
        let zw = tp.arena_mut().mk_fvar(1, w_ty);
        let zf = tp.arena_mut().mk_fvar(2, n);
        let cpj = mk_c0(tp.arena_mut(), C_WORKER_COST_PER_JOB, &[zw]);
        let st = mk_nat_max(tp.arena_mut(), one, cpj);
        let jobs = mk_nat_div(tp.arena_mut(), zf, st);
        let rew = mk_c0(tp.arena_mut(), C_DEP_JOB_REWARD, &[zd]);
        let rhs = mk_nat_mul(tp.arena_mut(), jobs, rew);
        let lhs = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[zd, zw, zf]);
        let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
        let r = tp.ref_thm_concl(m.frozen_jobs_unfold, s);
        tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, w_ty, w_tm), (2, n, f_tm)])
    };
    let e_cpj = worker.prove_proj(tp, m, C_WORKER_COST_PER_JOB, 1);
    let max_c = tp.arena_mut().mk_const0(C_NAT_MAX);
    let r1 = tp.refl(one);
    let m1 = tp.app2_eq(max_c, r1, e_cpj);
    let m2 = prove_nat_max(tp, &m.na, 1, worker.cost_per_job);
    let st_eq = tp.trans(m1, m2);
    let step_v = 1u128.max(worker.cost_per_job);
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let rf = tp.refl(f_tm);
    let d1 = tp.app2_eq(div_c, rf, st_eq);
    let (d2, _) = prove_nat_div_mod(tp, &m.na, fuel, step_v);
    let jobs_eq = tp.trans(d1, d2);
    let jobs_v = fuel / step_v;
    let rew_eq = dep.prove_proj(tp, m, C_DEP_JOB_REWARD, 2);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let p1 = tp.app2_eq(mul_c, jobs_eq, rew_eq);
    let p2 = prove_nat_mul(tp, &m.na, jobs_v, dep.job_reward);
    (jobs_v * dep.job_reward, tp.trans_chain(&[u, p1, p2]))
}

fn prove_conc_policy_wf_bool(
    tp: &mut TheoryProof<'_>,
    m: &GodelSwitchModelHashes,
    pol: &ConcPolicy,
) -> (bool, Step) {
    let b = tp.arena().ty_bool();
    let n = ty_nat(tp.arena_mut());
    let pol_ty = ty_search_policy(tp.arena_mut());
    let p_tm = tp.arena_mut().mk_const0(pol.const_id);
    let nz = mk_nat_zero(tp.arena_mut());
    let u = {
        let zp = tp.arena_mut().mk_fvar(0, pol_ty);
        let sc = mk_c0(tp.arena_mut(), C_POLICY_STEP_COST, &[zp]);
        let c1 = mk_nat_lt(tp.arena_mut(), nz, sc);
        let pw = mk_c0(tp.arena_mut(), C_POLICY_PRIOR_WEIGHTS, &[zp]);
        let po = mk_c0(tp.arena_mut(), C_POLICY_ORDER, &[zp]);
        let lw = mk_list_len(tp.arena_mut(), n, pw);
        let lo = mk_list_len(tp.arena_mut(), n, po);
        let c2 = tp.arena_mut().mk_eq_typed(n, lw, lo);
        let rhs = mk_c_and(tp.arena_mut(), c1, c2);
        let lhs = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[zp]);
        let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = tp.ref_thm_concl(m.policy_well_formed_bool_unfold, s);
        tp.inst_term(r, vec![(0, pol_ty, p_tm)])
    };
    let e_sc = pol.prove_proj(tp, m, C_POLICY_STEP_COST, 3);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let rz = tp.refl(nz);
    let lt1 = tp.app2_eq(lt_c, rz, e_sc);
    let lt2 = prove_nat_lt_eq(tp, &m.na, 0, pol.step_cost);
    let c1_eq = tp.trans(lt1, lt2);
    let c1_v = 0 < pol.step_cost;

    let e_pw = pol.prove_proj(tp, m, C_POLICY_PRIOR_WEIGHTS, 2);
    let e_po = pol.prove_proj(tp, m, C_POLICY_ORDER, 1);
    let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![n]);
    let lw1 = tp.app_eq(len_c, e_pw);
    let pw_tms: Vec<TermId> = pol.prior_weights.iter().map(|&v| mk_nat_numeral(tp.arena_mut(), v)).collect();
    let lw2 = prove_list_len(tp, &m.na, n, &pw_tms);
    let lw_eq = tp.trans(lw1, lw2);
    let lo1 = tp.app_eq(len_c, e_po);
    let po_tms: Vec<TermId> = pol.order.iter().map(|&v| mk_nat_numeral(tp.arena_mut(), v)).collect();
    let lo2 = prove_list_len(tp, &m.na, n, &po_tms);
    let lo_eq = tp.trans(lo1, lo2);
    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![n]);
    let c2_1 = tp.app2_eq(eq_c, lw_eq, lo_eq);
    let c2_2 = prove_nat_eq_bool(tp, &m.na, pol.prior_weights.len() as u128, pol.order.len() as u128);
    let c2_eq = tp.trans(c2_1, c2_2);
    let c2_v = pol.prior_weights.len() == pol.order.len();

    let and_c = tp.arena_mut().mk_const0(C_AND);
    let a1 = tp.app2_eq(and_c, c1_eq, c2_eq);
    let a2 = prove_bool_and(tp, &m.na, c1_v, c2_v);
    (c1_v && c2_v, tp.trans_chain(&[u, a1, a2]))
}

fn prove_conc_safe_patch_bool(
    tp: &mut TheoryProof<'_>,
    m: &GodelSwitchModelHashes,
    dep: &ConcDeployment,
    worker: &ConcWorker,
    patch: &ConcPatch,
) -> (bool, Step) {
    let b = tp.arena().ty_bool();
    let n = ty_nat(tp.arena_mut());
    let w_ty = ty_worker(tp.arena_mut());
    let pol_ty = ty_search_policy(tp.arena_mut());
    let op_pol = ty_option(tp.arena_mut(), pol_ty);
    let dep_ty = ty_deployment(tp.arena_mut());
    let pat_ty = ty_patch(tp.arena_mut());
    let d_tm = tp.arena_mut().mk_const0(dep.const_id);
    let w_tm = tp.arena_mut().mk_const0(worker.const_id);
    let p_tm = tp.arena_mut().mk_const0(patch.const_id);
    let ct = mk_c_true(tp.arena_mut());
    let nz = mk_nat_zero(tp.arena_mut());

    // Build f_wu and f_psu matching safe_patch_bool_unfold
    let sbeh = mk_c0(tp.arena_mut(), C_DEP_SPEC_BEHAVIOR_ID, &[d_tm]);
    let f_wu = {
        let vnw = tp.arena_mut().mk_fvar(3, w_ty);
        let vmig = tp.arena_mut().mk_fvar(4, n);
        let vnp = tp.arena_mut().mk_fvar(5, op_pol);
        let nw_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[vnw]);
        let c1 = tp.arena_mut().mk_eq_typed(n, nw_beh, sbeh);
        let nw_cost = mk_c0(tp.arena_mut(), C_WORKER_COST_PER_JOB, &[vnw]);
        let c2 = mk_nat_lt(tp.arena_mut(), nz, nw_cost);
        let act_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[w_tm]);
        let nw_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[vnw]);
        let vm_fn = mk_c0(tp.arena_mut(), C_DEP_VALID_MIGRATION, &[d_tm]);
        let c3 = mk_app3(tp.arena_mut(), vm_fn, act_sch, nw_sch, vmig);
        let zpol = tp.arena_mut().mk_fvar(6, pol_ty);
        let pwf_z = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[zpol]);
        let lam_z = mk_lam(tp.arena_mut(), 6, pol_ty, pwf_z);
        let c4 = mk_opt_case(tp.arena_mut(), pol_ty, b, vnp, ct, lam_z);
        let c12 = mk_c_and(tp.arena_mut(), c1, c2);
        let c123 = mk_c_and(tp.arena_mut(), c12, c3);
        let body = mk_c_and(tp.arena_mut(), c123, c4);
        mk_lam_many(tp.arena_mut(), &[(3, w_ty), (4, n), (5, op_pol)], body)
    };
    let f_psu = {
        let vnp2 = tp.arena_mut().mk_fvar(7, pol_ty);
        let w_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[w_tm]);
        let p1 = tp.arena_mut().mk_eq_typed(n, w_beh, sbeh);
        let p2 = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[vnp2]);
        let body = mk_c_and(tp.arena_mut(), p1, p2);
        mk_lam(tp.arena_mut(), 7, pol_ty, body)
    };
    let u = {
        let zd = tp.arena_mut().mk_fvar(0, dep_ty);
        let zw = tp.arena_mut().mk_fvar(1, w_ty);
        let zp = tp.arena_mut().mk_fvar(2, pat_ty);
        let zpk = mk_c0(tp.arena_mut(), C_PATCH_KIND, &[zp]);
        let zsbeh = mk_c0(tp.arena_mut(), C_DEP_SPEC_BEHAVIOR_ID, &[zd]);
        let vnw = tp.arena_mut().mk_fvar(3, w_ty);
        let vmig = tp.arena_mut().mk_fvar(4, n);
        let vnp = tp.arena_mut().mk_fvar(5, op_pol);
        let nw_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[vnw]);
        let c1 = tp.arena_mut().mk_eq_typed(n, nw_beh, zsbeh);
        let nw_cost = mk_c0(tp.arena_mut(), C_WORKER_COST_PER_JOB, &[vnw]);
        let c2 = mk_nat_lt(tp.arena_mut(), nz, nw_cost);
        let act_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[zw]);
        let nw_sch = mk_c0(tp.arena_mut(), C_WORKER_STATE_SCHEMA, &[vnw]);
        let vm_fn = mk_c0(tp.arena_mut(), C_DEP_VALID_MIGRATION, &[zd]);
        let c3 = mk_app3(tp.arena_mut(), vm_fn, act_sch, nw_sch, vmig);
        let zpol = tp.arena_mut().mk_fvar(6, pol_ty);
        let pwf_z = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[zpol]);
        let lam_z = mk_lam(tp.arena_mut(), 6, pol_ty, pwf_z);
        let c4 = mk_opt_case(tp.arena_mut(), pol_ty, b, vnp, ct, lam_z);
        let c12 = mk_c_and(tp.arena_mut(), c1, c2);
        let c123 = mk_c_and(tp.arena_mut(), c12, c3);
        let body = mk_c_and(tp.arena_mut(), c123, c4);
        let fw = mk_lam_many(tp.arena_mut(), &[(3, w_ty), (4, n), (5, op_pol)], body);
        let vnp2 = tp.arena_mut().mk_fvar(7, pol_ty);
        let w_beh = mk_c0(tp.arena_mut(), C_WORKER_BEHAVIOR_ID, &[zw]);
        let p1 = tp.arena_mut().mk_eq_typed(n, w_beh, zsbeh);
        let p2 = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[vnp2]);
        let pb = mk_c_and(tp.arena_mut(), p1, p2);
        let fp = mk_lam(tp.arena_mut(), 7, pol_ty, pb);
        let rhs = mk_pk_case(tp.arena_mut(), b, zpk, fw, fp);
        let lhs = mk_c0(tp.arena_mut(), C_SAFE_PATCH_BOOL, &[zd, zw, zp]);
        let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = tp.ref_thm_concl(m.safe_patch_bool_unfold, s);
        tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, w_ty, w_tm), (2, pat_ty, p_tm)])
    };

    let pk_proj = patch.prove_proj(tp, m, C_PATCH_KIND, 1);
    let pkc_c = tp.arena_mut().mk_const(C_PK_CASE, vec![b]);
    let r_fw = tp.refl(f_wu);
    let r_fp = tp.refl(f_psu);
    let e_pk = tp.app_many_eq(pkc_c, &[pk_proj, r_fw, r_fp]);
    let f_wu_ty = ty_fun_many(tp.arena_mut(), &[w_ty, n, op_pol], b);
    let f_psu_ty = tp.arena_mut().ty_fun(pol_ty, b);
    let eq_n_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![n]);
    let and_c = tp.arena_mut().mk_const0(C_AND);

    match &patch.kind {
        ConcPatchKind::WorkerUpgrade {
            new_worker,
            migration_id,
            next_policy,
        } => {
            let nw_tm = tp.arena_mut().mk_const0(new_worker.const_id);
            let mig_tm = mk_nat_numeral(tp.arena_mut(), *migration_id);
            let np_tm = match next_policy {
                None => mk_none(tp.arena_mut(), pol_ty),
                Some(p) => {
                    let ptm = tp.arena_mut().mk_const0(p.const_id);
                    mk_some(tp.arena_mut(), pol_ty, ptm)
                }
            };
            let pk_red = {
                let tv0 = tp.arena_mut().ty_var(0);
                let zfw_ty = ty_fun_many(tp.arena_mut(), &[w_ty, n, op_pol], tv0);
                let zfp_ty = tp.arena_mut().ty_fun(pol_ty, tv0);
                let zw = tp.arena_mut().mk_fvar(0, w_ty);
                let zm = tp.arena_mut().mk_fvar(1, n);
                let znp = tp.arena_mut().mk_fvar(2, op_pol);
                let zfw = tp.arena_mut().mk_fvar(3, zfw_ty);
                let zfp = tp.arena_mut().mk_fvar(4, zfp_ty);
                let zwu = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[zw, zm, znp]);
                let lhs = mk_pk_case(tp.arena_mut(), tv0, zwu, zfw, zfp);
                let rhs = mk_app3(tp.arena_mut(), zfw, zw, zm, znp);
                let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
                let r = tp.ref_thm_concl(m.pk_case_wu, s);
                let rt = tp.inst_type(r, vec![(0, b)]);
                tp.inst_term(
                    rt,
                    vec![
                        (0, w_ty, nw_tm),
                        (1, n, mig_tm),
                        (2, op_pol, np_tm),
                        (3, f_wu_ty, f_wu),
                        (4, f_psu_ty, f_psu),
                    ],
                )
            };
            let bt = tp.beta_n(f_wu, &[nw_tm, mig_tm, np_tm]);

            // c1: nw.behaviorId = dep.specBehaviorId
            let e_nwb = new_worker.prove_proj(tp, m, C_WORKER_BEHAVIOR_ID, 3);
            let e_sb = dep.prove_proj(tp, m, C_DEP_SPEC_BEHAVIOR_ID, 1);
            let c1_a = tp.app2_eq(eq_n_c, e_nwb, e_sb);
            let c1_b = prove_nat_eq_bool(tp, &m.na, new_worker.behavior_id, dep.spec_behavior_id);
            let c1_eq = tp.trans(c1_a, c1_b);
            let c1_v = new_worker.behavior_id == dep.spec_behavior_id;

            // c2: 0 < nw.costPerJob
            let e_nwc = new_worker.prove_proj(tp, m, C_WORKER_COST_PER_JOB, 1);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let rz = tp.refl(nz);
            let c2_a = tp.app2_eq(lt_c, rz, e_nwc);
            let c2_b = prove_nat_lt_eq(tp, &m.na, 0, new_worker.cost_per_job);
            let c2_eq = tp.trans(c2_a, c2_b);
            let c2_v = 0 < new_worker.cost_per_job;

            // c3: validMigration
            let e_as = worker.prove_proj(tp, m, C_WORKER_STATE_SCHEMA, 2);
            let e_ns = new_worker.prove_proj(tp, m, C_WORKER_STATE_SCHEMA, 2);
            let vm_fn = mk_c0(tp.arena_mut(), C_DEP_VALID_MIGRATION, &[d_tm]);
            let r_mig = tp.refl(mig_tm);
            let c3_a = tp.app_many_eq(vm_fn, &[e_as, e_ns, r_mig]);
            let (c3_v, c3_b) = dep.prove_vm(tp, m, worker.state_schema, new_worker.state_schema, *migration_id);
            let c3_eq = tp.trans(c3_a, c3_b);

            // c4: opt_case next_policy TRUE (\p. PWF_BOOL p)
            let lam_z = {
                let zpol = tp.arena_mut().mk_fvar(6, pol_ty);
                let pwf_z = mk_c0(tp.arena_mut(), C_POLICY_WELL_FORMED_BOOL, &[zpol]);
                mk_lam(tp.arena_mut(), 6, pol_ty, pwf_z)
            };
            let pb_ty = tp.arena_mut().ty_fun(pol_ty, b);
            let (c4_v, c4_eq) = match next_policy {
                None => {
                    let tv0 = tp.arena_mut().ty_var(0);
                    let tv1 = tp.arena_mut().ty_var(1);
                    let f01 = tp.arena_mut().ty_fun(tv0, tv1);
                    let zn = tp.arena_mut().mk_fvar(0, tv1);
                    let zs = tp.arena_mut().mk_fvar(1, f01);
                    let nn0 = mk_none(tp.arena_mut(), tv0);
                    let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, nn0, zn, zs);
                    let s = tp.arena_mut().mk_eq_typed(tv1, lhs, zn);
                    let r = tp.ref_thm_concl(m.na.opt_case_none, s);
                    let rt = tp.inst_type(r, vec![(0, pol_ty), (1, b)]);
                    (true, tp.inst_term(rt, vec![(0, b, ct), (1, pb_ty, lam_z)]))
                }
                Some(np) => {
                    let np_c = tp.arena_mut().mk_const0(np.const_id);
                    let ocs = {
                        let tv0 = tp.arena_mut().ty_var(0);
                        let tv1 = tp.arena_mut().ty_var(1);
                        let f01 = tp.arena_mut().ty_fun(tv0, tv1);
                        let zx = tp.arena_mut().mk_fvar(0, tv0);
                        let zn = tp.arena_mut().mk_fvar(1, tv1);
                        let zs = tp.arena_mut().mk_fvar(2, f01);
                        let sx = mk_some(tp.arena_mut(), tv0, zx);
                        let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, sx, zn, zs);
                        let rhs = tp.arena_mut().mk_app(zs, zx);
                        let s = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
                        let r = tp.ref_thm_concl(m.na.opt_case_some, s);
                        let rt = tp.inst_type(r, vec![(0, pol_ty), (1, b)]);
                        tp.inst_term(rt, vec![(0, pol_ty, np_c), (1, b, ct), (2, pb_ty, lam_z)])
                    };
                    let bl = tp.beta(lam_z, np_c);
                    let (v, ev) = prove_conc_policy_wf_bool(tp, m, np);
                    (v, tp.trans_chain(&[ocs, bl, ev]))
                }
            };

            let c12_a = tp.app2_eq(and_c, c1_eq, c2_eq);
            let c12_b = prove_bool_and(tp, &m.na, c1_v, c2_v);
            let c12_eq = tp.trans(c12_a, c12_b);
            let c12_v = c1_v && c2_v;

            let c123_a = tp.app2_eq(and_c, c12_eq, c3_eq);
            let c123_b = prove_bool_and(tp, &m.na, c12_v, c3_v);
            let c123_eq = tp.trans(c123_a, c123_b);
            let c123_v = c12_v && c3_v;

            let c1234_a = tp.app2_eq(and_c, c123_eq, c4_eq);
            let c1234_b = prove_bool_and(tp, &m.na, c123_v, c4_v);
            let c1234_eq = tp.trans(c1234_a, c1234_b);
            (c123_v && c4_v, tp.trans_chain(&[u, e_pk, pk_red, bt, c1234_eq]))
        }
        ConcPatchKind::PolicySelfUpgrade { new_policy } => {
            let np_tm = tp.arena_mut().mk_const0(new_policy.const_id);
            let pk_red = {
                let tv0 = tp.arena_mut().ty_var(0);
                let zfw_ty = ty_fun_many(tp.arena_mut(), &[w_ty, n, op_pol], tv0);
                let zfp_ty = tp.arena_mut().ty_fun(pol_ty, tv0);
                let zpol = tp.arena_mut().mk_fvar(0, pol_ty);
                let zfw = tp.arena_mut().mk_fvar(1, zfw_ty);
                let zfp = tp.arena_mut().mk_fvar(2, zfp_ty);
                let zpsu = mk_c0(tp.arena_mut(), C_PK_POLICY_SELF_UPGRADE, &[zpol]);
                let lhs = mk_pk_case(tp.arena_mut(), tv0, zpsu, zfw, zfp);
                let rhs = tp.arena_mut().mk_app(zfp, zpol);
                let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
                let r = tp.ref_thm_concl(m.pk_case_psu, s);
                let rt = tp.inst_type(r, vec![(0, b)]);
                tp.inst_term(
                    rt,
                    vec![(0, pol_ty, np_tm), (1, f_wu_ty, f_wu), (2, f_psu_ty, f_psu)],
                )
            };
            let bt = tp.beta(f_psu, np_tm);
            let e_wb = worker.prove_proj(tp, m, C_WORKER_BEHAVIOR_ID, 3);
            let e_sb = dep.prove_proj(tp, m, C_DEP_SPEC_BEHAVIOR_ID, 1);
            let p1_a = tp.app2_eq(eq_n_c, e_wb, e_sb);
            let p1_b = prove_nat_eq_bool(tp, &m.na, worker.behavior_id, dep.spec_behavior_id);
            let p1_eq = tp.trans(p1_a, p1_b);
            let p1_v = worker.behavior_id == dep.spec_behavior_id;
            let (p2_v, p2_eq) = prove_conc_policy_wf_bool(tp, m, new_policy);
            let pa = tp.app2_eq(and_c, p1_eq, p2_eq);
            let pb = prove_bool_and(tp, &m.na, p1_v, p2_v);
            (p1_v && p2_v, tp.trans_chain(&[u, e_pk, pk_red, bt, pa, pb]))
        }
    }
}

fn prove_conc_apply_patch_state(
    tp: &mut TheoryProof<'_>,
    m: &GodelSwitchModelHashes,
    worker: &ConcWorker,
    pol: &ConcPolicy,
    cursor: u128,
    patch: &ConcPatch,
) -> (ConcWorker, ConcPolicy, u128, Step) {
    let w_ty = ty_worker(tp.arena_mut());
    let pol_ty = ty_search_policy(tp.arena_mut());
    let n = ty_nat(tp.arena_mut());
    let pat_ty = ty_patch(tp.arena_mut());
    let op_pol = ty_option(tp.arena_mut(), pol_ty);
    let st_ty = ty_rollout_state(tp.arena_mut());
    let w_tm = tp.arena_mut().mk_const0(worker.const_id);
    let pol_tm = tp.arena_mut().mk_const0(pol.const_id);
    let cur_tm = mk_nat_numeral(tp.arena_mut(), cursor);
    let p_tm = tp.arena_mut().mk_const0(patch.const_id);
    let nz = mk_nat_zero(tp.arena_mut());

    let f_wu = {
        let vnw = tp.arena_mut().mk_fvar(4, w_ty);
        let vnp = tp.arena_mut().mk_fvar(6, op_pol);
        let br_none = mk_tuple(tp.arena_mut(), &[w_ty, pol_ty, n], &[vnw, pol_tm, cur_tm]);
        let zpol = tp.arena_mut().mk_fvar(7, pol_ty);
        let br_some_b = mk_tuple(tp.arena_mut(), &[w_ty, pol_ty, n], &[vnw, zpol, nz]);
        let br_some = mk_lam(tp.arena_mut(), 7, pol_ty, br_some_b);
        let wu_body = mk_opt_case(tp.arena_mut(), pol_ty, st_ty, vnp, br_none, br_some);
        mk_lam_many(tp.arena_mut(), &[(4, w_ty), (5, n), (6, op_pol)], wu_body)
    };
    let f_psu = {
        let vnp2 = tp.arena_mut().mk_fvar(8, pol_ty);
        let body = mk_tuple(tp.arena_mut(), &[w_ty, pol_ty, n], &[w_tm, vnp2, nz]);
        mk_lam(tp.arena_mut(), 8, pol_ty, body)
    };
    let u = {
        let zw = tp.arena_mut().mk_fvar(0, w_ty);
        let zpol0 = tp.arena_mut().mk_fvar(1, pol_ty);
        let zcur = tp.arena_mut().mk_fvar(2, n);
        let zp = tp.arena_mut().mk_fvar(3, pat_ty);
        let pk = mk_c0(tp.arena_mut(), C_PATCH_KIND, &[zp]);
        let vnw = tp.arena_mut().mk_fvar(4, w_ty);
        let vnp = tp.arena_mut().mk_fvar(6, op_pol);
        let br_none = mk_tuple(tp.arena_mut(), &[w_ty, pol_ty, n], &[vnw, zpol0, zcur]);
        let zpol = tp.arena_mut().mk_fvar(7, pol_ty);
        let br_some_b = mk_tuple(tp.arena_mut(), &[w_ty, pol_ty, n], &[vnw, zpol, nz]);
        let br_some = mk_lam(tp.arena_mut(), 7, pol_ty, br_some_b);
        let wu_body = mk_opt_case(tp.arena_mut(), pol_ty, st_ty, vnp, br_none, br_some);
        let fw = mk_lam_many(tp.arena_mut(), &[(4, w_ty), (5, n), (6, op_pol)], wu_body);
        let vnp2 = tp.arena_mut().mk_fvar(8, pol_ty);
        let pb = mk_tuple(tp.arena_mut(), &[w_ty, pol_ty, n], &[zw, vnp2, nz]);
        let fp = mk_lam(tp.arena_mut(), 8, pol_ty, pb);
        let rhs = mk_pk_case(tp.arena_mut(), st_ty, pk, fw, fp);
        let lhs = mk_c0(tp.arena_mut(), C_APPLY_PATCH_STATE, &[zw, zpol0, zcur, zp]);
        let s = tp.arena_mut().mk_eq_typed(st_ty, lhs, rhs);
        let r = tp.ref_thm_concl(m.apply_patch_state_unfold, s);
        tp.inst_term(
            r,
            vec![(0, w_ty, w_tm), (1, pol_ty, pol_tm), (2, n, cur_tm), (3, pat_ty, p_tm)],
        )
    };
    let pk_proj = patch.prove_proj(tp, m, C_PATCH_KIND, 1);
    let pkc_c = tp.arena_mut().mk_const(C_PK_CASE, vec![st_ty]);
    let r_fw = tp.refl(f_wu);
    let r_fp = tp.refl(f_psu);
    let e_pk = tp.app_many_eq(pkc_c, &[pk_proj, r_fw, r_fp]);
    let f_wu_ty = ty_fun_many(tp.arena_mut(), &[w_ty, n, op_pol], st_ty);
    let f_psu_ty = tp.arena_mut().ty_fun(pol_ty, st_ty);

    match &patch.kind {
        ConcPatchKind::WorkerUpgrade {
            new_worker,
            migration_id,
            next_policy,
        } => {
            let nw_tm = tp.arena_mut().mk_const0(new_worker.const_id);
            let mig_tm = mk_nat_numeral(tp.arena_mut(), *migration_id);
            let np_tm = match next_policy {
                None => mk_none(tp.arena_mut(), pol_ty),
                Some(p) => {
                    let ptm = tp.arena_mut().mk_const0(p.const_id);
                    mk_some(tp.arena_mut(), pol_ty, ptm)
                }
            };
            let pk_red = {
                let tv0 = tp.arena_mut().ty_var(0);
                let zfw_ty = ty_fun_many(tp.arena_mut(), &[w_ty, n, op_pol], tv0);
                let zfp_ty = tp.arena_mut().ty_fun(pol_ty, tv0);
                let zw = tp.arena_mut().mk_fvar(0, w_ty);
                let zm = tp.arena_mut().mk_fvar(1, n);
                let znp = tp.arena_mut().mk_fvar(2, op_pol);
                let zfw = tp.arena_mut().mk_fvar(3, zfw_ty);
                let zfp = tp.arena_mut().mk_fvar(4, zfp_ty);
                let zwu = mk_c0(tp.arena_mut(), C_PK_WORKER_UPGRADE, &[zw, zm, znp]);
                let lhs = mk_pk_case(tp.arena_mut(), tv0, zwu, zfw, zfp);
                let rhs = mk_app3(tp.arena_mut(), zfw, zw, zm, znp);
                let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
                let r = tp.ref_thm_concl(m.pk_case_wu, s);
                let rt = tp.inst_type(r, vec![(0, st_ty)]);
                tp.inst_term(
                    rt,
                    vec![
                        (0, w_ty, nw_tm),
                        (1, n, mig_tm),
                        (2, op_pol, np_tm),
                        (3, f_wu_ty, f_wu),
                        (4, f_psu_ty, f_psu),
                    ],
                )
            };
            let bt = tp.beta_n(f_wu, &[nw_tm, mig_tm, np_tm]);
            let br_none = mk_tuple(tp.arena_mut(), &[w_ty, pol_ty, n], &[nw_tm, pol_tm, cur_tm]);
            let br_some = {
                let zpol = tp.arena_mut().mk_fvar(7, pol_ty);
                let b = mk_tuple(tp.arena_mut(), &[w_ty, pol_ty, n], &[nw_tm, zpol, nz]);
                mk_lam(tp.arena_mut(), 7, pol_ty, b)
            };
            let ps_ty = tp.arena_mut().ty_fun(pol_ty, st_ty);
            match next_policy {
                None => {
                    let ocn = {
                        let tv0 = tp.arena_mut().ty_var(0);
                        let tv1 = tp.arena_mut().ty_var(1);
                        let f01 = tp.arena_mut().ty_fun(tv0, tv1);
                        let zn = tp.arena_mut().mk_fvar(0, tv1);
                        let zs = tp.arena_mut().mk_fvar(1, f01);
                        let nn0 = mk_none(tp.arena_mut(), tv0);
                        let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, nn0, zn, zs);
                        let s = tp.arena_mut().mk_eq_typed(tv1, lhs, zn);
                        let r = tp.ref_thm_concl(m.na.opt_case_none, s);
                        let rt = tp.inst_type(r, vec![(0, pol_ty), (1, st_ty)]);
                        tp.inst_term(rt, vec![(0, st_ty, br_none), (1, ps_ty, br_some)])
                    };
                    (
                        new_worker.clone(),
                        pol.clone(),
                        cursor,
                        tp.trans_chain(&[u, e_pk, pk_red, bt, ocn]),
                    )
                }
                Some(np) => {
                    let np_c = tp.arena_mut().mk_const0(np.const_id);
                    let ocs = {
                        let tv0 = tp.arena_mut().ty_var(0);
                        let tv1 = tp.arena_mut().ty_var(1);
                        let f01 = tp.arena_mut().ty_fun(tv0, tv1);
                        let zx = tp.arena_mut().mk_fvar(0, tv0);
                        let zn = tp.arena_mut().mk_fvar(1, tv1);
                        let zs = tp.arena_mut().mk_fvar(2, f01);
                        let sx = mk_some(tp.arena_mut(), tv0, zx);
                        let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, sx, zn, zs);
                        let rhs = tp.arena_mut().mk_app(zs, zx);
                        let s = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
                        let r = tp.ref_thm_concl(m.na.opt_case_some, s);
                        let rt = tp.inst_type(r, vec![(0, pol_ty), (1, st_ty)]);
                        tp.inst_term(
                            rt,
                            vec![(0, pol_ty, np_c), (1, st_ty, br_none), (2, ps_ty, br_some)],
                        )
                    };
                    let bs = tp.beta(br_some, np_c);
                    (
                        new_worker.clone(),
                        np.clone(),
                        0,
                        tp.trans_chain(&[u, e_pk, pk_red, bt, ocs, bs]),
                    )
                }
            }
        }
        ConcPatchKind::PolicySelfUpgrade { new_policy } => {
            let np_tm = tp.arena_mut().mk_const0(new_policy.const_id);
            let pk_red = {
                let tv0 = tp.arena_mut().ty_var(0);
                let zfw_ty = ty_fun_many(tp.arena_mut(), &[w_ty, n, op_pol], tv0);
                let zfp_ty = tp.arena_mut().ty_fun(pol_ty, tv0);
                let zpol = tp.arena_mut().mk_fvar(0, pol_ty);
                let zfw = tp.arena_mut().mk_fvar(1, zfw_ty);
                let zfp = tp.arena_mut().mk_fvar(2, zfp_ty);
                let zpsu = mk_c0(tp.arena_mut(), C_PK_POLICY_SELF_UPGRADE, &[zpol]);
                let lhs = mk_pk_case(tp.arena_mut(), tv0, zpsu, zfw, zfp);
                let rhs = tp.arena_mut().mk_app(zfp, zpol);
                let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
                let r = tp.ref_thm_concl(m.pk_case_psu, s);
                let rt = tp.inst_type(r, vec![(0, st_ty)]);
                tp.inst_term(
                    rt,
                    vec![(0, pol_ty, np_tm), (1, f_wu_ty, f_wu), (2, f_psu_ty, f_psu)],
                )
            };
            let bt = tp.beta(f_psu, np_tm);
            (
                worker.clone(),
                new_policy.clone(),
                0,
                tp.trans_chain(&[u, e_pk, pk_red, bt]),
            )
        }
    }
}

/// Proof-producing exact evaluator for `EVAL_ROLLOUT dep worker pol cursor fuel = num(val)`.
fn prove_conc_eval_rollout(
    tp: &mut TheoryProof<'_>,
    ct: &GodelSwitchCoreTheorems,
    dep: &ConcDeployment,
    worker: &ConcWorker,
    pol: &ConcPolicy,
    cursor: u128,
    fuel: u128,
) -> (u128, Step) {
    let m = &ct.model;
    let na = &m.na;
    let l = &na.nl.logic;
    let dep_ty = ty_deployment(tp.arena_mut());
    let w_ty = ty_worker(tp.arena_mut());
    let pol_ty = ty_search_policy(tp.arena_mut());
    let pat_ty = ty_patch(tp.arena_mut());
    let n = ty_nat(tp.arena_mut());
    let pol_n = ty_pair(tp.arena_mut(), pol_ty, n);
    let d_tm = tp.arena_mut().mk_const0(dep.const_id);
    let w_tm = tp.arena_mut().mk_const0(worker.const_id);
    let pol_tm = tp.arena_mut().mk_const0(pol.const_id);
    let cur_tm = mk_nat_numeral(tp.arena_mut(), cursor);
    let fuel_tm = mk_nat_numeral(tp.arena_mut(), fuel);

    // Unfold EVAL_ROLLOUT via eval_rollout_unfold
    let er_u = {
        let zd = tp.arena_mut().mk_fvar(0, dep_ty);
        let zw = tp.arena_mut().mk_fvar(1, w_ty);
        let zpol = tp.arena_mut().mk_fvar(2, pol_ty);
        let zcur = tp.arena_mut().mk_fvar(3, n);
        let zfuel = tp.arena_mut().mk_fvar(4, n);
        let er_d = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd]);
        let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, zw, zpol, zcur, zfuel]);
        let rhs = mk_eval_rollout_step_body(tp.arena_mut(), zd, er_d, zw, zpol, zcur, zfuel);
        let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
        let r = tp.ref_thm_concl(ct.eval_rollout_unfold, s);
        tp.inst_term(
            r,
            vec![
                (0, dep_ty, d_tm),
                (1, w_ty, w_tm),
                (2, pol_ty, pol_tm),
                (3, n, cur_tm),
                (4, n, fuel_tm),
            ],
        )
    };
    let (_, _, outer_cond_tm) = tp.arena().dest_eq(er_u.concl).unwrap();
    // Extract (cond, t_br, e_br) from `COND c t e`
    let dest_cond = |a: &HolArena, tm: TermId| -> (TermId, TermId, TermId) {
        let (f1, e) = dest_app(a, tm).unwrap();
        let (f2, t) = dest_app(a, f1).unwrap();
        let (_, c) = dest_app(a, f2).unwrap();
        (c, t, e)
    };
    let dest_opt_case = |a: &HolArena, tm: TermId| -> (TermId, TermId, TermId) {
        let (f1, s_fn) = dest_app(a, tm).unwrap();
        let (f2, n_br) = dest_app(a, f1).unwrap();
        let (_, opt) = dest_app(a, f2).unwrap();
        (opt, n_br, s_fn)
    };

    let cond_c = tp.arena_mut().mk_const(C_COND, vec![n]);
    let (_, match_ord_tm, frz_tm) = dest_cond(tp.arena(), outer_cond_tm);

    // 1. Check `cursor < pol.searchBudgetCap`
    let e_cap = pol.prove_proj(tp, m, C_POLICY_SEARCH_BUDGET_CAP, 4);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let r_cur = tp.refl(cur_tm);
    let clt1 = tp.app2_eq(lt_c, r_cur, e_cap);
    let clt2 = prove_nat_lt_eq(tp, na, cursor, pol.search_budget_cap);
    let clt_eq = tp.trans(clt1, clt2);
    let r_mo = tp.refl(match_ord_tm);
    let r_frz = tp.refl(frz_tm);
    let step1 = tp.app_many_eq(cond_c, &[clt_eq, r_mo, r_frz]);
    if cursor >= pol.search_budget_cap {
        let cf = tp.cond_false_step(l, n, match_ord_tm, frz_tm);
        let (val, fj) = prove_conc_frozen_jobs(tp, m, dep, worker, fuel);
        return (val, tp.trans_chain(&[er_u, step1, cf, fj]));
    }
    let ct1 = tp.cond_true_step(l, n, match_ord_tm, frz_tm);
    let prefix1 = tp.trans_chain(&[er_u, step1, ct1]);

    // 2. Evaluate `pol.order[cursor]?`
    let (_, _, lam_cand) = dest_opt_case(tp.arena(), match_ord_tm);
    let e_ord = pol.prove_proj(tp, m, C_POLICY_ORDER, 1);
    let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![n]);
    let n1 = tp.app2_eq(nth_c, e_ord, r_cur);
    let ord_tms: Vec<TermId> = pol.order.iter().map(|&v| mk_nat_numeral(tp.arena_mut(), v)).collect();
    let n2 = prove_list_nth(tp, na, n, &ord_tms, cursor);
    let nth_eq = tp.trans(n1, n2);
    let oc_n_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![n, n]);
    let r_lc = tp.refl(lam_cand);
    let step2 = tp.app_many_eq(oc_n_c, &[nth_eq, r_frz, r_lc]);
    let nn_ty = tp.arena_mut().ty_fun(n, n);
    if (cursor as usize) >= pol.order.len() {
        let ocn = {
            let tv0 = tp.arena_mut().ty_var(0);
            let tv1 = tp.arena_mut().ty_var(1);
            let f01 = tp.arena_mut().ty_fun(tv0, tv1);
            let zn = tp.arena_mut().mk_fvar(0, tv1);
            let zs = tp.arena_mut().mk_fvar(1, f01);
            let nn0 = mk_none(tp.arena_mut(), tv0);
            let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, nn0, zn, zs);
            let s = tp.arena_mut().mk_eq_typed(tv1, lhs, zn);
            let r = tp.ref_thm_concl(na.opt_case_none, s);
            let rt = tp.inst_type(r, vec![(0, n), (1, n)]);
            tp.inst_term(rt, vec![(0, n, frz_tm), (1, nn_ty, lam_cand)])
        };
        let (val, fj) = prove_conc_frozen_jobs(tp, m, dep, worker, fuel);
        return (val, tp.trans_chain(&[prefix1, step2, ocn, fj]));
    }
    let cand_id = pol.order[cursor as usize];
    let cand_tm = mk_nat_numeral(tp.arena_mut(), cand_id);
    let ocs = {
        let tv0 = tp.arena_mut().ty_var(0);
        let tv1 = tp.arena_mut().ty_var(1);
        let f01 = tp.arena_mut().ty_fun(tv0, tv1);
        let zx = tp.arena_mut().mk_fvar(0, tv0);
        let zn = tp.arena_mut().mk_fvar(1, tv1);
        let zs = tp.arena_mut().mk_fvar(2, f01);
        let sx = mk_some(tp.arena_mut(), tv0, zx);
        let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, sx, zn, zs);
        let rhs = tp.arena_mut().mk_app(zs, zx);
        let s = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
        let r = tp.ref_thm_concl(na.opt_case_some, s);
        let rt = tp.inst_type(r, vec![(0, n), (1, n)]);
        tp.inst_term(rt, vec![(0, n, cand_tm), (1, n, frz_tm), (2, nn_ty, lam_cand)])
    };
    let b_cand = tp.beta(lam_cand, cand_tm);
    let prefix2 = tp.trans_chain(&[prefix1, step2, ocs, b_cand]);
    let (_, _, after_probe_tm) = tp.arena().dest_eq(prefix2.concl).unwrap();
    let (_, match_cat_tm, _) = dest_cond(tp.arena(), after_probe_tm);

    // 3. Check `probeCost <= fuel`
    let one = mk_nat_numeral(tp.arena_mut(), 1);
    let e_sc = pol.prove_proj(tp, m, C_POLICY_STEP_COST, 3);
    let max_c = tp.arena_mut().mk_const0(C_NAT_MAX);
    let r1 = tp.refl(one);
    let pc1 = tp.app2_eq(max_c, r1, e_sc);
    let pc2 = prove_nat_max(tp, na, 1, pol.step_cost);
    let probe_eq = tp.trans(pc1, pc2);
    let probe_v = 1u128.max(pol.step_cost);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let r_fuel = tp.refl(fuel_tm);
    let ple1 = tp.app2_eq(le_c, probe_eq, r_fuel);
    let ple2 = prove_nat_le_eq(tp, na, probe_v, fuel);
    let ple_eq = tp.trans(ple1, ple2);
    let r_mc = tp.refl(match_cat_tm);
    let step3 = tp.app_many_eq(cond_c, &[ple_eq, r_mc, r_frz]);
    if probe_v > fuel {
        let cf = tp.cond_false_step(l, n, match_cat_tm, frz_tm);
        let (val, fj) = prove_conc_frozen_jobs(tp, m, dep, worker, fuel);
        return (val, tp.trans_chain(&[prefix2, step3, cf, fj]));
    }
    let ct3 = tp.cond_true_step(l, n, match_cat_tm, frz_tm);
    let prefix3 = tp.trans_chain(&[prefix2, step3, ct3]);

    // 4. Evaluate `D.catalog candId`
    let (_, rec_none_tm, lam_q) = dest_opt_case(tp.arena(), match_cat_tm);
    let (cat_opt, cat_eq) = dep.prove_catalog(tp, m, cand_id);
    let oc_pat_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![pat_ty, n]);
    let r_rn = tp.refl(rec_none_tm);
    let r_lq = tp.refl(lam_q);
    let step4 = tp.app_many_eq(oc_pat_c, &[cat_eq, r_rn, r_lq]);

    // Compute `rem1 = fuel - probeCost` and `next_cur = cursor + 1`
    let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
    let rem1_a = tp.app2_eq(sub_c, r_fuel, probe_eq);
    let rem1_b = prove_nat_sub(tp, na, fuel, probe_v);
    let rem1_eq = tp.trans(rem1_a, rem1_b);
    let rem1_v = fuel - probe_v;
    let ncur_eq = prove_nat_add(tp, na, cursor, 1);
    let ncur_v = cursor + 1;

    let pn_ty = tp.arena_mut().ty_fun(pat_ty, n);
    let q = match cat_opt {
        None => {
            let ocn = {
                let tv0 = tp.arena_mut().ty_var(0);
                let tv1 = tp.arena_mut().ty_var(1);
                let f01 = tp.arena_mut().ty_fun(tv0, tv1);
                let zn = tp.arena_mut().mk_fvar(0, tv1);
                let zs = tp.arena_mut().mk_fvar(1, f01);
                let nn0 = mk_none(tp.arena_mut(), tv0);
                let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, nn0, zn, zs);
                let s = tp.arena_mut().mk_eq_typed(tv1, lhs, zn);
                let r = tp.ref_thm_concl(na.opt_case_none, s);
                let rt = tp.inst_type(r, vec![(0, pat_ty), (1, n)]);
                tp.inst_term(rt, vec![(0, n, rec_none_tm), (1, pn_ty, lam_q)])
            };
            let er_c = tp.arena_mut().mk_const0(C_EVAL_ROLLOUT);
            let rd = tp.refl(d_tm);
            let rw = tp.refl(w_tm);
            let rpol = tp.refl(pol_tm);
            let sub_args = tp.app_many_eq(er_c, &[rd, rw, rpol, ncur_eq, rem1_eq]);
            let (val, rec_th) = prove_conc_eval_rollout(tp, ct, dep, worker, pol, ncur_v, rem1_v);
            return (val, tp.trans_chain(&[prefix3, step4, ocn, sub_args, rec_th]));
        }
        Some(q) => q,
    };

    let q_tm = tp.arena_mut().mk_const0(q.const_id);
    let ocs_q = {
        let tv0 = tp.arena_mut().ty_var(0);
        let tv1 = tp.arena_mut().ty_var(1);
        let f01 = tp.arena_mut().ty_fun(tv0, tv1);
        let zx = tp.arena_mut().mk_fvar(0, tv0);
        let zn = tp.arena_mut().mk_fvar(1, tv1);
        let zs = tp.arena_mut().mk_fvar(2, f01);
        let sx = mk_some(tp.arena_mut(), tv0, zx);
        let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, sx, zn, zs);
        let rhs = tp.arena_mut().mk_app(zs, zx);
        let s = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
        let r = tp.ref_thm_concl(na.opt_case_some, s);
        let rt = tp.inst_type(r, vec![(0, pat_ty), (1, n)]);
        tp.inst_term(rt, vec![(0, pat_ty, q_tm), (1, n, rec_none_tm), (2, pn_ty, lam_q)])
    };
    let b_q = tp.beta(lam_q, q_tm);
    let prefix4 = tp.trans_chain(&[prefix3, step4, ocs_q, b_q]);
    let (_, _, after_chk_tm) = tp.arena().dest_eq(prefix4.concl).unwrap();
    let (_, after_safe_tm, frz_rem1_tm) = dest_cond(tp.arena(), after_chk_tm);

    // 5. Check `chkCost <= rem1`
    let chk_eq = dep.prove_eff_check_cost(tp, m);
    let chk_v = dep.eff_check_cost();
    let cle1 = tp.app2_eq(le_c, chk_eq, rem1_eq);
    let cle2 = prove_nat_le_eq(tp, na, chk_v, rem1_v);
    let cle_eq = tp.trans(cle1, cle2);
    let r_as = tp.refl(after_safe_tm);
    let r_frem1 = tp.refl(frz_rem1_tm);
    let step5 = tp.app_many_eq(cond_c, &[cle_eq, r_as, r_frem1]);
    if chk_v > rem1_v {
        let cf = tp.cond_false_step(l, n, after_safe_tm, frz_rem1_tm);
        let fj_c = tp.arena_mut().mk_const0(C_FROZEN_JOBS);
        let rd = tp.refl(d_tm);
        let rw = tp.refl(w_tm);
        let fj_sub = tp.app_many_eq(fj_c, &[rd, rw, rem1_eq]);
        let (val, fj) = prove_conc_frozen_jobs(tp, m, dep, worker, rem1_v);
        return (val, tp.trans_chain(&[prefix4, step5, cf, fj_sub, fj]));
    }
    let ct5 = tp.cond_true_step(l, n, after_safe_tm, frz_rem1_tm);
    let prefix5 = tp.trans_chain(&[prefix4, step5, ct5]);

    // 6. Compute `rem2 = rem1 - chkCost` and `contVal`
    let rem2_a = tp.app2_eq(sub_c, rem1_eq, chk_eq);
    let rem2_b = prove_nat_sub(tp, na, rem1_v, chk_v);
    let rem2_eq = tp.trans(rem2_a, rem2_b);
    let rem2_v = rem1_v - chk_v;

    let er_c = tp.arena_mut().mk_const0(C_EVAL_ROLLOUT);
    let rd = tp.refl(d_tm);
    let rw = tp.refl(w_tm);
    let rpol = tp.refl(pol_tm);
    let cont_sub = tp.app_many_eq(er_c, &[rd, rw, rpol, ncur_eq, rem2_eq]);
    let (cont_v, cont_rec) = prove_conc_eval_rollout(tp, ct, dep, worker, pol, ncur_v, rem2_v);
    let cont_eq = tp.trans(cont_sub, cont_rec);

    // 7. Check `safePatchBool D w q && (appCost <= rem2)`
    let (_, best_val_tm, cont_val_tm) = dest_cond(tp.arena(), after_safe_tm);
    let (safe_v, safe_eq) = prove_conc_safe_patch_bool(tp, m, dep, worker, &q);
    let app_eq = q.prove_apply_cost(tp, m);
    let app_v = q.apply_cost();
    let ale1 = tp.app2_eq(le_c, app_eq, rem2_eq);
    let ale2 = prove_nat_le_eq(tp, na, app_v, rem2_v);
    let ale_eq = tp.trans(ale1, ale2);
    let ale_v = app_v <= rem2_v;
    let and_c = tp.arena_mut().mk_const0(C_AND);
    let can1 = tp.app2_eq(and_c, safe_eq, ale_eq);
    let can2 = prove_bool_and(tp, na, safe_v, ale_v);
    let can_eq = tp.trans(can1, can2);
    let r_bv = tp.refl(best_val_tm);
    let r_cv = tp.refl(cont_val_tm);
    let step7 = tp.app_many_eq(cond_c, &[can_eq, r_bv, r_cv]);
    if !(safe_v && ale_v) {
        let cf = tp.cond_false_step(l, n, best_val_tm, cont_val_tm);
        return (cont_v, tp.trans_chain(&[prefix5, step7, cf, cont_eq]));
    }
    let ct7 = tp.cond_true_step(l, n, best_val_tm, cont_val_tm);
    let prefix7 = tp.trans_chain(&[prefix5, step7, ct7]);

    // 8. Compute `st = applyPatchState w pol (cursor+1) q`, `rem3 = rem2 - appCost`, and `instVal`
    let aps_c = tp.arena_mut().mk_const0(C_APPLY_PATCH_STATE);
    let rq = tp.refl(q_tm);
    let aps_sub = tp.app_many_eq(aps_c, &[rw, rpol, ncur_eq, rq]);
    let (nw, npol, ncur2, aps_red) = prove_conc_apply_patch_state(tp, m, worker, pol, ncur_v, &q);
    let st_eq = tp.trans(aps_sub, aps_red);
    let nw_tm = tp.arena_mut().mk_const0(nw.const_id);
    let npol_tm = tp.arena_mut().mk_const0(npol.const_id);
    let ncur2_tm = mk_nat_numeral(tp.arena_mut(), ncur2);
    let pn_pair = mk_pair(tp.arena_mut(), pol_ty, n, npol_tm, ncur2_tm);

    let fst_w_c = tp.arena_mut().mk_const(C_FST, vec![w_ty, pol_n]);
    let snd_w_c = tp.arena_mut().mk_const(C_SND, vec![w_ty, pol_n]);
    let sw1 = tp.app_eq(fst_w_c, st_eq);
    let sw2 = tp.fst_pair_step(l, w_ty, pol_n, nw_tm, pn_pair);
    let st_w_eq = tp.trans(sw1, sw2);

    let spn1 = tp.app_eq(snd_w_c, st_eq);
    let spn2 = tp.snd_pair_step(l, w_ty, pol_n, nw_tm, pn_pair);
    let st_pn_eq = tp.trans(spn1, spn2);

    let fst_p_c = tp.arena_mut().mk_const(C_FST, vec![pol_ty, n]);
    let snd_p_c = tp.arena_mut().mk_const(C_SND, vec![pol_ty, n]);
    let sp1 = tp.app_eq(fst_p_c, st_pn_eq);
    let sp2 = tp.fst_pair_step(l, pol_ty, n, npol_tm, ncur2_tm);
    let st_pol_eq = tp.trans(sp1, sp2);

    let sc1 = tp.app_eq(snd_p_c, st_pn_eq);
    let sc2 = tp.snd_pair_step(l, pol_ty, n, npol_tm, ncur2_tm);
    let st_cur_eq = tp.trans(sc1, sc2);

    let rem3_a = tp.app2_eq(sub_c, rem2_eq, app_eq);
    let rem3_b = prove_nat_sub(tp, na, rem2_v, app_v);
    let rem3_eq = tp.trans(rem3_a, rem3_b);
    let rem3_v = rem2_v - app_v;

    let inst_sub = tp.app_many_eq(er_c, &[rd, st_w_eq, st_pol_eq, st_cur_eq, rem3_eq]);
    let (inst_v, inst_rec) = prove_conc_eval_rollout(tp, ct, dep, &nw, &npol, ncur2, rem3_v);
    let inst_eq = tp.trans(inst_sub, inst_rec);

    // 9. Compare `contVal < instVal`
    let (_, inst_val_tm, _) = dest_cond(tp.arena(), best_val_tm);
    let gt1 = tp.app2_eq(lt_c, cont_eq, inst_eq);
    let gt2 = prove_nat_lt_eq(tp, na, cont_v, inst_v);
    let gt_eq = tp.trans(gt1, gt2);
    let r_iv = tp.refl(inst_val_tm);
    let step9 = tp.app_many_eq(cond_c, &[gt_eq, r_iv, r_cv]);
    if inst_v > cont_v {
        let ct9 = tp.cond_true_step(l, n, inst_val_tm, cont_val_tm);
        (inst_v, tp.trans_chain(&[prefix7, step9, ct9, inst_eq]))
    } else {
        let cf9 = tp.cond_false_step(l, n, inst_val_tm, cont_val_tm);
        (cont_v, tp.trans_chain(&[prefix7, step9, cf9, cont_eq]))
    }
}

/// Proof-producing exact evaluator for `ROLLOUT_VALUE dep snap_tm arm = num(val)` given
/// snapshot field projection equations `(aw_eq, ap_eq, cur_eq, rf_eq)`.
#[allow(clippy::too_many_arguments)]
fn prove_conc_rollout_value(
    tp: &mut TheoryProof<'_>,
    ct: &GodelSwitchCoreTheorems,
    dep: &ConcDeployment,
    snap_tm: TermId,
    worker: &ConcWorker,
    pol: &ConcPolicy,
    cursor: u128,
    remaining_fuel: u128,
    aw_eq: Step,
    ap_eq: Step,
    cur_eq: Step,
    rf_eq: Step,
    install_patch: Option<&ConcPatch>,
) -> (u128, Step) {
    let m = &ct.model;
    let na = &m.na;
    let l = &na.nl.logic;
    let dep_ty = ty_deployment(tp.arena_mut());
    let snap_ty = ty_snapshot(tp.arena_mut());
    let arm_ty = ty_switch_arm(tp.arena_mut());
    let pat_ty = ty_patch(tp.arena_mut());
    let w_ty = ty_worker(tp.arena_mut());
    let pol_ty = ty_search_policy(tp.arena_mut());
    let n = ty_nat(tp.arena_mut());
    let pol_n = ty_pair(tp.arena_mut(), pol_ty, n);
    let d_tm = tp.arena_mut().mk_const0(dep.const_id);
    let nz = mk_nat_zero(tp.arena_mut());

    let arm_tm = match install_patch {
        None => tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT),
        Some(p) => {
            let p_tm = tp.arena_mut().mk_const0(p.const_id);
            mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[p_tm])
        }
    };

    // Unfold ROLLOUT_VALUE
    let rv_u = {
        let zd = tp.arena_mut().mk_fvar(0, dep_ty);
        let zs = tp.arena_mut().mk_fvar(1, snap_ty);
        let za = tp.arena_mut().mk_fvar(2, arm_ty);
        let chk = mk_c0(tp.arena_mut(), C_EFF_SWITCH_CHECK_COST, &[zd]);
        let rf = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[zs]);
        let chk_le = mk_nat_le(tp.arena_mut(), chk, rf);
        let after_chk = mk_nat_sub(tp.arena_mut(), rf, chk);
        let aw = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_WORKER, &[zs]);
        let ap = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_POLICY, &[zs]);
        let sc = mk_c0(tp.arena_mut(), C_SNAP_SEARCH_CURSOR, &[zs]);
        let cont_br = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, aw, ap, sc, after_chk]);
        let vp = tp.arena_mut().mk_fvar(3, pat_ty);
        let app_cost = mk_c0(tp.arena_mut(), C_PATCH_APPLY_COST, &[vp]);
        let app_le = mk_nat_le(tp.arena_mut(), app_cost, after_chk);
        let st = mk_c0(tp.arena_mut(), C_APPLY_PATCH_STATE, &[aw, ap, sc, vp]);
        let st_w = mk_fst(tp.arena_mut(), w_ty, pol_n, st);
        let st_pn = mk_snd(tp.arena_mut(), w_ty, pol_n, st);
        let st_pol = mk_fst(tp.arena_mut(), pol_ty, n, st_pn);
        let st_cur = mk_snd(tp.arena_mut(), pol_ty, n, st_pn);
        let rem = mk_nat_sub(tp.arena_mut(), after_chk, app_cost);
        let ev_inst = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, st_w, st_pol, st_cur, rem]);
        let inst_body = mk_c_cond(tp.arena_mut(), n, app_le, ev_inst, nz);
        let f_inst = mk_lam(tp.arena_mut(), 3, pat_ty, inst_body);
        let arm_val = mk_arm_case(tp.arena_mut(), n, za, f_inst, cont_br);
        let rhs = mk_c_cond(tp.arena_mut(), n, chk_le, arm_val, nz);
        let lhs = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, za]);
        let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
        let r = tp.ref_thm_concl(m.rollout_value_unfold, s);
        tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, snap_tm), (2, arm_ty, arm_tm)])
    };
    let (_, _, outer_cond) = tp.arena().dest_eq(rv_u.concl).unwrap();
    let (f1, _) = dest_app(tp.arena(), outer_cond).unwrap();
    let (_, arm_val_tm) = dest_app(tp.arena(), f1).unwrap();
    let (f2, cont_br_tm) = dest_app(tp.arena(), arm_val_tm).unwrap();
    let (_, f_inst_tm) = dest_app(tp.arena(), f2).unwrap();

    let chk_eq = dep.prove_eff_check_cost(tp, m);
    let chk_v = dep.eff_check_cost();
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let cle1 = tp.app2_eq(le_c, chk_eq, rf_eq);
    let cle2 = prove_nat_le_eq(tp, na, chk_v, remaining_fuel);
    let cle_eq = tp.trans(cle1, cle2);
    let cond_c = tp.arena_mut().mk_const(C_COND, vec![n]);
    let r_av = tp.refl(arm_val_tm);
    let r_z = tp.refl(nz);
    let step1 = tp.app_many_eq(cond_c, &[cle_eq, r_av, r_z]);
    if chk_v > remaining_fuel {
        let cf = tp.cond_false_step(l, n, arm_val_tm, nz);
        return (0, tp.trans_chain(&[rv_u, step1, cf]));
    }
    let ct1 = tp.cond_true_step(l, n, arm_val_tm, nz);
    let prefix1 = tp.trans_chain(&[rv_u, step1, ct1]);

    let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
    let ac_1 = tp.app2_eq(sub_c, rf_eq, chk_eq);
    let ac_2 = prove_nat_sub(tp, na, remaining_fuel, chk_v);
    let ac_eq = tp.trans(ac_1, ac_2);
    let ac_v = remaining_fuel - chk_v;

    let er_c = tp.arena_mut().mk_const0(C_EVAL_ROLLOUT);
    let rd = tp.refl(d_tm);
    let pn_ty = tp.arena_mut().ty_fun(pat_ty, n);

    match install_patch {
        None => {
            let ac_c = {
                let tv0 = tp.arena_mut().ty_var(0);
                let ft = tp.arena_mut().ty_fun(pat_ty, tv0);
                let zf = tp.arena_mut().mk_fvar(0, ft);
                let zc = tp.arena_mut().mk_fvar(1, tv0);
                let cont = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
                let lhs = mk_arm_case(tp.arena_mut(), tv0, cont, zf, zc);
                let s = tp.arena_mut().mk_eq_typed(tv0, lhs, zc);
                let r = tp.ref_thm_concl(m.arm_case_continue, s);
                let rt = tp.inst_type(r, vec![(0, n)]);
                tp.inst_term(rt, vec![(0, pn_ty, f_inst_tm), (1, n, cont_br_tm)])
            };
            let er_sub = tp.app_many_eq(er_c, &[rd, aw_eq, ap_eq, cur_eq, ac_eq]);
            let (val, rec) = prove_conc_eval_rollout(tp, ct, dep, worker, pol, cursor, ac_v);
            (val, tp.trans_chain(&[prefix1, ac_c, er_sub, rec]))
        }
        Some(p) => {
            let p_tm = tp.arena_mut().mk_const0(p.const_id);
            let ac_i = {
                let tv0 = tp.arena_mut().ty_var(0);
                let ft = tp.arena_mut().ty_fun(pat_ty, tv0);
                let zp = tp.arena_mut().mk_fvar(0, pat_ty);
                let zf = tp.arena_mut().mk_fvar(1, ft);
                let zc = tp.arena_mut().mk_fvar(2, tv0);
                let inst_p = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[zp]);
                let lhs = mk_arm_case(tp.arena_mut(), tv0, inst_p, zf, zc);
                let rhs = tp.arena_mut().mk_app(zf, zp);
                let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
                let r = tp.ref_thm_concl(m.arm_case_install, s);
                let rt = tp.inst_type(r, vec![(0, n)]);
                tp.inst_term(
                    rt,
                    vec![(0, pat_ty, p_tm), (1, pn_ty, f_inst_tm), (2, n, cont_br_tm)],
                )
            };
            let b_i = tp.beta(f_inst_tm, p_tm);
            let prefix2 = tp.trans_chain(&[prefix1, ac_i, b_i]);
            let (_, _, inst_cond) = tp.arena().dest_eq(prefix2.concl).unwrap();
            let (fi1, _) = dest_app(tp.arena(), inst_cond).unwrap();
            let (_, ev_inst_tm) = dest_app(tp.arena(), fi1).unwrap();

            let app_eq = p.prove_apply_cost(tp, m);
            let app_v = p.apply_cost();
            let ale1 = tp.app2_eq(le_c, app_eq, ac_eq);
            let ale2 = prove_nat_le_eq(tp, na, app_v, ac_v);
            let ale_eq = tp.trans(ale1, ale2);
            let r_ei = tp.refl(ev_inst_tm);
            let step2 = tp.app_many_eq(cond_c, &[ale_eq, r_ei, r_z]);
            if app_v > ac_v {
                let cf = tp.cond_false_step(l, n, ev_inst_tm, nz);
                return (0, tp.trans_chain(&[prefix2, step2, cf]));
            }
            let ct2 = tp.cond_true_step(l, n, ev_inst_tm, nz);

            let aps_c = tp.arena_mut().mk_const0(C_APPLY_PATCH_STATE);
            let rp = tp.refl(p_tm);
            let aps_sub = tp.app_many_eq(aps_c, &[aw_eq, ap_eq, cur_eq, rp]);
            let (nw, npol, ncur, aps_red) = prove_conc_apply_patch_state(tp, m, worker, pol, cursor, p);
            let st_eq = tp.trans(aps_sub, aps_red);
            let nw_tm = tp.arena_mut().mk_const0(nw.const_id);
            let npol_tm = tp.arena_mut().mk_const0(npol.const_id);
            let ncur_tm = mk_nat_numeral(tp.arena_mut(), ncur);
            let pn_pair = mk_pair(tp.arena_mut(), pol_ty, n, npol_tm, ncur_tm);

            let fst_w_c = tp.arena_mut().mk_const(C_FST, vec![w_ty, pol_n]);
            let snd_w_c = tp.arena_mut().mk_const(C_SND, vec![w_ty, pol_n]);
            let sw1 = tp.app_eq(fst_w_c, st_eq);
            let sw2 = tp.fst_pair_step(l, w_ty, pol_n, nw_tm, pn_pair);
            let st_w_eq = tp.trans(sw1, sw2);

            let spn1 = tp.app_eq(snd_w_c, st_eq);
            let spn2 = tp.snd_pair_step(l, w_ty, pol_n, nw_tm, pn_pair);
            let st_pn_eq = tp.trans(spn1, spn2);

            let fst_p_c = tp.arena_mut().mk_const(C_FST, vec![pol_ty, n]);
            let snd_p_c = tp.arena_mut().mk_const(C_SND, vec![pol_ty, n]);
            let sp1 = tp.app_eq(fst_p_c, st_pn_eq);
            let sp2 = tp.fst_pair_step(l, pol_ty, n, npol_tm, ncur_tm);
            let st_pol_eq = tp.trans(sp1, sp2);

            let sc1 = tp.app_eq(snd_p_c, st_pn_eq);
            let sc2 = tp.snd_pair_step(l, pol_ty, n, npol_tm, ncur_tm);
            let st_cur_eq = tp.trans(sc1, sc2);

            let rem_1 = tp.app2_eq(sub_c, ac_eq, app_eq);
            let rem_2 = prove_nat_sub(tp, na, ac_v, app_v);
            let rem_eq = tp.trans(rem_1, rem_2);
            let rem_v = ac_v - app_v;

            let er_sub = tp.app_many_eq(er_c, &[rd, st_w_eq, st_pol_eq, st_cur_eq, rem_eq]);
            let (val, rec) = prove_conc_eval_rollout(tp, ct, dep, &nw, &npol, ncur, rem_v);
            (val, tp.trans_chain(&[prefix2, step2, ct2, er_sub, rec]))
        }
    }
}

/// Proves `(a < b) -> (a + c < b + c)`.
fn prove_add_lt_add_r(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    b: TermId,
    c: TermId,
    h_lt: Step,
) -> Step {
    let bt = tp.arena().ty_bool();
    let n = ty_nat(tp.arena_mut());
    let l = &na.nl.logic;
    let ref_lt_u = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId| -> Step {
        let z0 = tp.arena_mut().mk_fvar(0, n);
        let z1 = tp.arena_mut().mk_fvar(1, n);
        let sz0 = mk_nat_suc(tp.arena_mut(), z0);
        let lhs = mk_nat_lt(tp.arena_mut(), z0, z1);
        let rhs = mk_nat_le(tp.arena_mut(), sz0, z1);
        let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_lt_unfold, s);
        tp.inst_term(r, vec![(0, n, x), (1, n, y)])
    };
    let u1 = ref_lt_u(tp, a, b);
    let le_sa_b = tp.eq_mp(u1, h_lt);
    let sa = mk_nat_suc(tp.arena_mut(), a);
    let ala = {
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let v2 = tp.arena_mut().mk_fvar(2, n);
        let a02 = mk_nat_add(tp.arena_mut(), v0, v2);
        let a12 = mk_nat_add(tp.arena_mut(), v1, v2);
        let p1 = mk_nat_le(tp.arena_mut(), v0, v1);
        let p2 = mk_nat_le(tp.arena_mut(), a02, a12);
        let s = mk_c_imp(tp.arena_mut(), p1, p2);
        let r = tp.ref_thm_concl(na.nat_add_le_add_r, s);
        let inst = tp.inst_term(r, vec![(0, n, sa), (1, n, b), (2, n, c)]);
        tp.mp(l, inst, le_sa_b)
    };
    let sl = ref_na_add_sl(tp, na, a, c); // S a + c = S (a + c)
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let bc = mk_nat_add(tp.arena_mut(), b, c);
    let r_bc = tp.refl(bc);
    let le_eq = tp.app2_eq(le_c, sl, r_bc);
    let le_sac = tp.eq_mp(le_eq, ala);
    let ac = mk_nat_add(tp.arena_mut(), a, c);
    let u2 = ref_lt_u(tp, ac, bc);
    tp.eq_mp_rev(u2, le_sac)
}

/// Proves `(k1 * q < k2 * q + c) -> (q < q_thresh)` when `k1 > k2` and `q_thresh * (k1 - k2) >= c`.
#[allow(clippy::too_many_arguments)]
fn prove_linear_mul_bound(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    q_tm: TermId,
    k1: u128,
    k2: u128,
    c: u128,
    q_thresh: u128,
    h_lt: Step,
) -> Step {
    assert!(k1 > k2 && q_thresh * (k1 - k2) >= c);
    let bt = tp.arena().ty_bool();
    let n = ty_nat(tp.arena_mut());
    let l = &na.nl.logic;
    let dk = k1 - k2;
    let slack = q_thresh * dk - c;

    let k1_tm = mk_nat_numeral(tp.arena_mut(), k1);
    let k2_tm = mk_nat_numeral(tp.arena_mut(), k2);
    let dk_tm = mk_nat_numeral(tp.arena_mut(), dk);
    let c_tm = mk_nat_numeral(tp.arena_mut(), c);
    let qt_tm = mk_nat_numeral(tp.arena_mut(), q_thresh);
    let sl_tm = mk_nat_numeral(tp.arena_mut(), slack);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

    // Proof by contradiction: assume `qt <= q`, derive `k2 * q + c <= k1 * q`
    let h_ge = mk_nat_le(tp.arena_mut(), qt_tm, q_tm);
    let a_ge = tp.assume(h_ge);
    let le_u = {
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let vd = tp.arena_mut().mk_fvar(2, n);
        let lhs = mk_nat_le(tp.arena_mut(), v0, v1);
        let a0d = mk_nat_add(tp.arena_mut(), v0, vd);
        let eq = tp.arena_mut().mk_eq_typed(n, a0d, v1);
        let rhs = mk_c_exists(tp.arena_mut(), 2, n, eq);
        let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_le_unfold, s);
        tp.inst_term(r, vec![(0, n, qt_tm), (1, n, q_tm)])
    };
    let ex_d = tp.eq_mp(le_u, a_ge);
    let vd = tp.arena_mut().mk_fvar(90, n);
    let qt_d = mk_nat_add(tp.arena_mut(), qt_tm, vd);
    let h_eqd = tp.arena_mut().mk_eq_typed(n, qt_d, q_tm);
    let a_eqd = tp.assume(h_eqd);

    let mc_r = {
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let lhs = mk_nat_mul(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_mul(tp.arena_mut(), v1, v0);
        let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
        tp.ref_thm_concl(na.nat_mul_comm, s)
    };
    let md_r = {
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let v2 = tp.arena_mut().mk_fvar(2, n);
        let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
        let lhs = mk_nat_mul(tp.arena_mut(), a01, v2);
        let m02 = mk_nat_mul(tp.arena_mut(), v0, v2);
        let m12 = mk_nat_mul(tp.arena_mut(), v1, v2);
        let rhs = mk_nat_add(tp.arena_mut(), m02, m12);
        let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
        tp.ref_thm_concl(na.nat_mul_distrib_l, s)
    };
    // Prove `(k2 * q + c) + (slack + dk * d) = k1 * q`!
    // Step A: `k1 * q = (k2 + dk) * q = k2 * q + dk * q = k2 * q + dk * (qt + d) = k2 * q + (dk * qt + dk * d)`
    let k1_eq_sum = {
        let s = prove_nat_add(tp, na, k2, dk);
        tp.sym(s)
    };
    let rq = tp.refl(q_tm);
    let e1 = tp.app2_eq(mul_c, k1_eq_sum, rq);
    let e2 = tp.inst_term(md_r, vec![(0, n, k2_tm), (1, n, dk_tm), (2, n, q_tm)]);
    // dk * q = dk * (qt + d) = (qt + d) * dk = qt * dk + d * dk = (c + slack) + dk * d
    let s_eqd = tp.sym(a_eqd);
    let r_dk = tp.refl(dk_tm);
    let d1 = tp.app2_eq(mul_c, r_dk, s_eqd);
    let d2 = tp.inst_term(mc_r, vec![(0, n, dk_tm), (1, n, qt_d)]);
    let d3 = tp.inst_term(md_r, vec![(0, n, qt_tm), (1, n, vd), (2, n, dk_tm)]);
    let mul_qt_dk = prove_nat_mul(tp, na, q_thresh, dk);
    let c_sl = prove_nat_add(tp, na, c, slack);
    let s_c_sl = tp.sym(c_sl);
    let qt_dk_eq = tp.trans(mul_qt_dk, s_c_sl);
    let cm_ddk = tp.inst_term(mc_r, vec![(0, n, vd), (1, n, dk_tm)]);
    let d4 = tp.app2_eq(add_c, qt_dk_eq, cm_ddk);
    let dk_d_tm = mk_nat_mul(tp.arena_mut(), dk_tm, vd);
    let d5 = ref_na_add_assoc(tp, na, c_tm, sl_tm, dk_d_tm);
    let dk_q_eq = tp.trans_chain(&[d1, d2, d3, d4, d5]); // dk * q = c + (slack + dk * d)

    let k2q = mk_nat_mul(tp.arena_mut(), k2_tm, q_tm);
    let r_k2q = tp.refl(k2q);
    let e3 = tp.app2_eq(add_c, r_k2q, dk_q_eq);
    let sl_dkd = mk_nat_add(tp.arena_mut(), sl_tm, dk_d_tm);
    let e4_raw = ref_na_add_assoc(tp, na, k2q, c_tm, sl_dkd);
    let e4 = tp.sym(e4_raw);
    let k1q_eq = tp.trans_chain(&[e1, e2, e3, e4]); // k1 * q = (k2 * q + c) + (slack + dk * d)
    let sum_eq_k1q = tp.sym(k1q_eq);

    let k1q = mk_nat_mul(tp.arena_mut(), k1_tm, q_tm);
    let k2q_c = mk_nat_add(tp.arena_mut(), k2q, c_tm);
    let le_from_add = {
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let v2 = tp.arena_mut().mk_fvar(2, n);
        let a02 = mk_nat_add(tp.arena_mut(), v0, v2);
        let hyp = tp.arena_mut().mk_eq_typed(n, a02, v1);
        let le = mk_nat_le(tp.arena_mut(), v0, v1);
        let s = mk_c_imp(tp.arena_mut(), hyp, le);
        let r = tp.ref_thm_concl(na.nat_le_from_add, s);
        let inst = tp.inst_term(r, vec![(0, n, k2q_c), (1, n, k1q), (2, n, sl_dkd)]);
        tp.mp(l, inst, sum_eq_k1q)
    };
    let iff = ref_na_not_le_iff_lt(tp, na, k2q_c, k1q);
    let not_le = tp.eq_mp_rev(iff, h_lt);
    let th_f = tp.not_elim(l, not_le, le_from_add);
    let th_f_el = tp.exists_elim(l, ex_d, 90, n, th_f);
    let not_ge = tp.not_intro(l, h_ge, th_f_el);
    let iff2 = ref_na_not_le_iff_lt(tp, na, qt_tm, q_tm);
    tp.eq_mp(iff2, not_ge)
}

/// Proves `(h - a_sub) / d1 < (h - b_sub) / d2` for `h_min <= h` (used twice in `wrong_baseline_for_all_horizon`).
#[allow(clippy::too_many_arguments)]
fn prove_div_lt_of_horizon(
    tp: &mut TheoryProof<'_>,
    na: &NatArithHashes,
    h_tm: TermId,
    a_sub: u128,
    d1: u128,
    b_sub: u128,
    d2: u128,
    h_min: u128,
    q_thresh: u128,
    h_ge_min: Step,
) -> Step {
    assert!(b_sub >= a_sub && d1 > d2 && d2 > 0);
    let delta = b_sub - a_sub;
    let c_const = d2 + delta;
    assert!(q_thresh * (d1 - d2) >= c_const);
    assert!(q_thresh * d1 + a_sub <= h_min);

    let n = ty_nat(tp.arena_mut());
    let l = &na.nl.logic;
    let d1_tm = mk_nat_numeral(tp.arena_mut(), d1);
    let d2_tm = mk_nat_numeral(tp.arena_mut(), d2);
    let a_tm = mk_nat_numeral(tp.arena_mut(), a_sub);
    let b_tm = mk_nat_numeral(tp.arena_mut(), b_sub);
    let del_tm = mk_nat_numeral(tp.arena_mut(), delta);
    let qt_tm = mk_nat_numeral(tp.arena_mut(), q_thresh);
    let hmin_tm = mk_nat_numeral(tp.arena_mut(), h_min);

    let ha_tm = if a_sub == 0 {
        h_tm
    } else {
        mk_nat_sub(tp.arena_mut(), h_tm, a_tm)
    };
    let hb_tm = mk_nat_sub(tp.arena_mut(), h_tm, b_tm);
    let q1 = mk_nat_div(tp.arena_mut(), ha_tm, d1_tm);
    let q2 = mk_nat_div(tp.arena_mut(), hb_tm, d2_tm);

    // Suppose q2 <= q1; derive FALSE!
    let h_q2_le_q1 = mk_nat_le(tp.arena_mut(), q2, q1);
    let a_q2_le_q1 = tp.assume(h_q2_le_q1);

    let ref_lt_sdm = |tp: &mut TheoryProof<'_>, num_tm: TermId, d_v: u128| -> Step {
        let d_tm = mk_nat_numeral(tp.arena_mut(), d_v);
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let nz = mk_nat_zero(tp.arena_mut());
        let hp = mk_nat_lt(tp.arena_mut(), nz, v1);
        let d01 = mk_nat_div(tp.arena_mut(), v0, v1);
        let sd = mk_nat_suc(tp.arena_mut(), d01);
        let sdb = mk_nat_mul(tp.arena_mut(), sd, v1);
        let concl = mk_nat_lt(tp.arena_mut(), v0, sdb);
        let s = mk_c_imp(tp.arena_mut(), hp, concl);
        let r = tp.ref_thm_concl(na.nat_lt_succ_div_mul, s);
        let inst = tp.inst_term(r, vec![(0, n, num_tm), (1, n, d_tm)]);
        let p_d = prove_nat_lt(tp, na, 0, d_v);
        tp.mp(l, inst, p_d)
    };
    let ref_dml = |tp: &mut TheoryProof<'_>, num_tm: TermId, d_v: u128| -> Step {
        let d_tm = mk_nat_numeral(tp.arena_mut(), d_v);
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let nz = mk_nat_zero(tp.arena_mut());
        let hp = mk_nat_lt(tp.arena_mut(), nz, v1);
        let d01 = mk_nat_div(tp.arena_mut(), v0, v1);
        let db = mk_nat_mul(tp.arena_mut(), d01, v1);
        let concl = mk_nat_le(tp.arena_mut(), db, v0);
        let s = mk_c_imp(tp.arena_mut(), hp, concl);
        let r = tp.ref_thm_concl(na.nat_div_mul_le, s);
        let inst = tp.inst_term(r, vec![(0, n, num_tm), (1, n, d_tm)]);
        let p_d = prove_nat_lt(tp, na, 0, d_v);
        tp.mp(l, inst, p_d)
    };
    let ref_mlmr = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId, z: TermId, hxy: Step| -> Step {
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let v2 = tp.arena_mut().mk_fvar(2, n);
        let p1 = mk_nat_le(tp.arena_mut(), v0, v1);
        let m02 = mk_nat_mul(tp.arena_mut(), v0, v2);
        let m12 = mk_nat_mul(tp.arena_mut(), v1, v2);
        let p2 = mk_nat_le(tp.arena_mut(), m02, m12);
        let s = mk_c_imp(tp.arena_mut(), p1, p2);
        let r = tp.ref_thm_concl(na.nat_mul_le_mul_r, s);
        let inst = tp.inst_term(r, vec![(0, n, x), (1, n, y), (2, n, z)]);
        tp.mp(l, inst, hxy)
    };

    // hb < (S q2) * d2 <= (S q1) * d2
    let hb_lt_sq2d2 = ref_lt_sdm(tp, hb_tm, d2);
    let sq2 = mk_nat_suc(tp.arena_mut(), q2);
    let sq1 = mk_nat_suc(tp.arena_mut(), q1);
    let sq2_le_sq1 = {
        let bt = tp.arena().ty_bool();
        let lt_q2_sq1 = {
            let lsl = ref_na_lt_succ_le(tp, na, q2, q1);
            tp.eq_mp_rev(lsl, a_q2_le_q1)
        };
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let sv0 = mk_nat_suc(tp.arena_mut(), v0);
        let lhs = mk_nat_lt(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_le(tp.arena_mut(), sv0, v1);
        let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_lt_unfold, s);
        let inst = tp.inst_term(r, vec![(0, n, q2), (1, n, sq1)]);
        tp.eq_mp(inst, lt_q2_sq1)
    };
    let sq2d2_le_sq1d2 = ref_mlmr(tp, sq2, sq1, d2_tm, sq2_le_sq1);
    let sq2d2 = mk_nat_mul(tp.arena_mut(), sq2, d2_tm);
    let sq1d2 = mk_nat_mul(tp.arena_mut(), sq1, d2_tm);
    let hb_lt_sq1d2 = ref_na_lt_le_trans(tp, na, hb_tm, sq2d2, sq1d2, hb_lt_sq2d2, sq2d2_le_sq1d2);

    // Add delta to both sides: hb + delta < sq1 * d2 + delta
    let hb_del_lt = prove_add_lt_add_r(tp, na, hb_tm, sq1d2, del_tm, hb_lt_sq1d2);
    // Prove `hb + delta = ha`!
    let hb_del_eq_ha = {
        let b_le_min = prove_nat_le(tp, na, b_sub, h_min);
        let b_le_h = ref_na_le_trans(tp, na, b_tm, hmin_tm, h_tm, b_le_min, h_ge_min);
        let sar = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let hl = mk_nat_le(tp.arena_mut(), v1, v0);
            let s01 = mk_nat_sub(tp.arena_mut(), v0, v1);
            let a_s = mk_nat_add(tp.arena_mut(), s01, v1);
            let eq = tp.arena_mut().mk_eq_typed(n, a_s, v0);
            let s = mk_c_imp(tp.arena_mut(), hl, eq);
            let r = tp.ref_thm_concl(na.nat_sub_add_right, s);
            let inst = tp.inst_term(r, vec![(0, n, h_tm), (1, n, b_tm)]);
            tp.mp(l, inst, b_le_h)
        }; // hb + b = h
        if a_sub == 0 {
            // b == delta, so hb + delta = h = ha
            sar
        } else {
            // b = a + delta, so a + (hb + delta) = h => h - a = hb + delta
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_hb = tp.refl(hb_tm);
            let ad_eq_b = prove_nat_add(tp, na, delta, a_sub);
            let s_adb = tp.sym(ad_eq_b);
            let t1 = tp.app2_eq(add_c, r_hb, s_adb); // hb + b = hb + (delta + a)
            let as_ = ref_na_add_assoc(tp, na, hb_tm, del_tm, a_tm);
            let hb_del = mk_nat_add(tp.arena_mut(), hb_tm, del_tm);
            let cm = ref_na_add_comm(tp, na, a_tm, hb_del);
            let st1 = tp.sym(t1);
            let full = tp.trans_chain(&[cm, as_, st1, sar]); // a + (hb + delta) = h
            let sac = {
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let v1 = tp.arena_mut().mk_fvar(1, n);
                let v2 = tp.arena_mut().mk_fvar(2, n);
                let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
                let hyp = tp.arena_mut().mk_eq_typed(n, a01, v2);
                let s20 = mk_nat_sub(tp.arena_mut(), v2, v0);
                let concl = tp.arena_mut().mk_eq_typed(n, s20, v1);
                let s = mk_c_imp(tp.arena_mut(), hyp, concl);
                let r = tp.ref_thm_concl(na.nat_sub_add_cancel, s);
                let inst = tp.inst_term(r, vec![(0, n, a_tm), (1, n, hb_del), (2, n, h_tm)]);
                tp.mp(l, inst, full)
            };
            tp.sym(sac)
        }
    };
    // Rewrite `(S q1) * d2 + delta = d2 * q1 + (d2 + delta)`
    let rhs_eq = {
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let msl = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let sv0 = mk_nat_suc(tp.arena_mut(), v0);
            let lhs = mk_nat_mul(tp.arena_mut(), sv0, v1);
            let m01 = mk_nat_mul(tp.arena_mut(), v0, v1);
            let rhs = mk_nat_add(tp.arena_mut(), v1, m01);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_mul_suc_l, s);
            tp.inst_term(r, vec![(0, n, q1), (1, n, d2_tm)])
        }; // S q1 * d2 = d2 + q1 * d2
        let _q1d2 = mk_nat_mul(tp.arena_mut(), q1, d2_tm);
        let cm_q1d2 = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let lhs = mk_nat_mul(tp.arena_mut(), v0, v1);
            let rhs = mk_nat_mul(tp.arena_mut(), v1, v0);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_mul_comm, s);
            tp.inst_term(r, vec![(0, n, q1), (1, n, d2_tm)])
        };
        let r_d2 = tp.refl(d2_tm);
        let e1 = tp.app2_eq(add_c, r_d2, cm_q1d2);
        let d2q1 = mk_nat_mul(tp.arena_mut(), d2_tm, q1);
        let cm_add = ref_na_add_comm(tp, na, d2_tm, d2q1);
        let sq1_eq = tp.trans_chain(&[msl, e1, cm_add]); // S q1 * d2 = d2 * q1 + d2
        let r_del = tp.refl(del_tm);
        let t1 = tp.app2_eq(add_c, sq1_eq, r_del);
        let t2 = ref_na_add_assoc(tp, na, d2q1, d2_tm, del_tm);
        let r_d2q1 = tp.refl(d2q1);
        let sum_c = prove_nat_add(tp, na, d2, delta);
        let t3 = tp.app2_eq(add_c, r_d2q1, sum_c);
        tp.trans_chain(&[t1, t2, t3])
    };
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let lt_eq = tp.app2_eq(lt_c, hb_del_eq_ha, rhs_eq);
    let ha_lt_rhs = tp.eq_mp(lt_eq, hb_del_lt);

    // Combine with `d1 * q1 = q1 * d1 <= ha`
    let q1d1_le_ha = ref_dml(tp, ha_tm, d1);
    let cm_d1q1 = {
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let lhs = mk_nat_mul(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_mul(tp.arena_mut(), v1, v0);
        let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_mul_comm, s);
        tp.inst_term(r, vec![(0, n, d1_tm), (1, n, q1)])
    };
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let r_ha = tp.refl(ha_tm);
    let le_eq_d1 = tp.app2_eq(le_c, cm_d1q1, r_ha);
    let d1q1_le_ha = tp.eq_mp_rev(le_eq_d1, q1d1_le_ha);
    let d1q1 = mk_nat_mul(tp.arena_mut(), d1_tm, q1);
    let d2q1 = mk_nat_mul(tp.arena_mut(), d2_tm, q1);
    let c_tm = mk_nat_numeral(tp.arena_mut(), c_const);
    let d2q1_c = mk_nat_add(tp.arena_mut(), d2q1, c_tm);
    let d1q1_lt = ref_na_le_lt_trans(tp, na, d1q1, ha_tm, d2q1_c, d1q1_le_ha, ha_lt_rhs);

    // By linear mul bound: q1 < q_thresh => S q1 <= q_thresh
    let q1_lt_qt = prove_linear_mul_bound(tp, na, q1, d1, d2, c_const, q_thresh, d1q1_lt);
    let sq1_le_qt = {
        let bt = tp.arena().ty_bool();
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let sv0 = mk_nat_suc(tp.arena_mut(), v0);
        let lhs = mk_nat_lt(tp.arena_mut(), v0, v1);
        let rhs = mk_nat_le(tp.arena_mut(), sv0, v1);
        let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
        let r = tp.ref_thm_concl(na.nat_lt_unfold, s);
        let inst = tp.inst_term(r, vec![(0, n, q1), (1, n, qt_tm)]);
        tp.eq_mp(inst, q1_lt_qt)
    };
    // ha < (S q1) * d1 <= q_thresh * d1
    let ha_lt_sq1d1 = ref_lt_sdm(tp, ha_tm, d1);
    let sq1d1_le_qtd1 = ref_mlmr(tp, sq1, qt_tm, d1_tm, sq1_le_qt);
    let sq1d1 = mk_nat_mul(tp.arena_mut(), sq1, d1_tm);
    let qtd1 = mk_nat_mul(tp.arena_mut(), qt_tm, d1_tm);
    let ha_lt_qtd1 = ref_na_lt_le_trans(tp, na, ha_tm, sq1d1, qtd1, ha_lt_sq1d1, sq1d1_le_qtd1);
    let qtd1_eq = prove_nat_mul(tp, na, q_thresh, d1);
    let r_ha2 = tp.refl(ha_tm);
    let e_lt_q = tp.app2_eq(lt_c, r_ha2, qtd1_eq);
    let ha_lt_num = tp.eq_mp(e_lt_q, ha_lt_qtd1);

    // Derive `h < q_thresh * d1 + a_sub`, contradicting `h_min <= h`!
    let h_lt_cap = if a_sub == 0 {
        ha_lt_num
    } else {
        let num_tm = mk_nat_numeral(tp.arena_mut(), q_thresh * d1);
        let ha_a_lt = prove_add_lt_add_r(tp, na, ha_tm, num_tm, a_tm, ha_lt_num);
        let a_le_min = prove_nat_le(tp, na, a_sub, h_min);
        let a_le_h = ref_na_le_trans(tp, na, a_tm, hmin_tm, h_tm, a_le_min, h_ge_min);
        let sar = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let hl = mk_nat_le(tp.arena_mut(), v1, v0);
            let s01 = mk_nat_sub(tp.arena_mut(), v0, v1);
            let a_s = mk_nat_add(tp.arena_mut(), s01, v1);
            let eq = tp.arena_mut().mk_eq_typed(n, a_s, v0);
            let s = mk_c_imp(tp.arena_mut(), hl, eq);
            let r = tp.ref_thm_concl(na.nat_sub_add_right, s);
            let inst = tp.inst_term(r, vec![(0, n, h_tm), (1, n, a_tm)]);
            tp.mp(l, inst, a_le_h)
        };
        let sum_cap = prove_nat_add(tp, na, q_thresh * d1, a_sub);
        let e_cap = tp.app2_eq(lt_c, sar, sum_cap);
        tp.eq_mp(e_cap, ha_a_lt)
    };
    let cap_v = q_thresh * d1 + a_sub;
    let cap_tm = mk_nat_numeral(tp.arena_mut(), cap_v);
    let cap_le_min = prove_nat_le(tp, na, cap_v, h_min);
    let cap_le_h = ref_na_le_trans(tp, na, cap_tm, hmin_tm, h_tm, cap_le_min, h_ge_min);
    let iff_f = ref_na_not_le_iff_lt(tp, na, cap_tm, h_tm);
    let not_le = tp.eq_mp_rev(iff_f, h_lt_cap);
    let th_f = tp.not_elim(l, not_le, cap_le_h);
    let not_q2_le_q1 = tp.not_intro(l, h_q2_le_q1, th_f);
    let iff_goal = ref_na_not_le_iff_lt(tp, na, q2, q1);
    tp.eq_mp(iff_goal, not_q2_le_q1)
}

pub fn admit_godel_switch_theory(core: &mut Core) -> Result<GodelSwitchHashes, CoreError> {
    let switch_gate_base = admit_switch_gate_base(core)?;
    let ct = admit_godel_switch_core_theorems(core)?;
    let m = &ct.model;
    let na = &m.na;
    let l = na.nl.logic;

    // ---- 1. Define WrongBaselineExample (9 constants) ----
    let mut wb_incumbent_worker = ConcWorker {
        const_id: C_WB_INCUMBENT_WORKER,
        def_hash: [0u8; 32],
        worker_id: 10,
        cost_per_job: 10,
        state_schema: 0,
        behavior_id: 1,
    };
    wb_incumbent_worker.def_hash = admit_or_reuse_def_const(
        core,
        C_WB_INCUMBENT_WORKER,
        0,
        register_godel_switch_sigs,
        |a| wb_incumbent_worker.mk_rhs(a),
    )?;

    let mut wb_worker_a = ConcWorker {
        const_id: C_WB_WORKER_A,
        def_hash: [0u8; 32],
        worker_id: 11,
        cost_per_job: 6,
        state_schema: 0,
        behavior_id: 1,
    };
    wb_worker_a.def_hash = admit_or_reuse_def_const(
        core,
        C_WB_WORKER_A,
        0,
        register_godel_switch_sigs,
        |a| wb_worker_a.mk_rhs(a),
    )?;

    let mut wb_worker_b = ConcWorker {
        const_id: C_WB_WORKER_B,
        def_hash: [0u8; 32],
        worker_id: 12,
        cost_per_job: 4,
        state_schema: 0,
        behavior_id: 1,
    };
    wb_worker_b.def_hash = admit_or_reuse_def_const(
        core,
        C_WB_WORKER_B,
        0,
        register_godel_switch_sigs,
        |a| wb_worker_b.mk_rhs(a),
    )?;

    let mut wb_halt_policy = ConcPolicy {
        const_id: C_WB_HALT_POLICY,
        def_hash: [0u8; 32],
        policy_id: 0,
        order: vec![],
        prior_weights: vec![],
        step_cost: 1,
        search_budget_cap: 0,
    };
    wb_halt_policy.def_hash = admit_or_reuse_def_const(
        core,
        C_WB_HALT_POLICY,
        0,
        register_godel_switch_sigs,
        |a| wb_halt_policy.mk_rhs(a),
    )?;

    let mut wb_pending_b_policy = ConcPolicy {
        const_id: C_WB_PENDING_B_POLICY,
        def_hash: [0u8; 32],
        policy_id: 1,
        order: vec![2],
        prior_weights: vec![1],
        step_cost: 15,
        search_budget_cap: 1,
    };
    wb_pending_b_policy.def_hash = admit_or_reuse_def_const(
        core,
        C_WB_PENDING_B_POLICY,
        0,
        register_godel_switch_sigs,
        |a| wb_pending_b_policy.mk_rhs(a),
    )?;

    let mut wb_patch_a = ConcPatch {
        const_id: C_WB_PATCH_A,
        def_hash: [0u8; 32],
        patch_id: 1,
        kind: ConcPatchKind::WorkerUpgrade {
            new_worker: wb_worker_a.clone(),
            migration_id: 0,
            next_policy: Some(wb_halt_policy.clone()),
        },
        install_cost: 10,
        migration_cost: 0,
        proof_check_cost: 0,
    };
    wb_patch_a.def_hash = admit_or_reuse_def_const(
        core,
        C_WB_PATCH_A,
        0,
        register_godel_switch_sigs,
        |a| wb_patch_a.mk_rhs(a),
    )?;

    let mut wb_patch_b = ConcPatch {
        const_id: C_WB_PATCH_B,
        def_hash: [0u8; 32],
        patch_id: 2,
        kind: ConcPatchKind::WorkerUpgrade {
            new_worker: wb_worker_b.clone(),
            migration_id: 0,
            next_policy: Some(wb_halt_policy.clone()),
        },
        install_cost: 4,
        migration_cost: 0,
        proof_check_cost: 0,
    };
    wb_patch_b.def_hash = admit_or_reuse_def_const(
        core,
        C_WB_PATCH_B,
        0,
        register_godel_switch_sigs,
        |a| wb_patch_b.mk_rhs(a),
    )?;

    let mut wb_deployment = ConcDeployment {
        const_id: C_WB_DEPLOYMENT,
        def_hash: [0u8; 32],
        deployment_id: 1,
        spec_behavior_id: 1,
        job_reward: 1,
        switch_check_cost: 1,
        base_proof_check_cost: 0,
        allow_0_to_1_mig_42: false,
        catalog: vec![(2, wb_patch_b.clone())],
    };
    wb_deployment.def_hash = admit_or_reuse_def_const(
        core,
        C_WB_DEPLOYMENT,
        0,
        register_godel_switch_sigs,
        |a| wb_deployment.mk_rhs(a),
    )?;

    let mk_wb_snap_rhs = |a: &mut HolArena| -> TermId {
        let n = ty_nat(a);
        let vh = a.mk_fvar(0, n);
        let f0 = a.mk_const0(C_WB_INCUMBENT_WORKER);
        let f1 = a.mk_const0(C_WB_PENDING_B_POLICY);
        let f2 = mk_nat_numeral(a, 100);
        let f3 = mk_nat_zero(a);
        let f4 = mk_nat_list_lit(a, &[10]);
        let one = mk_nat_numeral(a, 1);
        let f5 = mk_nat_add(a, vh, one);
        let body = mk_c0(a, C_MK_SNAPSHOT, &[f0, f1, f2, f3, f4, f5]);
        mk_lam(a, 0, n, body)
    };
    let wb_snapshot_def = admit_or_reuse_def_const(
        core,
        C_WB_SNAPSHOT,
        0,
        register_godel_switch_sigs,
        mk_wb_snap_rhs,
    )?;
    let wb_snapshot_unfold = admit_unfold_eq(
        core,
        C_WB_SNAPSHOT,
        0,
        wb_snapshot_def,
        |a| vec![ty_nat(a)],
        register_godel_switch_sigs,
        mk_wb_snap_rhs,
    )?;

    // ---- 2. Define SelfModificationAndNegativeExamples (16 constants) ----
    let mut sm_base_worker = ConcWorker {
        const_id: C_SM_BASE_WORKER,
        def_hash: [0u8; 32],
        worker_id: 20,
        cost_per_job: 10,
        state_schema: 0,
        behavior_id: 2,
    };
    sm_base_worker.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_BASE_WORKER,
        0,
        register_godel_switch_sigs,
        |a| sm_base_worker.mk_rhs(a),
    )?;

    let mut sm_slow_worker = ConcWorker {
        const_id: C_SM_SLOW_WORKER,
        def_hash: [0u8; 32],
        worker_id: 21,
        cost_per_job: 10,
        state_schema: 0,
        behavior_id: 2,
    };
    sm_slow_worker.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_SLOW_WORKER,
        0,
        register_godel_switch_sigs,
        |a| sm_slow_worker.mk_rhs(a),
    )?;

    let mut sm_unsafe_worker = ConcWorker {
        const_id: C_SM_UNSAFE_WORKER,
        def_hash: [0u8; 32],
        worker_id: 23,
        cost_per_job: 1,
        state_schema: 0,
        behavior_id: 99,
    };
    sm_unsafe_worker.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_UNSAFE_WORKER,
        0,
        register_godel_switch_sigs,
        |a| sm_unsafe_worker.mk_rhs(a),
    )?;

    let mut sm_fast_worker = ConcWorker {
        const_id: C_SM_FAST_WORKER,
        def_hash: [0u8; 32],
        worker_id: 24,
        cost_per_job: 2,
        state_schema: 0,
        behavior_id: 2,
    };
    sm_fast_worker.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_FAST_WORKER,
        0,
        register_godel_switch_sigs,
        |a| sm_fast_worker.mk_rhs(a),
    )?;

    let mut sm_fast_migrated_worker = ConcWorker {
        const_id: C_SM_FAST_MIGRATED_WORKER,
        def_hash: [0u8; 32],
        worker_id: 25,
        cost_per_job: 2,
        state_schema: 1,
        behavior_id: 2,
    };
    sm_fast_migrated_worker.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_FAST_MIGRATED_WORKER,
        0,
        register_godel_switch_sigs,
        |a| sm_fast_migrated_worker.mk_rhs(a),
    )?;

    let mut sm_halt_policy = ConcPolicy {
        const_id: C_SM_HALT_POLICY,
        def_hash: [0u8; 32],
        policy_id: 99,
        order: vec![],
        prior_weights: vec![],
        step_cost: 1,
        search_budget_cap: 0,
    };
    sm_halt_policy.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_HALT_POLICY,
        0,
        register_godel_switch_sigs,
        |a| sm_halt_policy.mk_rhs(a),
    )?;

    let mut sm_flat_levin_policy = ConcPolicy {
        const_id: C_SM_FLAT_LEVIN_POLICY,
        def_hash: [0u8; 32],
        policy_id: 100,
        order: vec![1, 2, 3, 4],
        prior_weights: vec![1, 1, 1, 1],
        step_cost: 10,
        search_budget_cap: 4,
    };
    sm_flat_levin_policy.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_FLAT_LEVIN_POLICY,
        0,
        register_godel_switch_sigs,
        |a| sm_flat_levin_policy.mk_rhs(a),
    )?;

    let mut sm_adaptive_levin_policy = ConcPolicy {
        const_id: C_SM_ADAPTIVE_LEVIN_POLICY,
        def_hash: [0u8; 32],
        policy_id: 101,
        order: vec![4, 1, 2, 3],
        prior_weights: vec![8, 1, 1, 1],
        step_cost: 10,
        search_budget_cap: 4,
    };
    sm_adaptive_levin_policy.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_ADAPTIVE_LEVIN_POLICY,
        0,
        register_godel_switch_sigs,
        |a| sm_adaptive_levin_policy.mk_rhs(a),
    )?;

    let mut sm_slow_patch = ConcPatch {
        const_id: C_SM_SLOW_PATCH,
        def_hash: [0u8; 32],
        patch_id: 1,
        kind: ConcPatchKind::WorkerUpgrade {
            new_worker: sm_slow_worker.clone(),
            migration_id: 0,
            next_policy: Some(sm_halt_policy.clone()),
        },
        install_cost: 4,
        migration_cost: 0,
        proof_check_cost: 1,
    };
    sm_slow_patch.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_SLOW_PATCH,
        0,
        register_godel_switch_sigs,
        |a| sm_slow_patch.mk_rhs(a),
    )?;

    let mut sm_unsafe_patch = ConcPatch {
        const_id: C_SM_UNSAFE_PATCH,
        def_hash: [0u8; 32],
        patch_id: 3,
        kind: ConcPatchKind::WorkerUpgrade {
            new_worker: sm_unsafe_worker.clone(),
            migration_id: 0,
            next_policy: Some(sm_halt_policy.clone()),
        },
        install_cost: 1,
        migration_cost: 0,
        proof_check_cost: 0,
    };
    sm_unsafe_patch.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_UNSAFE_PATCH,
        0,
        register_godel_switch_sigs,
        |a| sm_unsafe_patch.mk_rhs(a),
    )?;

    let mut sm_fast_worker_patch = ConcPatch {
        const_id: C_SM_FAST_WORKER_PATCH,
        def_hash: [0u8; 32],
        patch_id: 4,
        kind: ConcPatchKind::WorkerUpgrade {
            new_worker: sm_fast_worker.clone(),
            migration_id: 0,
            next_policy: Some(sm_halt_policy.clone()),
        },
        install_cost: 6,
        migration_cost: 0,
        proof_check_cost: 2,
    };
    sm_fast_worker_patch.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_FAST_WORKER_PATCH,
        0,
        register_godel_switch_sigs,
        |a| sm_fast_worker_patch.mk_rhs(a),
    )?;

    let mut sm_self_upgrade_patch = ConcPatch {
        const_id: C_SM_SELF_UPGRADE_PATCH,
        def_hash: [0u8; 32],
        patch_id: 50,
        kind: ConcPatchKind::PolicySelfUpgrade {
            new_policy: sm_adaptive_levin_policy.clone(),
        },
        install_cost: 3,
        migration_cost: 0,
        proof_check_cost: 2,
    };
    sm_self_upgrade_patch.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_SELF_UPGRADE_PATCH,
        0,
        register_godel_switch_sigs,
        |a| sm_self_upgrade_patch.mk_rhs(a),
    )?;

    let mut sm_bad_migration_patch = ConcPatch {
        const_id: C_SM_BAD_MIGRATION_PATCH,
        def_hash: [0u8; 32],
        patch_id: 51,
        kind: ConcPatchKind::WorkerUpgrade {
            new_worker: sm_fast_migrated_worker.clone(),
            migration_id: 999,
            next_policy: Some(sm_halt_policy.clone()),
        },
        install_cost: 4,
        migration_cost: 1,
        proof_check_cost: 1,
    };
    sm_bad_migration_patch.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_BAD_MIGRATION_PATCH,
        0,
        register_godel_switch_sigs,
        |a| sm_bad_migration_patch.mk_rhs(a),
    )?;

    let mut sm_deployment = ConcDeployment {
        const_id: C_SM_DEPLOYMENT,
        def_hash: [0u8; 32],
        deployment_id: 2,
        spec_behavior_id: 2,
        job_reward: 1,
        switch_check_cost: 1,
        base_proof_check_cost: 1,
        allow_0_to_1_mig_42: true,
        catalog: vec![
            (1, sm_slow_patch.clone()),
            (3, sm_unsafe_patch.clone()),
            (4, sm_fast_worker_patch.clone()),
        ],
    };
    sm_deployment.def_hash = admit_or_reuse_def_const(
        core,
        C_SM_DEPLOYMENT,
        0,
        register_godel_switch_sigs,
        |a| sm_deployment.mk_rhs(a),
    )?;

    let mk_sm_snap_rhs = |a: &mut HolArena| -> TermId {
        let f0 = a.mk_const0(C_SM_BASE_WORKER);
        let f1 = a.mk_const0(C_SM_FLAT_LEVIN_POLICY);
        let f2 = mk_nat_numeral(a, 777);
        let f3 = mk_nat_zero(a);
        let f4 = mk_nat_list_lit(a, &[20, 100]);
        let f5 = mk_nat_numeral(a, 101);
        mk_c0(a, C_MK_SNAPSHOT, &[f0, f1, f2, f3, f4, f5])
    };
    let sm_snapshot_def = admit_or_reuse_def_const(
        core,
        C_SM_SNAPSHOT,
        0,
        register_godel_switch_sigs,
        mk_sm_snap_rhs,
    )?;

    let mk_sm_cert_rhs = |a: &mut HolArena| -> TermId {
        let d = a.mk_const0(C_SM_DEPLOYMENT);
        let s = a.mk_const0(C_SM_SNAPSHOT);
        let p = a.mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let ct_t = mk_c_true(a);
        let lb = mk_nat_numeral(a, 38);
        let ub = mk_nat_numeral(a, 24);
        mk_c0(a, C_MK_SWITCH_CERT_FN, &[d, s, p, ct_t, lb, ub])
    };
    let sm_valid_cert_def = admit_or_reuse_def_const(
        core,
        C_SM_VALID_CERT,
        0,
        register_godel_switch_sigs,
        mk_sm_cert_rhs,
    )?;

    // Helper: prove projections of `wbSnapshot h` for symbolic or concrete `h_tm`
    let prove_wb_snap_proj = |tp: &mut TheoryProof<'_>, h_tm: TermId, field_id: u32, idx: usize| -> Step {
        let n = ty_nat(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let zh = tp.arena_mut().mk_fvar(0, n);
        let f0 = tp.arena_mut().mk_const0(C_WB_INCUMBENT_WORKER);
        let f1 = tp.arena_mut().mk_const0(C_WB_PENDING_B_POLICY);
        let f2 = mk_nat_numeral(tp.arena_mut(), 100);
        let f3 = mk_nat_zero(tp.arena_mut());
        let f4 = mk_nat_list_lit(tp.arena_mut(), &[10]);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let f5_z = mk_nat_add(tp.arena_mut(), zh, one);
        let rhs_z = mk_c0(tp.arena_mut(), C_MK_SNAPSHOT, &[f0, f1, f2, f3, f4, f5_z]);
        let lhs_z = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[zh]);
        let su = tp.arena_mut().mk_eq_typed(snap_ty, lhs_z, rhs_z);
        let r = tp.ref_thm_concl(wb_snapshot_unfold, su);
        let u = tp.inst_term(r, vec![(0, n, h_tm)]);
        let fc = tp.arena_mut().mk_const0(field_id);
        let t1 = tp.app_eq(fc, u);
        let ftys = ty_snapshot_fields(tp.arena_mut());
        let f5 = mk_nat_add(tp.arena_mut(), h_tm, one);
        let t2 = ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, field_id, idx, &ftys, &[f0, f1, f2, f3, f4, f5]);
        tp.trans(t1, t2)
    };

    let prove_sm_snap_proj = |tp: &mut TheoryProof<'_>, field_id: u32, idx: usize| -> Step {
        let snap_ty = ty_snapshot(tp.arena_mut());
        let c_tm = tp.arena_mut().mk_const0(C_SM_SNAPSHOT);
        let rhs = mk_sm_snap_rhs(tp.arena_mut());
        let s = tp.arena_mut().mk_eq_typed(snap_ty, c_tm, rhs);
        let def_th = tp.ref_thm_concl(sm_snapshot_def, s);
        let fc = tp.arena_mut().mk_const0(field_id);
        let t1 = tp.app_eq(fc, def_th);
        let ftys = ty_snapshot_fields(tp.arena_mut());
        let f0 = tp.arena_mut().mk_const0(C_SM_BASE_WORKER);
        let f1 = tp.arena_mut().mk_const0(C_SM_FLAT_LEVIN_POLICY);
        let f2 = mk_nat_numeral(tp.arena_mut(), 777);
        let f3 = mk_nat_zero(tp.arena_mut());
        let f4 = mk_nat_list_lit(tp.arena_mut(), &[20, 100]);
        let f5 = mk_nat_numeral(tp.arena_mut(), 101);
        let t2 = ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, field_id, idx, &ftys, &[f0, f1, f2, f3, f4, f5]);
        tp.trans(t1, t2)
    };

    // Helper: prove `frozenJobs wbDeployment worker fuel_tm = fuel_tm / cost` for symbolic `fuel_tm`
    let prove_wb_frozen_sym = |tp: &mut TheoryProof<'_>, worker: &ConcWorker, fuel_tm: TermId| -> Step {
        let n = ty_nat(tp.arena_mut());
        let dep_ty = ty_deployment(tp.arena_mut());
        let w_ty = ty_worker(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(C_WB_DEPLOYMENT);
        let w_tm = tp.arena_mut().mk_const0(worker.const_id);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let u = {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zw = tp.arena_mut().mk_fvar(1, w_ty);
            let zf = tp.arena_mut().mk_fvar(2, n);
            let cpj = mk_c0(tp.arena_mut(), C_WORKER_COST_PER_JOB, &[zw]);
            let st = mk_nat_max(tp.arena_mut(), one, cpj);
            let jobs = mk_nat_div(tp.arena_mut(), zf, st);
            let rew = mk_c0(tp.arena_mut(), C_DEP_JOB_REWARD, &[zd]);
            let rhs = mk_nat_mul(tp.arena_mut(), jobs, rew);
            let lhs = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[zd, zw, zf]);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(m.frozen_jobs_unfold, s);
            tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, w_ty, w_tm), (2, n, fuel_tm)])
        };
        let e_cpj = worker.prove_proj(tp, m, C_WORKER_COST_PER_JOB, 1);
        let max_c = tp.arena_mut().mk_const0(C_NAT_MAX);
        let r1 = tp.refl(one);
        let m1 = tp.app2_eq(max_c, r1, e_cpj);
        let m2 = prove_nat_max(tp, na, 1, worker.cost_per_job);
        let st_eq = tp.trans(m1, m2);
        let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
        let rf = tp.refl(fuel_tm);
        let jobs_eq = tp.app2_eq(div_c, rf, st_eq);
        let rew_eq = wb_deployment.prove_proj(tp, m, C_DEP_JOB_REWARD, 2); // = num 1
        let s0_eq_1 = prove_nat_suc(tp, na, 0);
        let one_eq_s0 = tp.sym(s0_eq_1);
        let rew_s0 = tp.trans(rew_eq, one_eq_s0);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let p1 = tp.app2_eq(mul_c, jobs_eq, rew_s0);
        let cost_tm = mk_nat_numeral(tp.arena_mut(), 1u128.max(worker.cost_per_job));
        let q_tm = mk_nat_div(tp.arena_mut(), fuel_tm, cost_tm);
        let p2 = ref_na_mul_one_r(tp, na, q_tm);
        tp.trans_chain(&[u, p1, p2])
    };

    // Helper: prove `(x + c) - c = x` for symbolic `x` and `c`
    let prove_add_sub_cancel_sym = |tp: &mut TheoryProof<'_>, x_tm: TermId, c_tm: TermId| -> Step {
        let n = ty_nat(tp.arena_mut());
        let cm = ref_na_add_comm(tp, na, c_tm, x_tm); // c + x = x + c
        let xc = mk_nat_add(tp.arena_mut(), x_tm, c_tm);
        let v0 = tp.arena_mut().mk_fvar(0, n);
        let v1 = tp.arena_mut().mk_fvar(1, n);
        let v2 = tp.arena_mut().mk_fvar(2, n);
        let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
        let hyp = tp.arena_mut().mk_eq_typed(n, a01, v2);
        let s20 = mk_nat_sub(tp.arena_mut(), v2, v0);
        let concl = tp.arena_mut().mk_eq_typed(n, s20, v1);
        let s = mk_c_imp(tp.arena_mut(), hyp, concl);
        let r = tp.ref_thm_concl(na.nat_sub_add_cancel, s);
        let inst = tp.inst_term(r, vec![(0, n, c_tm), (1, n, x_tm), (2, n, xc)]);
        tp.mp(&l, inst, cm)
    };

    // ---- 3. Private helpers `wb_install_a_value` & `wb_continue_value` ----
    // wb_install_a_value: (10 <= h) -> rolloutValue wbDeployment (wbSnapshot h) (installNow wbPatchA) = (h - 10) / 6
    let wb_install_a_value = admit_thm_gs(core, |tp| {
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let arm_ty = ty_switch_arm(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let w_ty = ty_worker(tp.arena_mut());
        let pol_ty = ty_search_policy(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let pol_n = ty_pair(tp.arena_mut(), pol_ty, n);
        let vh = tp.arena_mut().mk_fvar(0, n);
        let k10 = mk_nat_numeral(tp.arena_mut(), 10);
        let k6 = mk_nat_numeral(tp.arena_mut(), 6);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_ge_10 = mk_nat_le(tp.arena_mut(), k10, vh);
        let a_ge10 = tp.assume(h_ge_10);

        let d_tm = tp.arena_mut().mk_const0(C_WB_DEPLOYMENT);
        let snap_h = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[vh]);
        let pa_tm = tp.arena_mut().mk_const0(C_WB_PATCH_A);
        let arm_tm = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[pa_tm]);

        // Unfold rolloutValue
        let rv_u = {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zs = tp.arena_mut().mk_fvar(1, snap_ty);
            let za = tp.arena_mut().mk_fvar(2, arm_ty);
            let chk = mk_c0(tp.arena_mut(), C_EFF_SWITCH_CHECK_COST, &[zd]);
            let rf = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[zs]);
            let chk_le = mk_nat_le(tp.arena_mut(), chk, rf);
            let after_chk = mk_nat_sub(tp.arena_mut(), rf, chk);
            let aw = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_WORKER, &[zs]);
            let ap = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_POLICY, &[zs]);
            let sc = mk_c0(tp.arena_mut(), C_SNAP_SEARCH_CURSOR, &[zs]);
            let cont_br = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, aw, ap, sc, after_chk]);
            let vp = tp.arena_mut().mk_fvar(3, pat_ty);
            let app_cost = mk_c0(tp.arena_mut(), C_PATCH_APPLY_COST, &[vp]);
            let app_le = mk_nat_le(tp.arena_mut(), app_cost, after_chk);
            let st = mk_c0(tp.arena_mut(), C_APPLY_PATCH_STATE, &[aw, ap, sc, vp]);
            let st_w = mk_fst(tp.arena_mut(), w_ty, pol_n, st);
            let st_pn = mk_snd(tp.arena_mut(), w_ty, pol_n, st);
            let st_pol = mk_fst(tp.arena_mut(), pol_ty, n, st_pn);
            let st_cur = mk_snd(tp.arena_mut(), pol_ty, n, st_pn);
            let rem = mk_nat_sub(tp.arena_mut(), after_chk, app_cost);
            let ev_inst = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, st_w, st_pol, st_cur, rem]);
            let inst_body = mk_c_cond(tp.arena_mut(), n, app_le, ev_inst, nz);
            let f_inst = mk_lam(tp.arena_mut(), 3, pat_ty, inst_body);
            let arm_val = mk_arm_case(tp.arena_mut(), n, za, f_inst, cont_br);
            let rhs = mk_c_cond(tp.arena_mut(), n, chk_le, arm_val, nz);
            let lhs = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, za]);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(m.rollout_value_unfold, s);
            tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, snap_h), (2, arm_ty, arm_tm)])
        };
        let (_, _, outer_cond) = tp.arena().dest_eq(rv_u.concl).unwrap();
        let (f1, _) = dest_app(tp.arena(), outer_cond).unwrap();
        let (_, arm_val_tm) = dest_app(tp.arena(), f1).unwrap();
        let (f2, cont_br_tm) = dest_app(tp.arena(), arm_val_tm).unwrap();
        let (_, f_inst_tm) = dest_app(tp.arena(), f2).unwrap();

        let chk_eq = wb_deployment.prove_eff_check_cost(tp, m); // = 1
        let rf_eq = prove_wb_snap_proj(tp, vh, C_SNAP_REMAINING_FUEL, 5); // = h + 1
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let h_plus_1 = mk_nat_add(tp.arena_mut(), vh, one);
        let one_le_h1 = {
            let cm = ref_na_add_comm(tp, na, one, vh);
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let v2 = tp.arena_mut().mk_fvar(2, n);
            let a02 = mk_nat_add(tp.arena_mut(), v0, v2);
            let hyp = tp.arena_mut().mk_eq_typed(n, a02, v1);
            let le = mk_nat_le(tp.arena_mut(), v0, v1);
            let s = mk_c_imp(tp.arena_mut(), hyp, le);
            let r = tp.ref_thm_concl(na.nat_le_from_add, s);
            let inst = tp.inst_term(r, vec![(0, n, one), (1, n, h_plus_1), (2, n, vh)]);
            tp.mp(&l, inst, cm)
        };
        let cle1 = tp.app2_eq(le_c, chk_eq, rf_eq);
        let one_le_t = eq_to_true_step(tp, &l, one_le_h1);
        let cle_t = tp.trans(cle1, one_le_t);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![n]);
        let r_av = tp.refl(arm_val_tm);
        let r_z = tp.refl(nz);
        let step1 = tp.app_many_eq(cond_c, &[cle_t, r_av, r_z]);
        let ct1 = tp.cond_true_step(&l, n, arm_val_tm, nz);

        // Reduce arm_case (installNow wbPatchA)
        let pn_ty = tp.arena_mut().ty_fun(pat_ty, n);
        let ac_i = {
            let tv0 = tp.arena_mut().ty_var(0);
            let ft = tp.arena_mut().ty_fun(pat_ty, tv0);
            let zp = tp.arena_mut().mk_fvar(0, pat_ty);
            let zf = tp.arena_mut().mk_fvar(1, ft);
            let zc = tp.arena_mut().mk_fvar(2, tv0);
            let inst_p = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[zp]);
            let lhs = mk_arm_case(tp.arena_mut(), tv0, inst_p, zf, zc);
            let rhs = tp.arena_mut().mk_app(zf, zp);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
            let r = tp.ref_thm_concl(m.arm_case_install, s);
            let rt = tp.inst_type(r, vec![(0, n)]);
            tp.inst_term(rt, vec![(0, pat_ty, pa_tm), (1, pn_ty, f_inst_tm), (2, n, cont_br_tm)])
        };
        let b_i = tp.beta(f_inst_tm, pa_tm);
        let prefix2 = tp.trans_chain(&[rv_u, step1, ct1, ac_i, b_i]);
        let (_, _, inst_cond) = tp.arena().dest_eq(prefix2.concl).unwrap();
        let (fi1, _) = dest_app(tp.arena(), inst_cond).unwrap();
        let (_, ev_inst_tm) = dest_app(tp.arena(), fi1).unwrap();

        // afterCheck = (h + 1) - 1 = h
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let ac1 = tp.app2_eq(sub_c, rf_eq, chk_eq);
        let ac2 = prove_add_sub_cancel_sym(tp, vh, one);
        let ac_eq = tp.trans(ac1, ac2); // afterCheck = vh

        // appCost = 10 <= h
        let app_eq = wb_patch_a.prove_apply_cost(tp, m); // = 10
        let ale1 = tp.app2_eq(le_c, app_eq, ac_eq);
        let ale_t = eq_to_true_step(tp, &l, a_ge10);
        let ale_eq = tp.trans(ale1, ale_t);
        let r_ei = tp.refl(ev_inst_tm);
        let step2 = tp.app_many_eq(cond_c, &[ale_eq, r_ei, r_z]);
        let ct2 = tp.cond_true_step(&l, n, ev_inst_tm, nz);

        // applyPatchState -> (wbWorkerA, wbHaltPolicy, 0)
        let aw_eq = prove_wb_snap_proj(tp, vh, C_SNAP_ACTIVE_WORKER, 0);
        let ap_eq = prove_wb_snap_proj(tp, vh, C_SNAP_ACTIVE_POLICY, 1);
        let cur_eq = prove_wb_snap_proj(tp, vh, C_SNAP_SEARCH_CURSOR, 3);
        let aps_c = tp.arena_mut().mk_const0(C_APPLY_PATCH_STATE);
        let r_pa = tp.refl(pa_tm);
        let aps_sub = tp.app_many_eq(aps_c, &[aw_eq, ap_eq, cur_eq, r_pa]);
        let (_, _, _, aps_red) = prove_conc_apply_patch_state(tp, m, &wb_incumbent_worker, &wb_pending_b_policy, 0, &wb_patch_a);
        let st_eq = tp.trans(aps_sub, aps_red);
        let wa_tm = tp.arena_mut().mk_const0(C_WB_WORKER_A);
        let hp_tm = tp.arena_mut().mk_const0(C_WB_HALT_POLICY);
        let pn_pair = mk_pair(tp.arena_mut(), pol_ty, n, hp_tm, nz);
        let fst_w_c = tp.arena_mut().mk_const(C_FST, vec![w_ty, pol_n]);
        let snd_w_c = tp.arena_mut().mk_const(C_SND, vec![w_ty, pol_n]);
        let sw1 = tp.app_eq(fst_w_c, st_eq);
        let sw2 = tp.fst_pair_step(&l, w_ty, pol_n, wa_tm, pn_pair);
        let st_w_eq = tp.trans(sw1, sw2);
        let spn1 = tp.app_eq(snd_w_c, st_eq);
        let spn2 = tp.snd_pair_step(&l, w_ty, pol_n, wa_tm, pn_pair);
        let st_pn_eq = tp.trans(spn1, spn2);
        let fst_p_c = tp.arena_mut().mk_const(C_FST, vec![pol_ty, n]);
        let snd_p_c = tp.arena_mut().mk_const(C_SND, vec![pol_ty, n]);
        let sp1 = tp.app_eq(fst_p_c, st_pn_eq);
        let sp2 = tp.fst_pair_step(&l, pol_ty, n, hp_tm, nz);
        let st_pol_eq = tp.trans(sp1, sp2);
        let sc1 = tp.app_eq(snd_p_c, st_pn_eq);
        let sc2 = tp.snd_pair_step(&l, pol_ty, n, hp_tm, nz);
        let st_cur_eq = tp.trans(sc1, sc2);

        let rem_eq = tp.app2_eq(sub_c, ac_eq, app_eq); // afterCheck - appCost = h - 10
        let h_sub_10 = mk_nat_sub(tp.arena_mut(), vh, k10);
        let er_c = tp.arena_mut().mk_const0(C_EVAL_ROLLOUT);
        let rd = tp.refl(d_tm);
        let er_sub = tp.app_many_eq(er_c, &[rd, st_w_eq, st_pol_eq, st_cur_eq, rem_eq]);

        // Unfold evalRollout wbDeployment wbWorkerA wbHaltPolicy 0 (h - 10): 0 < 0 is FALSE -> frozenJobs = (h - 10) / 6
        let er_u = {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zw = tp.arena_mut().mk_fvar(1, w_ty);
            let zpol = tp.arena_mut().mk_fvar(2, pol_ty);
            let zcur = tp.arena_mut().mk_fvar(3, n);
            let zfuel = tp.arena_mut().mk_fvar(4, n);
            let er_d = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd]);
            let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, zw, zpol, zcur, zfuel]);
            let rhs = mk_eval_rollout_step_body(tp.arena_mut(), zd, er_d, zw, zpol, zcur, zfuel);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(ct.eval_rollout_unfold, s);
            tp.inst_term(
                r,
                vec![
                    (0, dep_ty, d_tm),
                    (1, w_ty, wa_tm),
                    (2, pol_ty, hp_tm),
                    (3, n, nz),
                    (4, n, h_sub_10),
                ],
            )
        };
        let (_, _, er_cond) = tp.arena().dest_eq(er_u.concl).unwrap();
        let (ef1, frz_wa) = dest_app(tp.arena(), er_cond).unwrap();
        let (_, mo_wa) = dest_app(tp.arena(), ef1).unwrap();
        let e_cap = wb_halt_policy.prove_proj(tp, m, C_POLICY_SEARCH_BUDGET_CAP, 4); // = 0
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let clt1 = tp.app2_eq(lt_c, r_z, e_cap);
        let clt2 = prove_nat_lt_eq(tp, na, 0, 0); // = FALSE
        let clt_f = tp.trans(clt1, clt2);
        let r_mow = tp.refl(mo_wa);
        let r_fwa = tp.refl(frz_wa);
        let s_er = tp.app_many_eq(cond_c, &[clt_f, r_mow, r_fwa]);
        let cf_er = tp.cond_false_step(&l, n, mo_wa, frz_wa);
        let fj_wa = prove_wb_frozen_sym(tp, &wb_worker_a, h_sub_10);
        let _ = k6;
        let full = tp.trans_chain(&[prefix2, step2, ct2, er_sub, er_u, s_er, cf_er, fj_wa]);
        tp.disch(&l, h_ge_10, full)
    })?;

    // wb_continue_value: (20 <= h) -> rolloutValue wbDeployment (wbSnapshot h) continueCurrentPolicy =
    //   if (h - 16) / 10 < (h - 20) / 4 then (h - 20) / 4 else (h - 16) / 10
    let wb_continue_value = admit_thm_gs(core, |tp| {
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let arm_ty = ty_switch_arm(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let w_ty = ty_worker(tp.arena_mut());
        let pol_ty = ty_search_policy(tp.arena_mut());
        let n = ty_nat(tp.arena_mut());
        let pol_n = ty_pair(tp.arena_mut(), pol_ty, n);
        let vh = tp.arena_mut().mk_fvar(0, n);
        let k20 = mk_nat_numeral(tp.arena_mut(), 20);
        let k16 = mk_nat_numeral(tp.arena_mut(), 16);
        let k15 = mk_nat_numeral(tp.arena_mut(), 15);
        let k4 = mk_nat_numeral(tp.arena_mut(), 4);
        let k2 = mk_nat_numeral(tp.arena_mut(), 2);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_ge_20 = mk_nat_le(tp.arena_mut(), k20, vh);
        let a_ge20 = tp.assume(h_ge_20);

        let d_tm = tp.arena_mut().mk_const0(C_WB_DEPLOYMENT);
        let snap_h = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[vh]);
        let arm_tm = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let winc_tm = tp.arena_mut().mk_const0(C_WB_INCUMBENT_WORKER);
        let pbp_tm = tp.arena_mut().mk_const0(C_WB_PENDING_B_POLICY);
        let wb_tm = tp.arena_mut().mk_const0(C_WB_WORKER_B);
        let hp_tm = tp.arena_mut().mk_const0(C_WB_HALT_POLICY);
        let pb_tm = tp.arena_mut().mk_const0(C_WB_PATCH_B);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![n]);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let er_c = tp.arena_mut().mk_const0(C_EVAL_ROLLOUT);

        // Unfold rolloutValue
        let rv_u = {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zs = tp.arena_mut().mk_fvar(1, snap_ty);
            let za = tp.arena_mut().mk_fvar(2, arm_ty);
            let chk = mk_c0(tp.arena_mut(), C_EFF_SWITCH_CHECK_COST, &[zd]);
            let rf = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[zs]);
            let chk_le = mk_nat_le(tp.arena_mut(), chk, rf);
            let after_chk = mk_nat_sub(tp.arena_mut(), rf, chk);
            let aw = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_WORKER, &[zs]);
            let ap = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_POLICY, &[zs]);
            let sc = mk_c0(tp.arena_mut(), C_SNAP_SEARCH_CURSOR, &[zs]);
            let cont_br = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, aw, ap, sc, after_chk]);
            let vp = tp.arena_mut().mk_fvar(3, pat_ty);
            let app_cost = mk_c0(tp.arena_mut(), C_PATCH_APPLY_COST, &[vp]);
            let app_le = mk_nat_le(tp.arena_mut(), app_cost, after_chk);
            let st = mk_c0(tp.arena_mut(), C_APPLY_PATCH_STATE, &[aw, ap, sc, vp]);
            let st_w = mk_fst(tp.arena_mut(), w_ty, pol_n, st);
            let st_pn = mk_snd(tp.arena_mut(), w_ty, pol_n, st);
            let st_pol = mk_fst(tp.arena_mut(), pol_ty, n, st_pn);
            let st_cur = mk_snd(tp.arena_mut(), pol_ty, n, st_pn);
            let rem = mk_nat_sub(tp.arena_mut(), after_chk, app_cost);
            let ev_inst = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, st_w, st_pol, st_cur, rem]);
            let inst_body = mk_c_cond(tp.arena_mut(), n, app_le, ev_inst, nz);
            let f_inst = mk_lam(tp.arena_mut(), 3, pat_ty, inst_body);
            let arm_val = mk_arm_case(tp.arena_mut(), n, za, f_inst, cont_br);
            let rhs = mk_c_cond(tp.arena_mut(), n, chk_le, arm_val, nz);
            let lhs = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, za]);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(m.rollout_value_unfold, s);
            tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, snap_h), (2, arm_ty, arm_tm)])
        };
        let (_, _, outer_cond) = tp.arena().dest_eq(rv_u.concl).unwrap();
        let (f1, _) = dest_app(tp.arena(), outer_cond).unwrap();
        let (_, arm_val_tm) = dest_app(tp.arena(), f1).unwrap();
        let (f2, cont_br_tm) = dest_app(tp.arena(), arm_val_tm).unwrap();
        let (_, f_inst_tm) = dest_app(tp.arena(), f2).unwrap();

        let chk_eq = wb_deployment.prove_eff_check_cost(tp, m);
        let rf_eq = prove_wb_snap_proj(tp, vh, C_SNAP_REMAINING_FUEL, 5);
        let h_plus_1 = mk_nat_add(tp.arena_mut(), vh, one);
        let one_le_h1 = {
            let cm = ref_na_add_comm(tp, na, one, vh);
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let v2 = tp.arena_mut().mk_fvar(2, n);
            let a02 = mk_nat_add(tp.arena_mut(), v0, v2);
            let hyp = tp.arena_mut().mk_eq_typed(n, a02, v1);
            let le = mk_nat_le(tp.arena_mut(), v0, v1);
            let s = mk_c_imp(tp.arena_mut(), hyp, le);
            let r = tp.ref_thm_concl(na.nat_le_from_add, s);
            let inst = tp.inst_term(r, vec![(0, n, one), (1, n, h_plus_1), (2, n, vh)]);
            tp.mp(&l, inst, cm)
        };
        let __sw_d1 = tp.app2_eq(le_c, chk_eq, rf_eq);
        let __sw_d2 = eq_to_true_step(tp, &l, one_le_h1);
        let cle_t = tp.trans(__sw_d1, __sw_d2);
        let r_av = tp.refl(arm_val_tm);
        let r_z = tp.refl(nz);
        let s1 = tp.app_many_eq(cond_c, &[cle_t, r_av, r_z]);
        let ct1 = tp.cond_true_step(&l, n, arm_val_tm, nz);
        let pn_ty = tp.arena_mut().ty_fun(pat_ty, n);
        let ac_c = {
            let tv0 = tp.arena_mut().ty_var(0);
            let ft = tp.arena_mut().ty_fun(pat_ty, tv0);
            let zf = tp.arena_mut().mk_fvar(0, ft);
            let zc = tp.arena_mut().mk_fvar(1, tv0);
            let lhs = mk_arm_case(tp.arena_mut(), tv0, arm_tm, zf, zc);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, zc);
            let r = tp.ref_thm_concl(m.arm_case_continue, s);
            let rt = tp.inst_type(r, vec![(0, n)]);
            tp.inst_term(rt, vec![(0, pn_ty, f_inst_tm), (1, n, cont_br_tm)])
        };
        let aw_eq = prove_wb_snap_proj(tp, vh, C_SNAP_ACTIVE_WORKER, 0);
        let ap_eq = prove_wb_snap_proj(tp, vh, C_SNAP_ACTIVE_POLICY, 1);
        let cur_eq = prove_wb_snap_proj(tp, vh, C_SNAP_SEARCH_CURSOR, 3);
        let __sw_d3 = tp.app2_eq(sub_c, rf_eq, chk_eq);
        let __sw_d4 = prove_add_sub_cancel_sym(tp, vh, one);
        let ac_eq = tp.trans(__sw_d3, __sw_d4);
        let rd = tp.refl(d_tm);
        let er_sub0 = tp.app_many_eq(er_c, &[rd, aw_eq, ap_eq, cur_eq, ac_eq]);

        // Helper to unfold `EVAL_ROLLOUT wbDeployment w pol cur fuel`
        let ref_er_u = |tp: &mut TheoryProof<'_>, w_t: TermId, p_t: TermId, c_t: TermId, f_t: TermId| -> Step {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zw = tp.arena_mut().mk_fvar(1, w_ty);
            let zpol = tp.arena_mut().mk_fvar(2, pol_ty);
            let zcur = tp.arena_mut().mk_fvar(3, n);
            let zfuel = tp.arena_mut().mk_fvar(4, n);
            let er_d = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd]);
            let lhs = mk_c0(tp.arena_mut(), C_EVAL_ROLLOUT, &[zd, zw, zpol, zcur, zfuel]);
            let rhs = mk_eval_rollout_step_body(tp.arena_mut(), zd, er_d, zw, zpol, zcur, zfuel);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(ct.eval_rollout_unfold, s);
            tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, w_ty, w_t), (2, pol_ty, p_t), (3, n, c_t), (4, n, f_t)])
        };

        // Unfold evalRollout wbDeployment wbIncumbentWorker wbPendingBPolicy 0 vh
        let er_u1 = ref_er_u(tp, winc_tm, pbp_tm, nz, vh);
        let (_, _, er1_cond) = tp.arena().dest_eq(er_u1.concl).unwrap();
        let (e1f, frz1) = dest_app(tp.arena(), er1_cond).unwrap();
        let (_, mo1) = dest_app(tp.arena(), e1f).unwrap();
        // 0 < 1 = TRUE
        let cap1 = wb_pending_b_policy.prove_proj(tp, m, C_POLICY_SEARCH_BUDGET_CAP, 4);
        let __sw_d5 = tp.app2_eq(lt_c, r_z, cap1);
        let __sw_d6 = prove_nat_lt_eq(tp, na, 0, 1);
        let lt1 = tp.trans(__sw_d5, __sw_d6);
        let r_mo1 = tp.refl(mo1);
        let r_frz1 = tp.refl(frz1);
        let p_c1 = tp.app_many_eq(cond_c, &[lt1, r_mo1, r_frz1]);
        let ct_c1 = tp.cond_true_step(&l, n, mo1, frz1);

        // order[0]? = SOME 2
        let (_, lam_cand1) = dest_app(tp.arena(), mo1).unwrap();
        let ord1 = wb_pending_b_policy.prove_proj(tp, m, C_POLICY_ORDER, 1);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![n]);
        let __sw_d7 = tp.app2_eq(nth_c, ord1, r_z);
        let __sw_d8 = prove_list_nth(tp, na, n, &[k2], 0);
        let nth1 = tp.trans(__sw_d7, __sw_d8);
        let oc_n_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![n, n]);
        let r_lc1 = tp.refl(lam_cand1);
        let p_oc1 = tp.app_many_eq(oc_n_c, &[nth1, r_frz1, r_lc1]);
        let nn_ty = tp.arena_mut().ty_fun(n, n);
        let ocs1 = {
            let tv0 = tp.arena_mut().ty_var(0);
            let tv1 = tp.arena_mut().ty_var(1);
            let f01 = tp.arena_mut().ty_fun(tv0, tv1);
            let zx = tp.arena_mut().mk_fvar(0, tv0);
            let zn = tp.arena_mut().mk_fvar(1, tv1);
            let zs = tp.arena_mut().mk_fvar(2, f01);
            let sx = mk_some(tp.arena_mut(), tv0, zx);
            let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, sx, zn, zs);
            let rhs = tp.arena_mut().mk_app(zs, zx);
            let s = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
            let r = tp.ref_thm_concl(na.opt_case_some, s);
            let rt = tp.inst_type(r, vec![(0, n), (1, n)]);
            tp.inst_term(rt, vec![(0, n, k2), (1, n, frz1), (2, nn_ty, lam_cand1)])
        };
        let b_cand1 = tp.beta(lam_cand1, k2);
        let pref_a = tp.trans_chain(&[rv_u, s1, ct1, ac_c, er_sub0, er_u1, p_c1, ct_c1, p_oc1, ocs1, b_cand1]);
        let (_, _, ap1_cond) = tp.arena().dest_eq(pref_a.concl).unwrap();
        let (ap1f, _) = dest_app(tp.arena(), ap1_cond).unwrap();
        let (_, mc1) = dest_app(tp.arena(), ap1f).unwrap();

        // probeCost = max 1 15 = 15 <= 20 <= h
        let sc1 = wb_pending_b_policy.prove_proj(tp, m, C_POLICY_STEP_COST, 3);
        let max_c = tp.arena_mut().mk_const0(C_NAT_MAX);
        let r1 = tp.refl(one);
        let __sw_d9 = tp.app2_eq(max_c, r1, sc1);
        let __sw_d10 = prove_nat_max(tp, na, 1, 15);
        let probe_eq = tp.trans(__sw_d9, __sw_d10);
        let __sw_d11 = prove_nat_le(tp, na, 15, 20);
        let k15_le_h = ref_na_le_trans(tp, na, k15, k20, vh, __sw_d11, a_ge20);
        let rh = tp.refl(vh);
        let __sw_d12 = tp.app2_eq(le_c, probe_eq, rh);
        let __sw_d13 = eq_to_true_step(tp, &l, k15_le_h);
        let ple_t = tp.trans(__sw_d12, __sw_d13);
        let r_mc1 = tp.refl(mc1);
        let p_pr = tp.app_many_eq(cond_c, &[ple_t, r_mc1, r_frz1]);
        let ct_pr = tp.cond_true_step(&l, n, mc1, frz1);

        // catalog 2 = SOME wbPatchB
        let (mc1f, lam_q1) = dest_app(tp.arena(), mc1).unwrap();
        let (_, rec_none1) = dest_app(tp.arena(), mc1f).unwrap();
        let (_, cat_eq) = wb_deployment.prove_catalog(tp, m, 2);
        let oc_pat_c = tp.arena_mut().mk_const(C_OPT_CASE, vec![pat_ty, n]);
        let r_rn1 = tp.refl(rec_none1);
        let r_lq1 = tp.refl(lam_q1);
        let p_cat = tp.app_many_eq(oc_pat_c, &[cat_eq, r_rn1, r_lq1]);
        let ocs_q = {
            let tv0 = tp.arena_mut().ty_var(0);
            let tv1 = tp.arena_mut().ty_var(1);
            let f01 = tp.arena_mut().ty_fun(tv0, tv1);
            let zx = tp.arena_mut().mk_fvar(0, tv0);
            let zn = tp.arena_mut().mk_fvar(1, tv1);
            let zs = tp.arena_mut().mk_fvar(2, f01);
            let sx = mk_some(tp.arena_mut(), tv0, zx);
            let lhs = mk_opt_case(tp.arena_mut(), tv0, tv1, sx, zn, zs);
            let rhs = tp.arena_mut().mk_app(zs, zx);
            let s = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
            let r = tp.ref_thm_concl(na.opt_case_some, s);
            let rt = tp.inst_type(r, vec![(0, pat_ty), (1, n)]);
            tp.inst_term(rt, vec![(0, pat_ty, pb_tm), (1, n, rec_none1), (2, pn_ty, lam_q1)])
        };
        let b_q1 = tp.beta(lam_q1, pb_tm);
        let pref_b = tp.trans_chain(&[pref_a, p_pr, ct_pr, p_cat, ocs_q, b_q1]);
        let (_, _, achk1) = tp.arena().dest_eq(pref_b.concl).unwrap();
        let (achk1f, frz_rem1) = dest_app(tp.arena(), achk1).unwrap();
        let (_, asafe1) = dest_app(tp.arena(), achk1f).unwrap();

        // Helper: `sub_sub` + `a <= h - b` when `a + b <= 20 <= h`
        let prove_le_sub = |tp: &mut TheoryProof<'_>, a_v: u128, b_v: u128| -> Step {
            let a_t = mk_nat_numeral(tp.arena_mut(), a_v);
            let b_t = mk_nat_numeral(tp.arena_mut(), b_v);
            let ab_t = mk_nat_numeral(tp.arena_mut(), a_v + b_v);
            let __sw_d14 = prove_nat_le(tp, na, a_v + b_v, 20);
            let le_ab_h = ref_na_le_trans(tp, na, ab_t, k20, vh, __sw_d14, a_ge20);
            let le_u = {
                let bt = tp.arena().ty_bool();
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let v1 = tp.arena_mut().mk_fvar(1, n);
                let vd = tp.arena_mut().mk_fvar(2, n);
                let lhs = mk_nat_le(tp.arena_mut(), v0, v1);
                let a0d = mk_nat_add(tp.arena_mut(), v0, vd);
                let eq = tp.arena_mut().mk_eq_typed(n, a0d, v1);
                let rhs = mk_c_exists(tp.arena_mut(), 2, n, eq);
                let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
                let r = tp.ref_thm_concl(na.nat_le_unfold, s);
                tp.inst_term(r, vec![(0, n, ab_t), (1, n, vh)])
            };
            let ex = tp.eq_mp(le_u, le_ab_h);
            let vd = tp.arena_mut().mk_fvar(95, n);
            let abd = mk_nat_add(tp.arena_mut(), ab_t, vd);
            let h_eq = tp.arena_mut().mk_eq_typed(n, abd, vh);
            let a_eq = tp.assume(h_eq);
            // b + (a + d) = (a + b) + d = h => h - b = a + d => a <= h - b
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let sum_ba = prove_nat_add(tp, na, b_v, a_v);
            let r_d = tp.refl(vd);
            let t1 = tp.app2_eq(add_c, sum_ba, r_d);
            let t2 = ref_na_add_assoc(tp, na, b_t, a_t, vd);
            let st2 = tp.sym(t2);
            let eq_ba = tp.trans_chain(&[st2, t1, a_eq]);
            let ad = mk_nat_add(tp.arena_mut(), a_t, vd);
            let sac = {
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let v1 = tp.arena_mut().mk_fvar(1, n);
                let v2 = tp.arena_mut().mk_fvar(2, n);
                let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
                let hyp = tp.arena_mut().mk_eq_typed(n, a01, v2);
                let s20 = mk_nat_sub(tp.arena_mut(), v2, v0);
                let concl = tp.arena_mut().mk_eq_typed(n, s20, v1);
                let s = mk_c_imp(tp.arena_mut(), hyp, concl);
                let r = tp.ref_thm_concl(na.nat_sub_add_cancel, s);
                let inst = tp.inst_term(r, vec![(0, n, b_t), (1, n, ad), (2, n, vh)]);
                tp.mp(&l, inst, eq_ba)
            }; // h - b = a + d
            let s_sac = tp.sym(sac);
            let hb = mk_nat_sub(tp.arena_mut(), vh, b_t);
            let le_res = {
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let v1 = tp.arena_mut().mk_fvar(1, n);
                let v2 = tp.arena_mut().mk_fvar(2, n);
                let a02 = mk_nat_add(tp.arena_mut(), v0, v2);
                let hyp = tp.arena_mut().mk_eq_typed(n, a02, v1);
                let le = mk_nat_le(tp.arena_mut(), v0, v1);
                let s = mk_c_imp(tp.arena_mut(), hyp, le);
                let r = tp.ref_thm_concl(na.nat_le_from_add, s);
                let inst = tp.inst_term(r, vec![(0, n, a_t), (1, n, hb), (2, n, vd)]);
                tp.mp(&l, inst, s_sac)
            };
            tp.exists_elim(&l, ex, 95, n, le_res)
        };

        // rem1 = h - 15, chkCost = 1 <= h - 15
        let rem1_eq = tp.app2_eq(sub_c, rh, probe_eq); // h - probeCost = h - 15
        let one_le_rem1 = prove_le_sub(tp, 1, 15);
        let __sw_d15 = tp.app2_eq(le_c, chk_eq, rem1_eq);
        let __sw_d16 = eq_to_true_step(tp, &l, one_le_rem1);
        let cle_r1 = tp.trans(__sw_d15, __sw_d16);
        let r_as1 = tp.refl(asafe1);
        let r_fr1 = tp.refl(frz_rem1);
        let p_chk = tp.app_many_eq(cond_c, &[cle_r1, r_as1, r_fr1]);
        let ct_chk = tp.cond_true_step(&l, n, asafe1, frz_rem1);

        // rem2 = (h - 15) - 1 = h - 16
        let ref_sub_sub = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId, z: TermId| -> Step {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let v2 = tp.arena_mut().mk_fvar(2, n);
            let s01 = mk_nat_sub(tp.arena_mut(), v0, v1);
            let lhs = mk_nat_sub(tp.arena_mut(), s01, v2);
            let a12 = mk_nat_add(tp.arena_mut(), v1, v2);
            let rhs = mk_nat_sub(tp.arena_mut(), v0, a12);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_sub_sub, s);
            tp.inst_term(r, vec![(0, n, x), (1, n, y), (2, n, z)])
        };
        let r2_1 = tp.app2_eq(sub_c, rem1_eq, chk_eq);
        let r2_2 = ref_sub_sub(tp, vh, k15, one);
        let __sw_d17 = prove_nat_add(tp, na, 15, 1);
        let r2_3 = tp.app2_eq(sub_c, rh, __sw_d17);
        let rem2_eq = tp.trans_chain(&[r2_1, r2_2, r2_3]); // rem2 = h - 16
        let h_sub_16 = mk_nat_sub(tp.arena_mut(), vh, k16);

        // safePatchBool wbDeployment wbIncumbentWorker wbPatchB = TRUE, appCost = 4 <= h - 16
        let (_, safe_eq) = prove_conc_safe_patch_bool(tp, m, &wb_deployment, &wb_incumbent_worker, &wb_patch_b);
        let app_eq = wb_patch_b.prove_apply_cost(tp, m); // = 4
        let k4_le_r2 = prove_le_sub(tp, 4, 16);
        let __sw_d18 = tp.app2_eq(le_c, app_eq, rem2_eq);
        let __sw_d19 = eq_to_true_step(tp, &l, k4_le_r2);
        let ale_t = tp.trans(__sw_d18, __sw_d19);
        let and_c = tp.arena_mut().mk_const0(C_AND);
        let __sw_d20 = tp.app2_eq(and_c, safe_eq, ale_t);
        let __sw_d21 = prove_bool_and(tp, na, true, true);
        let can_t = tp.trans(__sw_d20, __sw_d21);
        let (as1f, cont_val_tm) = dest_app(tp.arena(), asafe1).unwrap();
        let (_, best_val_tm) = dest_app(tp.arena(), as1f).unwrap();
        let r_bv = tp.refl(best_val_tm);
        let r_cv = tp.refl(cont_val_tm);
        let p_safe = tp.app_many_eq(cond_c, &[can_t, r_bv, r_cv]);
        let ct_safe = tp.cond_true_step(&l, n, best_val_tm, cont_val_tm);

        // Evaluate contVal = evalRollout ... 1 (h - 16) = (h - 16) / 10 (since 1 < 1 is FALSE)
        let ncur_eq = prove_nat_add(tp, na, 0, 1);
        let r_wi = tp.refl(winc_tm);
        let r_pbp = tp.refl(pbp_tm);
        let cont_sub = tp.app_many_eq(er_c, &[rd, r_wi, r_pbp, ncur_eq, rem2_eq]);
        let er_u_c = ref_er_u(tp, winc_tm, pbp_tm, one, h_sub_16);
        let (_, _, euc_cond) = tp.arena().dest_eq(er_u_c.concl).unwrap();
        let (eucf, frz_c) = dest_app(tp.arena(), euc_cond).unwrap();
        let (_, mo_c) = dest_app(tp.arena(), eucf).unwrap();
        let __sw_d22 = tp.app2_eq(lt_c, r1, cap1);
        let __sw_d23 = prove_nat_lt_eq(tp, na, 1, 1);
        let clt_c = tp.trans(__sw_d22, __sw_d23);
        let r_moc = tp.refl(mo_c);
        let r_frzc = tp.refl(frz_c);
        let p_ec = tp.app_many_eq(cond_c, &[clt_c, r_moc, r_frzc]);
        let cf_ec = tp.cond_false_step(&l, n, mo_c, frz_c);
        let fj_c = prove_wb_frozen_sym(tp, &wb_incumbent_worker, h_sub_16);
        let cont_eq = tp.trans_chain(&[cont_sub, er_u_c, p_ec, cf_ec, fj_c]); // contVal = (h - 16) / 10

        // Evaluate instVal = evalRollout wbDeployment wbWorkerB wbHaltPolicy 0 (h - 20) = (h - 20) / 4
        let aps_c = tp.arena_mut().mk_const0(C_APPLY_PATCH_STATE);
        let r_pb = tp.refl(pb_tm);
        let aps_sub = tp.app_many_eq(aps_c, &[r_wi, r_pbp, ncur_eq, r_pb]);
        let (_, _, _, aps_red) = prove_conc_apply_patch_state(tp, m, &wb_incumbent_worker, &wb_pending_b_policy, 1, &wb_patch_b);
        let st_eq = tp.trans(aps_sub, aps_red);
        let pn_pair = mk_pair(tp.arena_mut(), pol_ty, n, hp_tm, nz);
        let fst_w_c = tp.arena_mut().mk_const(C_FST, vec![w_ty, pol_n]);
        let snd_w_c = tp.arena_mut().mk_const(C_SND, vec![w_ty, pol_n]);
        let __sw_d24 = tp.app_eq(fst_w_c, st_eq);
        let __sw_d25 = tp.fst_pair_step(&l, w_ty, pol_n, wb_tm, pn_pair);
        let st_w_eq = tp.trans(__sw_d24, __sw_d25);
        let __sw_d26 = tp.app_eq(snd_w_c, st_eq);
        let __sw_d27 = tp.snd_pair_step(&l, w_ty, pol_n, wb_tm, pn_pair);
        let st_pn_eq = tp.trans(__sw_d26, __sw_d27);
        let fst_p_c = tp.arena_mut().mk_const(C_FST, vec![pol_ty, n]);
        let snd_p_c = tp.arena_mut().mk_const(C_SND, vec![pol_ty, n]);
        let __sw_d28 = tp.app_eq(fst_p_c, st_pn_eq);
        let __sw_d29 = tp.fst_pair_step(&l, pol_ty, n, hp_tm, nz);
        let st_pol_eq = tp.trans(__sw_d28, __sw_d29);
        let __sw_d30 = tp.app_eq(snd_p_c, st_pn_eq);
        let __sw_d31 = tp.snd_pair_step(&l, pol_ty, n, hp_tm, nz);
        let st_cur_eq = tp.trans(__sw_d30, __sw_d31);

        let r3_1 = tp.app2_eq(sub_c, rem2_eq, app_eq);
        let r3_2 = ref_sub_sub(tp, vh, k16, k4);
        let __sw_d32 = prove_nat_add(tp, na, 16, 4);
        let r3_3 = tp.app2_eq(sub_c, rh, __sw_d32);
        let rem3_eq = tp.trans_chain(&[r3_1, r3_2, r3_3]); // = h - 20
        let h_sub_20 = mk_nat_sub(tp.arena_mut(), vh, k20);

        let inst_sub = tp.app_many_eq(er_c, &[rd, st_w_eq, st_pol_eq, st_cur_eq, rem3_eq]);
        let er_u_i = ref_er_u(tp, wb_tm, hp_tm, nz, h_sub_20);
        let (_, _, eui_cond) = tp.arena().dest_eq(er_u_i.concl).unwrap();
        let (euif, frz_i) = dest_app(tp.arena(), eui_cond).unwrap();
        let (_, mo_i) = dest_app(tp.arena(), euif).unwrap();
        let cap_hp = wb_halt_policy.prove_proj(tp, m, C_POLICY_SEARCH_BUDGET_CAP, 4);
        let __sw_d33 = tp.app2_eq(lt_c, r_z, cap_hp);
        let __sw_d34 = prove_nat_lt_eq(tp, na, 0, 0);
        let clt_i = tp.trans(__sw_d33, __sw_d34);
        let r_moi = tp.refl(mo_i);
        let r_frzi = tp.refl(frz_i);
        let p_ei = tp.app_many_eq(cond_c, &[clt_i, r_moi, r_frzi]);
        let cf_ei = tp.cond_false_step(&l, n, mo_i, frz_i);
        let fj_i = prove_wb_frozen_sym(tp, &wb_worker_b, h_sub_20);
        let inst_eq = tp.trans_chain(&[inst_sub, er_u_i, p_ei, cf_ei, fj_i]); // instVal = (h - 20) / 4

        let gt_eq = tp.app2_eq(lt_c, cont_eq, inst_eq);
        let final_cond = tp.app_many_eq(cond_c, &[gt_eq, inst_eq, cont_eq]);
        let full = tp.trans_chain(&[pref_b, p_chk, ct_chk, p_safe, ct_safe, final_cond]);
        tp.disch(&l, h_ge_20, full)
    })?;

    // ---- 4. Lean Theorem #14: `wrong_baseline_for_all_horizon` ----
    let wrong_baseline_for_all_horizon = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let n = ty_nat(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let vh = tp.arena_mut().mk_fvar(0, n);
        let vcert = tp.arena_mut().mk_fvar(1, cert_ty);
        let k60 = mk_nat_numeral(tp.arena_mut(), 60);
        let k20 = mk_nat_numeral(tp.arena_mut(), 20);
        let k16 = mk_nat_numeral(tp.arena_mut(), 16);
        let k10 = mk_nat_numeral(tp.arena_mut(), 10);
        let k6 = mk_nat_numeral(tp.arena_mut(), 6);
        let k4 = mk_nat_numeral(tp.arena_mut(), 4);
        let h_ge_60 = mk_nat_le(tp.arena_mut(), k60, vh);
        let a_ge60 = tp.assume(h_ge_60);

        let d_tm = tp.arena_mut().mk_const0(C_WB_DEPLOYMENT);
        let winc_tm = tp.arena_mut().mk_const0(C_WB_INCUMBENT_WORKER);
        let pa_tm = tp.arena_mut().mk_const0(C_WB_PATCH_A);
        let snap_h = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[vh]);
        let arm_a = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[pa_tm]);
        let arm_c = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let rv_a = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[d_tm, snap_h, arm_a]);
        let rv_c = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[d_tm, snap_h, arm_c]);

        // h_a: rv_a = (h - 10) / 6
        let h_a = {
            let z = tp.arena_mut().mk_fvar(0, n);
            let sz = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[z]);
            let lhs = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[d_tm, sz, arm_a]);
            let __sw_d35 = mk_nat_sub(tp.arena_mut(), z, k10);
            let rhs = mk_nat_div(tp.arena_mut(), __sw_d35, k6);
            let hyp = mk_nat_le(tp.arena_mut(), k10, z);
            let eq = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let s = mk_c_imp(tp.arena_mut(), hyp, eq);
            let r = tp.ref_thm_concl(wb_install_a_value, s);
            let inst = tp.inst_term(r, vec![(0, n, vh)]);
            let __sw_d36 = prove_nat_le(tp, na, 10, 60);
            let h10 = ref_na_le_trans(tp, na, k10, k60, vh, __sw_d36, a_ge60);
            tp.mp(&l, inst, h10)
        };
        // h_c: rv_c = COND (q_c < q_b) q_b q_c
        let h_c = {
            let z = tp.arena_mut().mk_fvar(0, n);
            let sz = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[z]);
            let lhs = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[d_tm, sz, arm_c]);
            let __sw_d37 = mk_nat_sub(tp.arena_mut(), z, k20);
            let qb = mk_nat_div(tp.arena_mut(), __sw_d37, k4);
            let __sw_d38 = mk_nat_sub(tp.arena_mut(), z, k16);
            let qc = mk_nat_div(tp.arena_mut(), __sw_d38, k10);
            let gt = mk_nat_lt(tp.arena_mut(), qc, qb);
            let rhs = mk_c_cond(tp.arena_mut(), n, gt, qb, qc);
            let hyp = mk_nat_le(tp.arena_mut(), k20, z);
            let eq = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let s = mk_c_imp(tp.arena_mut(), hyp, eq);
            let r = tp.ref_thm_concl(wb_continue_value, s);
            let inst = tp.inst_term(r, vec![(0, n, vh)]);
            let __sw_d39 = prove_nat_le(tp, na, 20, 60);
            let h20 = ref_na_le_trans(tp, na, k20, k60, vh, __sw_d39, a_ge60);
            tp.mp(&l, inst, h20)
        };
        let h_frz = prove_wb_frozen_sym(tp, &wb_incumbent_worker, vh); // frozenJobs = h / 10

        let h_lt1 = prove_div_lt_of_horizon(tp, na, vh, 0, 10, 10, 6, 60, 4, a_ge60); // h/10 < (h-10)/6
        let h_lt2 = prove_div_lt_of_horizon(tp, na, vh, 10, 6, 20, 4, 60, 7, a_ge60); // (h-10)/6 < (h-20)/4

        // Prove `qb <= COND (qc < qb) qb qc` via bool_cases on `qc < qb`
        let __sw_d40 = mk_nat_sub(tp.arena_mut(), vh, k20);
        let qb = mk_nat_div(tp.arena_mut(), __sw_d40, k4);
        let __sw_d41 = mk_nat_sub(tp.arena_mut(), vh, k16);
        let qc = mk_nat_div(tp.arena_mut(), __sw_d41, k10);
        let gt_tm = mk_nat_lt(tp.arena_mut(), qc, qb);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![n]);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let ct_t = mk_c_true(tp.arena_mut());
        let cf_t = mk_c_false(tp.arena_mut());
        let qb_le_max = {
            let vb = tp.arena_mut().mk_fvar(0, b);
            let e1 = tp.arena_mut().mk_eq_typed(b, vb, ct_t);
            let e2 = tp.arena_mut().mk_eq_typed(b, vb, cf_t);
            let s = mk_c_or(tp.arena_mut(), e1, e2);
            let r = tp.ref_thm_concl(l.bool_cases, s);
            let bc = tp.inst_term(r, vec![(0, b, gt_tm)]);
            let r_qb = tp.refl(qb);
            let r_qc = tp.refl(qc);
            let ht = tp.arena_mut().mk_eq_typed(b, gt_tm, ct_t);
            let c1 = {
                let at = tp.assume(ht);
                let __sw_d42 = tp.app_many_eq(cond_c, &[at, r_qb, r_qc]);
                let __sw_d43 = tp.cond_true_step(&l, n, qb, qc);
                let ceq = tp.trans(__sw_d42, __sw_d43);
                let le_eq = tp.app2_eq(le_c, r_qb, ceq);
                let __sw_d44 = ref_na_le_refl(tp, na, qb);
                let th = tp.eq_mp_rev(le_eq, __sw_d44);
                tp.disch(&l, ht, th)
            };
            let hf = tp.arena_mut().mk_eq_typed(b, gt_tm, cf_t);
            let c2 = {
                let af = tp.assume(hf);
                let __sw_d45 = tp.app_many_eq(cond_c, &[af, r_qb, r_qc]);
                let __sw_d46 = tp.cond_false_step(&l, n, qb, qc);
                let ceq = tp.trans(__sw_d45, __sw_d46);
                let le_eq = tp.app2_eq(le_c, r_qb, ceq);
                // ¬(qc < qb) => qb <= qc!
                let not_gt = {
                    let agt = tp.assume(gt_tm);
                    let th_f = tp.eq_mp(af, agt);
                    tp.not_intro(&l, gt_tm, th_f)
                };
                // Double negation / bool_cases on qb <= qc: if ¬(qb <= qc), then qc < qb, contradiction!
                let le_qb_qc = {
                    let le_tm = mk_nat_le(tp.arena_mut(), qb, qc);
                    let vb2 = tp.arena_mut().mk_fvar(0, b);
                    let e1b = tp.arena_mut().mk_eq_typed(b, vb2, ct_t);
                    let e2b = tp.arena_mut().mk_eq_typed(b, vb2, cf_t);
                    let sb = mk_c_or(tp.arena_mut(), e1b, e2b);
                    let rb = tp.ref_thm_concl(l.bool_cases, sb);
                    let bcb = tp.inst_term(rb, vec![(0, b, le_tm)]);
                    let hlt_t = tp.arena_mut().mk_eq_typed(b, le_tm, ct_t);
                    let ct_b = {
                        let a_t = tp.assume(hlt_t);
                        let tr = tp.truth(&l);
                        let th = tp.eq_mp_rev(a_t, tr);
                        tp.disch(&l, hlt_t, th)
                    };
                    let hlt_f = tp.arena_mut().mk_eq_typed(b, le_tm, cf_t);
                    let cf_b = {
                        let a_f = tp.assume(hlt_f);
                        let a_le = tp.assume(le_tm);
                        let __sw_d47 = tp.eq_mp(a_f, a_le);
                        let not_le = tp.not_intro(&l, le_tm, __sw_d47);
                        let iff = ref_na_not_le_iff_lt(tp, na, qb, qc);
                        let gt_th = tp.eq_mp(iff, not_le);
                        let th_f = tp.not_elim(&l, not_gt, gt_th);
                        let th = tp.false_elim(&l, th_f, le_tm);
                        tp.disch(&l, hlt_f, th)
                    };
                    tp.or_elim(&l, bcb, ct_b, cf_b)
                };
                let th = tp.eq_mp_rev(le_eq, le_qb_qc);
                tp.disch(&l, hf, th)
            };
            tp.or_elim(&l, bc, c1, c2)
        };

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        // 1. frozenJobs < rv_a
        let g1_eq = tp.app2_eq(lt_c, h_frz, h_a);
        let g1 = tp.eq_mp_rev(g1_eq, h_lt1);

        // 2. rv_a < rv_c
        let __sw_d48 = mk_nat_sub(tp.arena_mut(), vh, k10);
        let qa = mk_nat_div(tp.arena_mut(), __sw_d48, k6);
        let max_tm = mk_c_cond(tp.arena_mut(), n, gt_tm, qb, qc);
        let qa_lt_max = ref_na_lt_le_trans(tp, na, qa, qb, max_tm, h_lt2, qb_le_max);
        let g2_eq = tp.app2_eq(lt_c, h_a, h_c);
        let g2 = tp.eq_mp_rev(g2_eq, qa_lt_max);

        // 3. checkSwitch wbDeployment (wbSnapshot h) wbPatchA cert = REJECT
        let g3 = {
            // rv_a < rv_c => rv_a <= rv_c
            let lt_u = {
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let v1 = tp.arena_mut().mk_fvar(1, n);
                let sv0 = mk_nat_suc(tp.arena_mut(), v0);
                let lhs = mk_nat_lt(tp.arena_mut(), v0, v1);
                let rhs = mk_nat_le(tp.arena_mut(), sv0, v1);
                let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
                let r = tp.ref_thm_concl(na.nat_lt_unfold, s);
                tp.inst_term(r, vec![(0, n, rv_a), (1, n, rv_c)])
            };
            let sra_le_rc = tp.eq_mp(lt_u, g2);
            let __sw_d49 = ref_na_le_refl(tp, na, rv_a);
            let ra_le_sra = ref_na_le_suc_r(tp, na, rv_a, rv_a, __sw_d49);
            let sra = mk_nat_suc(tp.arena_mut(), rv_a);
            let ra_le_rc = ref_na_le_trans(tp, na, rv_a, sra, rv_c, ra_le_sra, sra_le_rc);
            let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zs = tp.arena_mut().mk_fvar(1, snap_ty);
            let zp = tp.arena_mut().mk_fvar(2, pat_ty);
            let zc = tp.arena_mut().mk_fvar(3, cert_ty);
            let ai = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[zp]);
            let rvi = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, ai]);
            let rvc = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, arm_c]);
            let hyp = mk_nat_le(tp.arena_mut(), rvi, rvc);
            let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
            let concl = tp.arena_mut().mk_eq_typed(dec_ty, cs, rej);
            let s = mk_c_imp(tp.arena_mut(), hyp, concl);
            let r = tp.ref_thm_concl(ct.check_switch_reject_tie_or_worse, s);
            let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, snap_h), (2, pat_ty, pa_tm), (3, cert_ty, vcert)]);
            tp.mp(&l, inst, ra_le_rc)
        };
        let _ = winc_tm;
        let c23 = tp.conj(&l, g2, g3);
        let c123 = tp.conj(&l, g1, c23);
        tp.disch(&l, h_ge_60, c123)
    })?;

    // ---- 5. Lean Theorem #15: `wrong_baseline_counterexample` ----
    let wrong_baseline_counterexample = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let n = ty_nat(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let vcert = tp.arena_mut().mk_fvar(0, cert_ty);
        let k100 = mk_nat_numeral(tp.arena_mut(), 100);
        let k60 = mk_nat_numeral(tp.arena_mut(), 60);
        let d_tm = tp.arena_mut().mk_const0(C_WB_DEPLOYMENT);
        let winc_tm = tp.arena_mut().mk_const0(C_WB_INCUMBENT_WORKER);
        let pa_tm = tp.arena_mut().mk_const0(C_WB_PATCH_A);
        let snap100 = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[k100]);
        let arm_a = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[pa_tm]);
        let arm_c = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);

        let (fv, h_f) = prove_conc_frozen_jobs(tp, m, &wb_deployment, &wb_incumbent_worker, 100);
        assert_eq!(fv, 10);
        let aw_eq = prove_wb_snap_proj(tp, k100, C_SNAP_ACTIVE_WORKER, 0);
        let ap_eq = prove_wb_snap_proj(tp, k100, C_SNAP_ACTIVE_POLICY, 1);
        let cur_eq = prove_wb_snap_proj(tp, k100, C_SNAP_SEARCH_CURSOR, 3);
        let __sw_d50 = prove_wb_snap_proj(tp, k100, C_SNAP_REMAINING_FUEL, 5);
        let __sw_d51 = prove_nat_add(tp, na, 100, 1);
        let rf_eq = tp.trans(__sw_d50, __sw_d51);
        let (av, h_a) = prove_conc_rollout_value(tp, &ct, &wb_deployment, snap100, &wb_incumbent_worker, &wb_pending_b_policy, 0, 101, aw_eq, ap_eq, cur_eq, rf_eq, Some(&wb_patch_a));
        assert_eq!(av, 15);
        let (cv, h_c) = prove_conc_rollout_value(tp, &ct, &wb_deployment, snap100, &wb_incumbent_worker, &wb_pending_b_policy, 0, 101, aw_eq, ap_eq, cur_eq, rf_eq, None);
        assert_eq!(cv, 20);

        // Extract checkSwitch = REJECT from wrong_baseline_for_all_horizon at h=100
        let h_rej = {
            let zh = tp.arena_mut().mk_fvar(0, n);
            let zc = tp.arena_mut().mk_fvar(1, cert_ty);
            let sz = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[zh]);
            let frz = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[d_tm, winc_tm, zh]);
            let rva = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[d_tm, sz, arm_a]);
            let rvc = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[d_tm, sz, arm_c]);
            let g1 = mk_nat_lt(tp.arena_mut(), frz, rva);
            let g2 = mk_nat_lt(tp.arena_mut(), rva, rvc);
            let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[d_tm, sz, pa_tm, zc]);
            let g3 = tp.arena_mut().mk_eq_typed(dec_ty, cs, rej);
            let c23 = mk_c_and(tp.arena_mut(), g2, g3);
            let c123 = mk_c_and(tp.arena_mut(), g1, c23);
            let hyp = mk_nat_le(tp.arena_mut(), k60, zh);
            let s = mk_c_imp(tp.arena_mut(), hyp, c123);
            let r = tp.ref_thm_concl(wrong_baseline_for_all_horizon, s);
            let inst = tp.inst_term(r, vec![(0, n, k100), (1, cert_ty, vcert)]);
            let __sw_d52 = prove_nat_le(tp, na, 60, 100);
            let th = tp.mp(&l, inst, __sw_d52);
            let th23 = tp.conj_r(&l, th);
            tp.conj_r(&l, th23)
        };

        // ¬Authorize wbDeployment (wbSnapshot 100) wbPatchA
        let h_not_auth = {
            let dep_ty = ty_deployment(tp.arena_mut());
            let snap_ty = ty_snapshot(tp.arena_mut());
            let pat_ty = ty_patch(tp.arena_mut());
            let auth = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[d_tm, snap100, pa_tm]);
            let a_auth = tp.assume(auth);
            let au = {
                let zd = tp.arena_mut().mk_fvar(0, dep_ty);
                let zs = tp.arena_mut().mk_fvar(1, snap_ty);
                let zp = tp.arena_mut().mk_fvar(2, pat_ty);
                let lhs = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[zd, zs, zp]);
                let smb = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[zd, zs, zp]);
                let ai = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[zp]);
                let rvi = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, ai]);
                let rvc = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, arm_c]);
                let gt = mk_nat_lt(tp.arena_mut(), rvc, rvi);
                let rhs = mk_c_and(tp.arena_mut(), smb, gt);
                let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
                let r = tp.ref_thm_concl(m.authorize_unfold, s);
                tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, snap100), (2, pat_ty, pa_tm)])
            };
            let both = tp.eq_mp(au, a_auth);
            let th_gt = tp.conj_r(&l, both); // 20 < 15
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let e_lt = tp.app2_eq(lt_c, h_c, h_a);
            let lt_20_15 = tp.eq_mp(e_lt, th_gt);
            let f_lt = prove_nat_lt_eq(tp, na, 20, 15);
            let th_f = tp.eq_mp(f_lt, lt_20_15);
            tp.not_intro(&l, auth, th_f)
        };
        let c45 = tp.conj(&l, h_rej, h_not_auth);
        let c345 = tp.conj(&l, h_c, c45);
        let c2345 = tp.conj(&l, h_a, c345);
        tp.conj(&l, h_f, c2345)
    })?;

    // ---- 6. Lean Theorem #16: `wrong_baseline_tie_rejected` ----
    let wrong_baseline_tie_rejected = admit_thm_gs(core, |tp| {
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let vcert = tp.arena_mut().mk_fvar(0, cert_ty);
        let k40 = mk_nat_numeral(tp.arena_mut(), 40);
        let d_tm = tp.arena_mut().mk_const0(C_WB_DEPLOYMENT);
        let pa_tm = tp.arena_mut().mk_const0(C_WB_PATCH_A);
        let snap40 = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[k40]);
        let arm_c = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);

        let aw_eq = prove_wb_snap_proj(tp, k40, C_SNAP_ACTIVE_WORKER, 0);
        let ap_eq = prove_wb_snap_proj(tp, k40, C_SNAP_ACTIVE_POLICY, 1);
        let cur_eq = prove_wb_snap_proj(tp, k40, C_SNAP_SEARCH_CURSOR, 3);
        let __sw_d53 = prove_wb_snap_proj(tp, k40, C_SNAP_REMAINING_FUEL, 5);
        let __sw_d54 = prove_nat_add(tp, na, 40, 1);
        let rf_eq = tp.trans(__sw_d53, __sw_d54);
        let (av, h_a) = prove_conc_rollout_value(tp, &ct, &wb_deployment, snap40, &wb_incumbent_worker, &wb_pending_b_policy, 0, 41, aw_eq, ap_eq, cur_eq, rf_eq, Some(&wb_patch_a));
        assert_eq!(av, 5);
        let (cv, h_c) = prove_conc_rollout_value(tp, &ct, &wb_deployment, snap40, &wb_incumbent_worker, &wb_pending_b_policy, 0, 41, aw_eq, ap_eq, cur_eq, rf_eq, None);
        assert_eq!(cv, 5);

        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let le_5_5 = prove_nat_le(tp, na, 5, 5);
        let le_eq = tp.app2_eq(le_c, h_a, h_c);
        let rv_le = tp.eq_mp_rev(le_eq, le_5_5);
        let h_rej = {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zs = tp.arena_mut().mk_fvar(1, snap_ty);
            let zp = tp.arena_mut().mk_fvar(2, pat_ty);
            let zc = tp.arena_mut().mk_fvar(3, cert_ty);
            let ai = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[zp]);
            let rvi = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, ai]);
            let rvc = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[zd, zs, arm_c]);
            let hyp = mk_nat_le(tp.arena_mut(), rvi, rvc);
            let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
            let concl = tp.arena_mut().mk_eq_typed(dec_ty, cs, rej);
            let s = mk_c_imp(tp.arena_mut(), hyp, concl);
            let r = tp.ref_thm_concl(ct.check_switch_reject_tie_or_worse, s);
            let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, snap40), (2, pat_ty, pa_tm), (3, cert_ty, vcert)]);
            tp.mp(&l, inst, rv_le)
        };
        let c23 = tp.conj(&l, h_c, h_rej);
        tp.conj(&l, h_a, c23)
    })?;

    // Helper: prove projections of `mkSwitchCert d s p mig lb ub`
    let prove_mk_cert_proj = |tp: &mut TheoryProof<'_>,
                              d_tm: TermId,
                              s_tm: TermId,
                              p_tm: TermId,
                              mig_tm: TermId,
                              lb_tm: TermId,
                              ub_tm: TermId,
                              field_id: u32,
                              idx: usize|
     -> Step {
        let b = tp.arena().ty_bool();
        let n = ty_nat(tp.arena_mut());
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let u = {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zs = tp.arena_mut().mk_fvar(1, snap_ty);
            let zp = tp.arena_mut().mk_fvar(2, pat_ty);
            let zm = tp.arena_mut().mk_fvar(3, b);
            let zlb = tp.arena_mut().mk_fvar(4, n);
            let zub = tp.arena_mut().mk_fvar(5, n);
            let sid = mk_c0(tp.arena_mut(), C_SNAPSHOT_ID, &[zs]);
            let cur = mk_c0(tp.arena_mut(), C_SNAP_SEARCH_CURSOR, &[zs]);
            let hor = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[zs]);
            let ph = mk_c0(tp.arena_mut(), C_PATCH_HASH, &[zp]);
            let dig = mk_c0(tp.arena_mut(), C_COMPUTE_CERT_DIGEST, &[zd, zs, zp, zm, zlb, zub]);
            let rhs = mk_c0(tp.arena_mut(), C_MK_SWITCH_CERT, &[sid, cur, hor, ph, zm, zlb, zub, dig]);
            let lhs = mk_c0(tp.arena_mut(), C_MK_SWITCH_CERT_FN, &[zd, zs, zp, zm, zlb, zub]);
            let s = tp.arena_mut().mk_eq_typed(cert_ty, lhs, rhs);
            let r = tp.ref_thm_concl(m.mk_switch_cert_fn_unfold, s);
            tp.inst_term(
                r,
                vec![
                    (0, dep_ty, d_tm),
                    (1, snap_ty, s_tm),
                    (2, pat_ty, p_tm),
                    (3, b, mig_tm),
                    (4, n, lb_tm),
                    (5, n, ub_tm),
                ],
            )
        };
        let fc = tp.arena_mut().mk_const0(field_id);
        let t1 = tp.app_eq(fc, u);
        let ftys = ty_cert_fields(tp.arena_mut());
        let sid = mk_c0(tp.arena_mut(), C_SNAPSHOT_ID, &[s_tm]);
        let cur = mk_c0(tp.arena_mut(), C_SNAP_SEARCH_CURSOR, &[s_tm]);
        let hor = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[s_tm]);
        let ph = mk_c0(tp.arena_mut(), C_PATCH_HASH, &[p_tm]);
        let dig = mk_c0(tp.arena_mut(), C_COMPUTE_CERT_DIGEST, &[d_tm, s_tm, p_tm, mig_tm, lb_tm, ub_tm]);
        let t2 = ref_rec_proj(
            tp,
            &m.cert,
            C_MK_SWITCH_CERT,
            field_id,
            idx,
            &ftys,
            &[sid, cur, hor, ph, mig_tm, lb_tm, ub_tm, dig],
        );
        tp.trans(t1, t2)
    };

    let prove_sm_valid_cert_proj = |tp: &mut TheoryProof<'_>, field_id: u32, idx: usize| -> Step {
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let c_tm = tp.arena_mut().mk_const0(C_SM_VALID_CERT);
        let rhs = mk_sm_cert_rhs(tp.arena_mut());
        let s = tp.arena_mut().mk_eq_typed(cert_ty, c_tm, rhs);
        let def_th = tp.ref_thm_concl(sm_valid_cert_def, s);
        let fc = tp.arena_mut().mk_const0(field_id);
        let t1 = tp.app_eq(fc, def_th);
        let d_tm = tp.arena_mut().mk_const0(C_SM_DEPLOYMENT);
        let s_tm = tp.arena_mut().mk_const0(C_SM_SNAPSHOT);
        let p_tm = tp.arena_mut().mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let ct_t = mk_c_true(tp.arena_mut());
        let lb = mk_nat_numeral(tp.arena_mut(), 38);
        let ub = mk_nat_numeral(tp.arena_mut(), 24);
        let t2 = prove_mk_cert_proj(tp, d_tm, s_tm, p_tm, ct_t, lb, ub, field_id, idx);
        tp.trans(t1, t2)
    };

    // ---- 7. Lean Theorem #17: `positive_self_modification_accepted` ----
    let positive_self_modification_accepted = admit_thm_gs(core, |tp| {
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(C_SM_DEPLOYMENT);
        let s_tm = tp.arena_mut().mk_const0(C_SM_SNAPSHOT);
        let p_tm = tp.arena_mut().mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let vc_tm = tp.arena_mut().mk_const0(C_SM_VALID_CERT);
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);

        let aw_eq = prove_sm_snap_proj(tp, C_SNAP_ACTIVE_WORKER, 0);
        let ap_eq = prove_sm_snap_proj(tp, C_SNAP_ACTIVE_POLICY, 1);
        let cur_eq = prove_sm_snap_proj(tp, C_SNAP_SEARCH_CURSOR, 3);
        let rf_eq = prove_sm_snap_proj(tp, C_SNAP_REMAINING_FUEL, 5);
        let (iv, h_inst) = prove_conc_rollout_value(tp, &ct, &sm_deployment, s_tm, &sm_base_worker, &sm_flat_levin_policy, 0, 101, aw_eq, ap_eq, cur_eq, rf_eq, Some(&sm_self_upgrade_patch));
        assert_eq!(iv, 38);
        let (cv, h_cont) = prove_conc_rollout_value(tp, &ct, &sm_deployment, s_tm, &sm_base_worker, &sm_flat_levin_policy, 0, 101, aw_eq, ap_eq, cur_eq, rf_eq, None);
        assert_eq!(cv, 24);

        // Prove all 7 conjuncts of `checkSwitch` hold!
        let (cs_u, _all_ok, _parts) = ref_check_switch_unfold(tp, m, d_tm, s_tm, p_tm, vc_tm);
        let p0 = prove_sm_valid_cert_proj(tp, C_CERT_EXPECTED_SNAPSHOT_ID, 0);
        let p1 = prove_sm_valid_cert_proj(tp, C_CERT_EXPECTED_CURSOR, 1);
        let p2 = prove_sm_valid_cert_proj(tp, C_CERT_EXPECTED_HORIZON, 2);
        let p3 = prove_sm_valid_cert_proj(tp, C_CERT_PATCH_HASH, 3);
        let p_mig = prove_sm_valid_cert_proj(tp, C_CERT_MIGRATION_VERIFIED, 4);
        let p_lb = prove_sm_valid_cert_proj(tp, C_CERT_PROVEN_INSTALL_LB, 5);
        let p_ub = prove_sm_valid_cert_proj(tp, C_CERT_PROVEN_CONTINUE_UB, 6);
        let p_dig_raw = prove_sm_valid_cert_proj(tp, C_CERT_DIGEST, 7);
        // Digest rhs: computeCertDigest d s p c.mig c.lb c.ub = computeCertDigest d s p TRUE 38 24
        let ccd_c = tp.arena_mut().mk_const0(C_COMPUTE_CERT_DIGEST);
        let rd = tp.refl(d_tm);
        let rs = tp.refl(s_tm);
        let rp = tp.refl(p_tm);
        let ccd_eq = tp.app_many_eq(ccd_c, &[rd, rs, rp, p_mig, p_lb, p_ub]);
        let s_ccd = tp.sym(ccd_eq);
        let p4 = tp.trans(p_dig_raw, s_ccd);

        let th_t = tp.truth(&l);
        let c_mig_th = tp.eq_mp_rev(p_mig, th_t);
        let (_, spb_conc) = prove_conc_safe_patch_bool(tp, m, &sm_deployment, &sm_base_worker, &sm_self_upgrade_patch);
        let spb_c = tp.arena_mut().mk_const0(C_SAFE_PATCH_BOOL);
        let __sw_d55 = tp.app_many_eq(spb_c, &[rd, aw_eq, rp]);
        let spb_eq = tp.trans(__sw_d55, spb_conc);
        let spb_th = tp.eq_mp_rev(spb_eq, th_t);
        let p5 = tp.conj(&l, c_mig_th, spb_th);

        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let __sw_d56 = tp.app2_eq(le_c, p_lb, h_inst);
        let __sw_d57 = prove_nat_le(tp, na, 38, 38);
        let b1 = tp.eq_mp_rev(__sw_d56, __sw_d57);
        let __sw_d58 = tp.app2_eq(le_c, h_cont, p_ub);
        let __sw_d59 = prove_nat_le(tp, na, 24, 24);
        let b2 = tp.eq_mp_rev(__sw_d58, __sw_d59);
        let __sw_d60 = tp.app2_eq(lt_c, p_ub, p_lb);
        let __sw_d61 = prove_nat_lt(tp, na, 24, 38);
        let b3 = tp.eq_mp_rev(__sw_d60, __sw_d61);
        let b12 = tp.conj(&l, b1, b2);
        let p6 = tp.conj(&l, b12, b3);

        let g1 = tp.conj(&l, p0, p1);
        let g2 = tp.conj(&l, g1, p2);
        let g3 = tp.conj(&l, g2, p3);
        let g4 = tp.conj(&l, g3, p4);
        let g5 = tp.conj(&l, g4, p5);
        let th_all = tp.conj(&l, g5, p6);
        let all_t = eq_to_true_step(tp, &l, th_all);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![dec_ty]);
        let r_acc = tp.refl(acc);
        let r_rej = tp.refl(rej);
        let t1 = tp.app_many_eq(cond_c, &[all_t, r_acc, r_rej]);
        let t2 = tp.cond_true_step(&l, dec_ty, acc, rej);
        let h_acc = tp.trans_chain(&[cs_u, t1, t2]);

        // Authorize via checkSwitch_sound
        let h_auth = {
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zs = tp.arena_mut().mk_fvar(1, snap_ty);
            let zp = tp.arena_mut().mk_fvar(2, pat_ty);
            let zc = tp.arena_mut().mk_fvar(3, cert_ty);
            let cs = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
            let hyp = tp.arena_mut().mk_eq_typed(dec_ty, cs, acc);
            let auth = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[zd, zs, zp]);
            let s = mk_c_imp(tp.arena_mut(), hyp, auth);
            let r = tp.ref_thm_concl(ct.check_switch_sound, s);
            let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, s_tm), (2, pat_ty, p_tm), (3, cert_ty, vc_tm)]);
            tp.mp(&l, inst, h_acc)
        };
        let c34 = tp.conj(&l, h_acc, h_auth);
        let c234 = tp.conj(&l, h_cont, c34);
        tp.conj(&l, h_inst, c234)
    })?;

    // ---- 8. Lean Theorem #18: `stale_snapshot_rejected` ----
    // Uses algebraic mixNat/mixList injectivity — ZERO 64-bit multiplications!
    let stale_snapshot_rejected = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let ln = ty_list(tp.arena_mut(), n);
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(C_SM_DEPLOYMENT);
        let s_tm = tp.arena_mut().mk_const0(C_SM_SNAPSHOT);
        let p_tm = tp.arena_mut().mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let vc_tm = tp.arena_mut().mk_const0(C_SM_VALID_CERT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let m_prime = mk_nat_numeral(tp.arena_mut(), MIX_NAT_PRIME_MOD);

        let f0 = tp.arena_mut().mk_const0(C_SM_BASE_WORKER);
        let f1 = tp.arena_mut().mk_const0(C_SM_FLAT_LEVIN_POLICY);
        let k777 = mk_nat_numeral(tp.arena_mut(), 777);
        let k778 = mk_nat_numeral(tp.arena_mut(), 778);
        let nz = mk_nat_zero(tp.arena_mut());
        let ev = mk_nat_list_lit(tp.arena_mut(), &[20, 100]);
        let k101 = mk_nat_numeral(tp.arena_mut(), 101);
        let mut_snap = mk_c0(tp.arena_mut(), C_MK_SNAPSHOT, &[f0, f1, k778, nz, ev, k101]);

        let exp_sid = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_SNAPSHOT_ID, &[vc_tm]);
        let sid_mut = mk_c0(tp.arena_mut(), C_SNAPSHOT_ID, &[mut_snap]);
        let eq_h = tp.arena_mut().mk_eq_typed(n, exp_sid, sid_mut);
        let a_eq = tp.assume(eq_h);

        // exp_sid = snapshotId smSnapshot
        let p_esid = prove_sm_valid_cert_proj(tp, C_CERT_EXPECTED_SNAPSHOT_ID, 0);
        let __sw_d62 = tp.sym(p_esid);
        let sid_eq = tp.trans(__sw_d62, a_eq); // snapshotId smSnapshot = snapshotId mut_snap

        // Unfold snapshotId on both sides!
        let unfold_sid = |tp: &mut TheoryProof<'_>, snap_t: TermId, projs: [Step; 6]| -> Step {
            let zs = tp.arena_mut().mk_fvar(0, snap_ty);
            let k37 = mk_nat_numeral(tp.arena_mut(), 37);
            let aw = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_WORKER, &[zs]);
            let ap = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_POLICY, &[zs]);
            let ah = mk_c0(tp.arena_mut(), C_SNAP_APP_STATE_HASH, &[zs]);
            let sc = mk_c0(tp.arena_mut(), C_SNAP_SEARCH_CURSOR, &[zs]);
            let ae = mk_c0(tp.arena_mut(), C_SNAP_ARCHIVE_EVIDENCE, &[zs]);
            let rf = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[zs]);
            let hw = mk_c0(tp.arena_mut(), C_HASH_WORKER, &[aw]);
            let hp = mk_c0(tp.arena_mut(), C_HASH_POLICY, &[ap]);
            let h0 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[k37, hw]);
            let h1 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h0, hp]);
            let h2 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h1, ah]);
            let h3 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h2, sc]);
            let h4 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[h3, ae]);
            let h5 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h4, rf]);
            let lhs = mk_c0(tp.arena_mut(), C_SNAPSHOT_ID, &[zs]);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, h5);
            let r = tp.ref_thm_concl(m.snapshot_id_unfold, s);
            let u = tp.inst_term(r, vec![(0, snap_ty, snap_t)]);
            let hw_c = tp.arena_mut().mk_const0(C_HASH_WORKER);
            let hp_c = tp.arena_mut().mk_const0(C_HASH_POLICY);
            let mn_c = tp.arena_mut().mk_const0(C_MIX_NAT);
            let ml_c = tp.arena_mut().mk_const0(C_MIX_LIST);
            let rk37 = tp.refl(k37);
            let __sw_d63 = tp.app_eq(hw_c, projs[0]);
            let e_h0 = tp.app2_eq(mn_c, rk37, __sw_d63);
            let __sw_d64 = tp.app_eq(hp_c, projs[1]);
            let e_h1 = tp.app2_eq(mn_c, e_h0, __sw_d64);
            let e_h2 = tp.app2_eq(mn_c, e_h1, projs[2]);
            let e_h3 = tp.app2_eq(mn_c, e_h2, projs[3]);
            let e_h4 = tp.app2_eq(ml_c, e_h3, projs[4]);
            let e_h5 = tp.app2_eq(mn_c, e_h4, projs[5]);
            tp.trans(u, e_h5)
        };
        let sm_projs = [
            prove_sm_snap_proj(tp, C_SNAP_ACTIVE_WORKER, 0),
            prove_sm_snap_proj(tp, C_SNAP_ACTIVE_POLICY, 1),
            prove_sm_snap_proj(tp, C_SNAP_APP_STATE_HASH, 2),
            prove_sm_snap_proj(tp, C_SNAP_SEARCH_CURSOR, 3),
            prove_sm_snap_proj(tp, C_SNAP_ARCHIVE_EVIDENCE, 4),
            prove_sm_snap_proj(tp, C_SNAP_REMAINING_FUEL, 5),
        ];
        let ftys = ty_snapshot_fields(tp.arena_mut());
        let mut_vals = [f0, f1, k778, nz, ev, k101];
        let mut_projs = [
            ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, C_SNAP_ACTIVE_WORKER, 0, &ftys, &mut_vals),
            ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, C_SNAP_ACTIVE_POLICY, 1, &ftys, &mut_vals),
            ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, C_SNAP_APP_STATE_HASH, 2, &ftys, &mut_vals),
            ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, C_SNAP_SEARCH_CURSOR, 3, &ftys, &mut_vals),
            ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, C_SNAP_ARCHIVE_EVIDENCE, 4, &ftys, &mut_vals),
            ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, C_SNAP_REMAINING_FUEL, 5, &ftys, &mut_vals),
        ];
        let u_sm = unfold_sid(tp, s_tm, sm_projs);
        let u_mut = unfold_sid(tp, mut_snap, mut_projs);
        let __sw_d65 = tp.sym(u_sm);
        let eq_h5 = tp.trans_chain(&[__sw_d65, sid_eq, u_mut]);

        // Peel mixNat(_, 101), mixList(_, ev), mixNat(_, 0), mixNat(h1, 777/778)
        let k37 = mk_nat_numeral(tp.arena_mut(), 37);
        let hw = mk_c0(tp.arena_mut(), C_HASH_WORKER, &[f0]);
        let hp = mk_c0(tp.arena_mut(), C_HASH_POLICY, &[f1]);
        let h0 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[k37, hw]);
        let h1 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h0, hp]);
        let h2_a = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h1, k777]);
        let h2_b = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h1, k778]);
        let h3_a = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h2_a, nz]);
        let h3_b = mk_c0(tp.arena_mut(), C_MIX_NAT, &[h2_b, nz]);
        let h4_a = mk_c0(tp.arena_mut(), C_MIX_LIST, &[h3_a, ev]);
        let h4_b = mk_c0(tp.arena_mut(), C_MIX_LIST, &[h3_b, ev]);

        let ref_mn_lt = |tp: &mut TheoryProof<'_>, a: TermId, x: TermId| -> Step {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let __sw_d66 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[v0, v1]);
            let s = mk_nat_lt(tp.arena_mut(), __sw_d66, m_prime);
            let r = tp.ref_thm_concl(m.mix_nat_lt, s);
            tp.inst_term(r, vec![(0, n, a), (1, n, x)])
        };
        let ref_ml_lt = |tp: &mut TheoryProof<'_>, a: TermId, xs: TermId| -> Step {
            let v0 = tp.arena_mut().mk_fvar(0, ln);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let __sw_d67 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[v1, v0]);
            let s = mk_nat_lt(tp.arena_mut(), __sw_d67, m_prime);
            let r = tp.ref_thm_concl(m.mix_list_lt, s);
            tp.inst_term(r, vec![(0, ln, xs), (1, n, a)])
        };
        let ref_mna_inj = |tp: &mut TheoryProof<'_>, a1: TermId, a2: TermId, x: TermId, p1: Step, p2: Step, p3: Step| -> Step {
            let z0 = tp.arena_mut().mk_fvar(0, n);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let z2 = tp.arena_mut().mk_fvar(2, n);
            let q1 = mk_nat_lt(tp.arena_mut(), z0, m_prime);
            let q2 = mk_nat_lt(tp.arena_mut(), z1, m_prime);
            let __sw_d68 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z0, z2]);
            let __sw_d69 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z1, z2]);
            let q3 = tp.arena_mut().mk_eq_typed(n, __sw_d68, __sw_d69);
            let qc = tp.arena_mut().mk_eq_typed(n, z0, z1);
            let __sw_d70 = mk_c_imp(tp.arena_mut(), q3, qc);
            let __sw_d71 = mk_c_imp(tp.arena_mut(), q2, __sw_d70);
            let s = mk_c_imp(tp.arena_mut(), q1, __sw_d71);
            let r = tp.ref_thm_concl(m.mix_nat_inj_acc, s);
            let inst = tp.inst_term(r, vec![(0, n, a1), (1, n, a2), (2, n, x)]);
            tp.mp_many(&l, inst, &[p1, p2, p3])
        };
        let ref_mla_inj = |tp: &mut TheoryProof<'_>, a1: TermId, a2: TermId, xs: TermId, p1: Step, p2: Step, p3: Step| -> Step {
            let z0 = tp.arena_mut().mk_fvar(0, ln);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let z2 = tp.arena_mut().mk_fvar(2, n);
            let q1 = mk_nat_lt(tp.arena_mut(), z1, m_prime);
            let q2 = mk_nat_lt(tp.arena_mut(), z2, m_prime);
            let __sw_d72 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[z1, z0]);
            let __sw_d73 = mk_c0(tp.arena_mut(), C_MIX_LIST, &[z2, z0]);
            let q3 = tp.arena_mut().mk_eq_typed(n, __sw_d72, __sw_d73);
            let qc = tp.arena_mut().mk_eq_typed(n, z1, z2);
            let __sw_d74 = mk_c_imp(tp.arena_mut(), q3, qc);
            let __sw_d75 = mk_c_imp(tp.arena_mut(), q2, __sw_d74);
            let s = mk_c_imp(tp.arena_mut(), q1, __sw_d75);
            let r = tp.ref_thm_concl(m.mix_list_inj_acc, s);
            let inst = tp.inst_term(r, vec![(0, ln, xs), (1, n, a1), (2, n, a2)]);
            tp.mp_many(&l, inst, &[p1, p2, p3])
        };

        let __sw_d76 = ref_ml_lt(tp, h3_a, ev);
        let __sw_d77 = ref_ml_lt(tp, h3_b, ev);
        let eq_h4 = ref_mna_inj(tp, h4_a, h4_b, k101, __sw_d76, __sw_d77, eq_h5);
        let __sw_d78 = ref_mn_lt(tp, h2_a, nz);
        let __sw_d79 = ref_mn_lt(tp, h2_b, nz);
        let eq_h3 = ref_mla_inj(tp, h3_a, h3_b, ev, __sw_d78, __sw_d79, eq_h4);
        let __sw_d80 = ref_mn_lt(tp, h1, k777);
        let __sw_d81 = ref_mn_lt(tp, h1, k778);
        let eq_h2 = ref_mna_inj(tp, h2_a, h2_b, nz, __sw_d80, __sw_d81, eq_h3);

        // Peel mixNat(h1, 777) = mixNat(h1, 778) -> 777 = 778
        let eq_777_778 = {
            let z0 = tp.arena_mut().mk_fvar(0, n);
            let z1 = tp.arena_mut().mk_fvar(1, n);
            let z2 = tp.arena_mut().mk_fvar(2, n);
            let q1 = mk_nat_lt(tp.arena_mut(), z1, m_prime);
            let q2 = mk_nat_lt(tp.arena_mut(), z2, m_prime);
            let __sw_d82 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z0, z1]);
            let __sw_d83 = mk_c0(tp.arena_mut(), C_MIX_NAT, &[z0, z2]);
            let q3 = tp.arena_mut().mk_eq_typed(n, __sw_d82, __sw_d83);
            let qc = tp.arena_mut().mk_eq_typed(n, z1, z2);
            let __sw_d84 = mk_c_imp(tp.arena_mut(), q3, qc);
            let __sw_d85 = mk_c_imp(tp.arena_mut(), q2, __sw_d84);
            let s = mk_c_imp(tp.arena_mut(), q1, __sw_d85);
            let r = tp.ref_thm_concl(m.mix_nat_inj_x, s);
            let inst = tp.inst_term(r, vec![(0, n, h1), (1, n, k777), (2, n, k778)]);
            let p1 = prove_nat_lt(tp, na, 777, MIX_NAT_PRIME_MOD);
            let p2 = prove_nat_lt(tp, na, 778, MIX_NAT_PRIME_MOD);
            tp.mp_many(&l, inst, &[p1, p2, eq_h2])
        };
        let neq_777_778 = prove_nat_neq(tp, na, 777, 778);
        let th_f = tp.not_elim(&l, neq_777_778, eq_777_778);
        let not_sid = tp.not_intro(&l, eq_h, th_f);

        // Apply check_switch_reject_stale_snapshot
        let zd = tp.arena_mut().mk_fvar(0, dep_ty);
        let zs = tp.arena_mut().mk_fvar(1, snap_ty);
        let zp = tp.arena_mut().mk_fvar(2, pat_ty);
        let zc = tp.arena_mut().mk_fvar(3, cert_ty);
        let __sw_d86 = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_SNAPSHOT_ID, &[zc]);
        let __sw_d87 = mk_c0(tp.arena_mut(), C_SNAPSHOT_ID, &[zs]);
        let __sw_d88 = tp.arena_mut().mk_eq_typed(n, __sw_d86, __sw_d87);
        let hyp = mk_c_not(tp.arena_mut(), __sw_d88);
        let __sw_d89 = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
        let concl = tp.arena_mut().mk_eq_typed(dec_ty, __sw_d89, rej);
        let s = mk_c_imp(tp.arena_mut(), hyp, concl);
        let r = tp.ref_thm_concl(ct.check_switch_reject_stale_snapshot, s);
        let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, mut_snap), (2, pat_ty, p_tm), (3, cert_ty, vc_tm)]);
        tp.mp(&l, inst, not_sid)
    })?;

    // ---- 9. Lean Theorem #19: `stale_cursor_rejected` ----
    let stale_cursor_rejected = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(C_SM_DEPLOYMENT);
        let p_tm = tp.arena_mut().mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let vc_tm = tp.arena_mut().mk_const0(C_SM_VALID_CERT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let f0 = tp.arena_mut().mk_const0(C_SM_BASE_WORKER);
        let f1 = tp.arena_mut().mk_const0(C_SM_FLAT_LEVIN_POLICY);
        let k777 = mk_nat_numeral(tp.arena_mut(), 777);
        let one = mk_nat_numeral(tp.arena_mut(), 1);
        let ev = mk_nat_list_lit(tp.arena_mut(), &[20, 100]);
        let k101 = mk_nat_numeral(tp.arena_mut(), 101);
        let adv_snap = mk_c0(tp.arena_mut(), C_MK_SNAPSHOT, &[f0, f1, k777, one, ev, k101]);

        let exp_c = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_CURSOR, &[vc_tm]);
        let adv_c = mk_c0(tp.arena_mut(), C_SNAP_SEARCH_CURSOR, &[adv_snap]);
        let eq_h = tp.arena_mut().mk_eq_typed(n, exp_c, adv_c);
        let a_eq = tp.assume(eq_h);
        let __sw_d90 = prove_sm_valid_cert_proj(tp, C_CERT_EXPECTED_CURSOR, 1);
        let __sw_d91 = prove_sm_snap_proj(tp, C_SNAP_SEARCH_CURSOR, 3);
        let p_ec = tp.trans(__sw_d90, __sw_d91);
        let ftys = ty_snapshot_fields(tp.arena_mut());
        let p_ac = ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, C_SNAP_SEARCH_CURSOR, 3, &ftys, &[f0, f1, k777, one, ev, k101]);
        let __sw_d92 = tp.sym(p_ec);
        let eq_0_1 = tp.trans_chain(&[__sw_d92, a_eq, p_ac]);
        let __sw_d93 = prove_nat_neq(tp, na, 0, 1);
        let th_f = tp.not_elim(&l, __sw_d93, eq_0_1);
        let not_cur = tp.not_intro(&l, eq_h, th_f);

        let zd = tp.arena_mut().mk_fvar(0, dep_ty);
        let zs = tp.arena_mut().mk_fvar(1, snap_ty);
        let zp = tp.arena_mut().mk_fvar(2, pat_ty);
        let zc = tp.arena_mut().mk_fvar(3, cert_ty);
        let __sw_d94 = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_CURSOR, &[zc]);
        let __sw_d95 = mk_c0(tp.arena_mut(), C_SNAP_SEARCH_CURSOR, &[zs]);
        let __sw_d96 = tp.arena_mut().mk_eq_typed(n, __sw_d94, __sw_d95);
        let hyp = mk_c_not(tp.arena_mut(), __sw_d96);
        let __sw_d97 = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
        let concl = tp.arena_mut().mk_eq_typed(dec_ty, __sw_d97, rej);
        let s = mk_c_imp(tp.arena_mut(), hyp, concl);
        let r = tp.ref_thm_concl(ct.check_switch_reject_stale_cursor, s);
        let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, adv_snap), (2, pat_ty, p_tm), (3, cert_ty, vc_tm)]);
        tp.mp(&l, inst, not_cur)
    })?;

    // ---- 10. Lean Theorem #20: `stale_horizon_rejected` ----
    let stale_horizon_rejected = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(C_SM_DEPLOYMENT);
        let p_tm = tp.arena_mut().mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let vc_tm = tp.arena_mut().mk_const0(C_SM_VALID_CERT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let f0 = tp.arena_mut().mk_const0(C_SM_BASE_WORKER);
        let f1 = tp.arena_mut().mk_const0(C_SM_FLAT_LEVIN_POLICY);
        let k777 = mk_nat_numeral(tp.arena_mut(), 777);
        let nz = mk_nat_zero(tp.arena_mut());
        let ev = mk_nat_list_lit(tp.arena_mut(), &[20, 100]);
        let k100 = mk_nat_numeral(tp.arena_mut(), 100);
        let sh_snap = mk_c0(tp.arena_mut(), C_MK_SNAPSHOT, &[f0, f1, k777, nz, ev, k100]);

        let exp_h = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_HORIZON, &[vc_tm]);
        let sh_h = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[sh_snap]);
        let eq_h = tp.arena_mut().mk_eq_typed(n, exp_h, sh_h);
        let a_eq = tp.assume(eq_h);
        let __sw_d98 = prove_sm_valid_cert_proj(tp, C_CERT_EXPECTED_HORIZON, 2);
        let __sw_d99 = prove_sm_snap_proj(tp, C_SNAP_REMAINING_FUEL, 5);
        let p_eh = tp.trans(__sw_d98, __sw_d99);
        let ftys = ty_snapshot_fields(tp.arena_mut());
        let p_sh = ref_rec_proj(tp, &m.snapshot, C_MK_SNAPSHOT, C_SNAP_REMAINING_FUEL, 5, &ftys, &[f0, f1, k777, nz, ev, k100]);
        let __sw_d100 = tp.sym(p_eh);
        let eq_101_100 = tp.trans_chain(&[__sw_d100, a_eq, p_sh]);
        let __sw_d101 = prove_nat_neq(tp, na, 101, 100);
        let th_f = tp.not_elim(&l, __sw_d101, eq_101_100);
        let not_hor = tp.not_intro(&l, eq_h, th_f);

        let zd = tp.arena_mut().mk_fvar(0, dep_ty);
        let zs = tp.arena_mut().mk_fvar(1, snap_ty);
        let zp = tp.arena_mut().mk_fvar(2, pat_ty);
        let zc = tp.arena_mut().mk_fvar(3, cert_ty);
        let __sw_d102 = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_HORIZON, &[zc]);
        let __sw_d103 = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[zs]);
        let __sw_d104 = tp.arena_mut().mk_eq_typed(n, __sw_d102, __sw_d103);
        let hyp = mk_c_not(tp.arena_mut(), __sw_d104);
        let __sw_d105 = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
        let concl = tp.arena_mut().mk_eq_typed(dec_ty, __sw_d105, rej);
        let s = mk_c_imp(tp.arena_mut(), hyp, concl);
        let r = tp.ref_thm_concl(ct.check_switch_reject_stale_horizon, s);
        let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, sh_snap), (2, pat_ty, p_tm), (3, cert_ty, vc_tm)]);
        tp.mp(&l, inst, not_hor)
    })?;

    // ---- 11. Lean Theorem #21: `forged_cert_rejected` ----
    let forged_cert_rejected = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(C_SM_DEPLOYMENT);
        let s_tm = tp.arena_mut().mk_const0(C_SM_SNAPSHOT);
        let p_tm = tp.arena_mut().mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let vc_tm = tp.arena_mut().mk_const0(C_SM_VALID_CERT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let one = mk_nat_numeral(tp.arena_mut(), 1);

        let c0 = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_SNAPSHOT_ID, &[vc_tm]);
        let c1 = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_CURSOR, &[vc_tm]);
        let c2 = mk_c0(tp.arena_mut(), C_CERT_EXPECTED_HORIZON, &[vc_tm]);
        let c3 = mk_c0(tp.arena_mut(), C_CERT_PATCH_HASH, &[vc_tm]);
        let c4 = mk_c0(tp.arena_mut(), C_CERT_MIGRATION_VERIFIED, &[vc_tm]);
        let c5 = mk_c0(tp.arena_mut(), C_CERT_PROVEN_INSTALL_LB, &[vc_tm]);
        let c6 = mk_c0(tp.arena_mut(), C_CERT_PROVEN_CONTINUE_UB, &[vc_tm]);
        let c7 = mk_c0(tp.arena_mut(), C_CERT_DIGEST, &[vc_tm]);
        let c7_plus_1 = mk_nat_add(tp.arena_mut(), c7, one);
        let forged = mk_c0(tp.arena_mut(), C_MK_SWITCH_CERT, &[c0, c1, c2, c3, c4, c5, c6, c7_plus_1]);

        let ftys = ty_cert_fields(tp.arena_mut());
        let fvals = [c0, c1, c2, c3, c4, c5, c6, c7_plus_1];
        let f_mig = ref_rec_proj(tp, &m.cert, C_MK_SWITCH_CERT, C_CERT_MIGRATION_VERIFIED, 4, &ftys, &fvals);
        let f_lb = ref_rec_proj(tp, &m.cert, C_MK_SWITCH_CERT, C_CERT_PROVEN_INSTALL_LB, 5, &ftys, &fvals);
        let f_ub = ref_rec_proj(tp, &m.cert, C_MK_SWITCH_CERT, C_CERT_PROVEN_CONTINUE_UB, 6, &ftys, &fvals);
        let f_dig = ref_rec_proj(tp, &m.cert, C_MK_SWITCH_CERT, C_CERT_DIGEST, 7, &ftys, &fvals);

        let p_mig = prove_sm_valid_cert_proj(tp, C_CERT_MIGRATION_VERIFIED, 4);
        let p_lb = prove_sm_valid_cert_proj(tp, C_CERT_PROVEN_INSTALL_LB, 5);
        let p_ub = prove_sm_valid_cert_proj(tp, C_CERT_PROVEN_CONTINUE_UB, 6);
        let p_dig = prove_sm_valid_cert_proj(tp, C_CERT_DIGEST, 7);

        let c_dig_f = mk_c0(tp.arena_mut(), C_CERT_DIGEST, &[forged]);
        let c_mig_f = mk_c0(tp.arena_mut(), C_CERT_MIGRATION_VERIFIED, &[forged]);
        let c_lb_f = mk_c0(tp.arena_mut(), C_CERT_PROVEN_INSTALL_LB, &[forged]);
        let c_ub_f = mk_c0(tp.arena_mut(), C_CERT_PROVEN_CONTINUE_UB, &[forged]);
        let exp_dig = mk_c0(tp.arena_mut(), C_COMPUTE_CERT_DIGEST, &[d_tm, s_tm, p_tm, c_mig_f, c_lb_f, c_ub_f]);
        let eq_h = tp.arena_mut().mk_eq_typed(n, c_dig_f, exp_dig);
        let a_eq = tp.assume(eq_h);

        let ccd_c = tp.arena_mut().mk_const0(C_COMPUTE_CERT_DIGEST);
        let rd = tp.refl(d_tm);
        let rs = tp.refl(s_tm);
        let rp = tp.refl(p_tm);
        let __sw_d106 = tp.trans(f_mig, p_mig);
        let __sw_d107 = tp.trans(f_lb, p_lb);
        let __sw_d108 = tp.trans(f_ub, p_ub);
        let __sw_d109 = tp.app_many_eq(ccd_c, &[rd, rs, rp, __sw_d106, __sw_d107, __sw_d108]);
        let __sw_d110 = tp.sym(p_dig);
        let exp_eq_c7 = tp.trans(__sw_d109, __sw_d110,);
        // c7 + 1 = c7 -> S c7 = c7 -> c7 < c7 -> FALSE!
        let __sw_d111 = tp.sym(f_dig);
        let c7p1_eq_c7 = tp.trans_chain(&[__sw_d111, a_eq, exp_eq_c7]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let s0_eq_1 = prove_nat_suc(tp, na, 0);
        let r_c7 = tp.refl(c7);
        let nz = mk_nat_zero(tp.arena_mut());
        let add_sr = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let sv1 = mk_nat_suc(tp.arena_mut(), v1);
            let lhs = mk_nat_add(tp.arena_mut(), v0, sv1);
            let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
            let rhs = mk_nat_suc(tp.arena_mut(), a01);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_add_suc_r, s);
            tp.inst_term(r, vec![(0, n, c7), (1, n, nz)])
        };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let __sw_d112 = ref_na_add_zr(tp, na, c7);
        let __sw_d113 = tp.app_eq(suc_c, __sw_d112);
        let __sw_d114 = tp.sym(__sw_d113);
        let __sw_d115 = tp.sym(add_sr);
        let __sw_d116 = tp.app2_eq(add_c, r_c7, s0_eq_1);
        let sc7_eq_c7 = tp.trans_chain(&[__sw_d114, __sw_d115, __sw_d116, c7p1_eq_c7]);
        // S c7 = c7 -> c7 + S 0 = c7 -> c7 < c7 -> FALSE!
        let c7_lt_c7 = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let v2 = tp.arena_mut().mk_fvar(2, n);
            let sv2 = mk_nat_suc(tp.arena_mut(), v2);
            let __sw_d117 = mk_nat_add(tp.arena_mut(), v0, sv2);
            let hyp = tp.arena_mut().mk_eq_typed(n, __sw_d117, v1);
            let concl = mk_nat_lt(tp.arena_mut(), v0, v1);
            let s = mk_c_imp(tp.arena_mut(), hyp, concl);
            let r = tp.ref_thm_concl(na.nat_lt_from_add_suc, s);
            let inst = tp.inst_term(r, vec![(0, n, c7), (1, n, c7), (2, n, nz)]);
            let __sw_d118 = ref_na_add_zr(tp, na, c7);
            let __sw_d119 = tp.app_eq(suc_c, __sw_d118);
            let eq = tp.trans_chain(&[add_sr, __sw_d119, sc7_eq_c7]);
            tp.mp(&l, inst, eq)
        };
        let irrefl = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let __sw_d120 = mk_nat_lt(tp.arena_mut(), v0, v0);
            let s = mk_c_not(tp.arena_mut(), __sw_d120);
            let r = tp.ref_thm_concl(na.nat_lt_irrefl, s);
            tp.inst_term(r, vec![(0, n, c7)])
        };
        let th_f = tp.not_elim(&l, irrefl, c7_lt_c7);
        let not_dig = tp.not_intro(&l, eq_h, th_f);

        let zd = tp.arena_mut().mk_fvar(0, dep_ty);
        let zs = tp.arena_mut().mk_fvar(1, snap_ty);
        let zp = tp.arena_mut().mk_fvar(2, pat_ty);
        let zc = tp.arena_mut().mk_fvar(3, cert_ty);
        let zm = mk_c0(tp.arena_mut(), C_CERT_MIGRATION_VERIFIED, &[zc]);
        let zlb = mk_c0(tp.arena_mut(), C_CERT_PROVEN_INSTALL_LB, &[zc]);
        let zub = mk_c0(tp.arena_mut(), C_CERT_PROVEN_CONTINUE_UB, &[zc]);
        let __sw_d121 = mk_c0(tp.arena_mut(), C_CERT_DIGEST, &[zc]);
        let __sw_d122 = mk_c0(tp.arena_mut(), C_COMPUTE_CERT_DIGEST, &[zd, zs, zp, zm, zlb, zub]);
        let __sw_d123 = tp.arena_mut().mk_eq_typed(n, __sw_d121, __sw_d122);
        let hyp = mk_c_not(tp.arena_mut(), __sw_d123);
        let __sw_d124 = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
        let concl = tp.arena_mut().mk_eq_typed(dec_ty, __sw_d124, rej);
        let s = mk_c_imp(tp.arena_mut(), hyp, concl);
        let r = tp.ref_thm_concl(ct.check_switch_reject_forged_digest, s);
        let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, s_tm), (2, pat_ty, p_tm), (3, cert_ty, forged)]);
        tp.mp(&l, inst, not_dig)
    })?;

    // ---- 12. Lean Theorem #22: `forged_bounds_cert_rejected` ----
    let forged_bounds_cert_rejected = admit_thm_gs(core, |tp| {
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(C_SM_DEPLOYMENT);
        let s_tm = tp.arena_mut().mk_const0(C_SM_SNAPSHOT);
        let p_tm = tp.arena_mut().mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let ct_t = mk_c_true(tp.arena_mut());
        let k999 = mk_nat_numeral(tp.arena_mut(), 999);
        let nz = mk_nat_zero(tp.arena_mut());
        let acc = tp.arena_mut().mk_const0(C_DEC_ACCEPT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);
        let inflated = mk_c0(tp.arena_mut(), C_MK_SWITCH_CERT_FN, &[d_tm, s_tm, p_tm, ct_t, k999, nz]);

        let aw_eq = prove_sm_snap_proj(tp, C_SNAP_ACTIVE_WORKER, 0);
        let ap_eq = prove_sm_snap_proj(tp, C_SNAP_ACTIVE_POLICY, 1);
        let cur_eq = prove_sm_snap_proj(tp, C_SNAP_SEARCH_CURSOR, 3);
        let rf_eq = prove_sm_snap_proj(tp, C_SNAP_REMAINING_FUEL, 5);
        let (iv, h_inst) = prove_conc_rollout_value(tp, &ct, &sm_deployment, s_tm, &sm_base_worker, &sm_flat_levin_policy, 0, 101, aw_eq, ap_eq, cur_eq, rf_eq, Some(&sm_self_upgrade_patch));
        assert_eq!(iv, 38);

        let (cs_u, all_ok, _parts) = ref_check_switch_unfold(tp, m, d_tm, s_tm, p_tm, inflated);
        let a_all = tp.assume(all_ok);
        let bounds_ok = tp.conj_r(&l, a_all);
        let b12 = tp.conj_l(&l, bounds_ok);
        let b1 = tp.conj_l(&l, b12); // inflated.lb <= instVal
        let p_lb = prove_mk_cert_proj(tp, d_tm, s_tm, p_tm, ct_t, k999, nz, C_CERT_PROVEN_INSTALL_LB, 5);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let __sw_d125 = tp.app2_eq(le_c, p_lb, h_inst);
        let le_999_38 = tp.eq_mp(__sw_d125, b1);
        let __sw_d126 = prove_nat_le_eq(tp, na, 999, 38);
        let th_f = tp.eq_mp(__sw_d126, le_999_38);
        let not_all = tp.not_intro(&l, all_ok, th_f);
        let all_f = not_to_eq_false(tp, &l, not_all);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![dec_ty]);
        let r_acc = tp.refl(acc);
        let r_rej = tp.refl(rej);
        let t1 = tp.app_many_eq(cond_c, &[all_f, r_acc, r_rej]);
        let t2 = tp.cond_false_step(&l, dec_ty, acc, rej);
        tp.trans_chain(&[cs_u, t1, t2])
    })?;

    // ---- 13. Lean Theorem #23: `unverified_migration_rejected` ----
    let unverified_migration_rejected = admit_thm_gs(core, |tp| {
        let b = tp.arena().ty_bool();
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let d_tm = tp.arena_mut().mk_const0(C_SM_DEPLOYMENT);
        let s_tm = tp.arena_mut().mk_const0(C_SM_SNAPSHOT);
        let p_su = tp.arena_mut().mk_const0(C_SM_SELF_UPGRADE_PATCH);
        let p_bad = tp.arena_mut().mk_const0(C_SM_BAD_MIGRATION_PATCH);
        let ct_t = mk_c_true(tp.arena_mut());
        let cf_t = mk_c_false(tp.arena_mut());
        let k38 = mk_nat_numeral(tp.arena_mut(), 38);
        let k40 = mk_nat_numeral(tp.arena_mut(), 40);
        let k24 = mk_nat_numeral(tp.arena_mut(), 24);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);

        let cert_unv = mk_c0(tp.arena_mut(), C_MK_SWITCH_CERT_FN, &[d_tm, s_tm, p_su, cf_t, k38, k24]);
        let cert_bad = mk_c0(tp.arena_mut(), C_MK_SWITCH_CERT_FN, &[d_tm, s_tm, p_bad, ct_t, k40, k24]);

        // Part 1: unverifiedFlagCert rejected via check_switch_reject_unverified_migration
        let p1 = {
            let mig_f = prove_mk_cert_proj(tp, d_tm, s_tm, p_su, cf_t, k38, k24, C_CERT_MIGRATION_VERIFIED, 4);
            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zs = tp.arena_mut().mk_fvar(1, snap_ty);
            let zp = tp.arena_mut().mk_fvar(2, pat_ty);
            let zc = tp.arena_mut().mk_fvar(3, cert_ty);
            let __sw_d127 = mk_c0(tp.arena_mut(), C_CERT_MIGRATION_VERIFIED, &[zc]);
            let hyp = tp.arena_mut().mk_eq_typed(b, __sw_d127, cf_t);
            let __sw_d128 = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
            let concl = tp.arena_mut().mk_eq_typed(dec_ty, __sw_d128, rej);
            let s = mk_c_imp(tp.arena_mut(), hyp, concl);
            let r = tp.ref_thm_concl(ct.check_switch_reject_unverified_migration, s);
            let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, s_tm), (2, pat_ty, p_su), (3, cert_ty, cert_unv)]);
            tp.mp(&l, inst, mig_f)
        };

        // Part 2: badMigCert rejected via check_switch_reject_unsafe_patch (validMigration 0 1 999 = FALSE!)
        let p2 = {
            let (sv, spb_f) = prove_conc_safe_patch_bool(tp, m, &sm_deployment, &sm_base_worker, &sm_bad_migration_patch);
            assert!(!sv);
            let aw_eq = prove_sm_snap_proj(tp, C_SNAP_ACTIVE_WORKER, 0);
            let spb_c = tp.arena_mut().mk_const0(C_SAFE_PATCH_BOOL);
            let rd = tp.refl(d_tm);
            let rp = tp.refl(p_bad);
            let __sw_d129 = tp.app_many_eq(spb_c, &[rd, aw_eq, rp]);
            let spb_snap_f = tp.trans(__sw_d129, spb_f);

            let smb = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[d_tm, s_tm, p_bad]);
            let a_smb = tp.assume(smb);
            let iff = {
                let zd = tp.arena_mut().mk_fvar(0, dep_ty);
                let zs = tp.arena_mut().mk_fvar(1, snap_ty);
                let zp = tp.arena_mut().mk_fvar(2, pat_ty);
                let aw = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_WORKER, &[zs]);
                let __sw_d130 = mk_c0(tp.arena_mut(), C_SAFE_PATCH_BOOL, &[zd, aw, zp]);
                let lhs = tp.arena_mut().mk_eq_typed(b, __sw_d130, ct_t);
                let rhs = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[zd, zs, zp]);
                let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
                let r = tp.ref_thm_concl(ct.safe_patch_bool_eq_true_iff, s);
                tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, s_tm), (2, pat_ty, p_bad)])
            };
            let spb_eq_t = tp.eq_mp_rev(iff, a_smb);
            let __sw_d131 = tp.sym(spb_eq_t);
            let t_eq_f = tp.trans(__sw_d131, spb_snap_f);
            let __sw_d132 = tp.truth(&l);
            let th_f = tp.eq_mp(t_eq_f, __sw_d132);
            let not_smb = tp.not_intro(&l, smb, th_f);

            let zd = tp.arena_mut().mk_fvar(0, dep_ty);
            let zs = tp.arena_mut().mk_fvar(1, snap_ty);
            let zp = tp.arena_mut().mk_fvar(2, pat_ty);
            let zc = tp.arena_mut().mk_fvar(3, cert_ty);
            let __sw_d133 = mk_c0(tp.arena_mut(), C_SAFE_MIGRATION_AND_BEHAVIOR, &[zd, zs, zp]);
            let hyp = mk_c_not(tp.arena_mut(), __sw_d133);
            let __sw_d134 = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[zd, zs, zp, zc]);
            let concl = tp.arena_mut().mk_eq_typed(dec_ty, __sw_d134, rej);
            let s = mk_c_imp(tp.arena_mut(), hyp, concl);
            let r = tp.ref_thm_concl(ct.check_switch_reject_unsafe_patch, s);
            let inst = tp.inst_term(r, vec![(0, dep_ty, d_tm), (1, snap_ty, s_tm), (2, pat_ty, p_bad), (3, cert_ty, cert_bad)]);
            tp.mp(&l, inst, not_smb)
        };
        tp.conj(&l, p1, p2)
    })?;

    // ---- 14. Archive-Native Negative Theorem A: Single passing sample rollout does NOT entail dominance ----
    // ¬(∀ D s0 p. (∃ h0. rolloutValue D (s0 h0) (installNow p) > rolloutValue D (s0 h0) continueCurrentPolicy)
    //          -> (∀ h.  rolloutValue D (s0 h)  (installNow p) > rolloutValue D (s0 h)  continueCurrentPolicy))
    // Witness: D = wbDeployment, s0 = wbSnapshot, p = wbPatchA, h0 = 34 (4 > 3), h = 100 (15 < 20)!
    let single_sample_rollout_does_not_entail_dominance = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let s0_ty = tp.arena_mut().ty_fun(n, snap_ty);
        let vd = tp.arena_mut().mk_fvar(0, dep_ty);
        let vs0 = tp.arena_mut().mk_fvar(1, s0_ty);
        let vp = tp.arena_mut().mk_fvar(2, pat_ty);
        let vh0 = tp.arena_mut().mk_fvar(3, n);
        let vh = tp.arena_mut().mk_fvar(4, n);
        let arm_c = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);

        let mk_dom = |a: &mut HolArena, d: TermId, s_fn: TermId, p: TermId, h: TermId| -> TermId {
            let sh = a.mk_app(s_fn, h);
            let ai = mk_c0(a, C_ARM_INSTALL_NOW, &[p]);
            let rvi = mk_c0(a, C_ROLLOUT_VALUE, &[d, sh, ai]);
            let rvc = mk_c0(a, C_ROLLOUT_VALUE, &[d, sh, arm_c]);
            mk_nat_lt(a, rvc, rvi)
        };
        let __sw_d135 = mk_dom(tp.arena_mut(), vd, vs0, vp, vh0);
        let ex_sample = mk_c_exists(tp.arena_mut(), 3, n, __sw_d135);
        let __sw_d136 = mk_dom(tp.arena_mut(), vd, vs0, vp, vh);
        let all_dom = mk_c_forall(tp.arena_mut(), 4, n, __sw_d136);
        let __sw_d137 = mk_c_imp(tp.arena_mut(), ex_sample, all_dom);
        let claim = mk_forall_many(tp.arena_mut(), &[(0, dep_ty), (1, s0_ty), (2, pat_ty)], __sw_d137,);
        let a_claim = tp.assume(claim);

        let d_tm = tp.arena_mut().mk_const0(C_WB_DEPLOYMENT);
        let s0_tm = tp.arena_mut().mk_const0(C_WB_SNAPSHOT);
        let pa_tm = tp.arena_mut().mk_const0(C_WB_PATCH_A);
        let k34 = mk_nat_numeral(tp.arena_mut(), 34);
        let k100 = mk_nat_numeral(tp.arena_mut(), 100);
        let snap34 = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[k34]);
        let snap100 = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[k100]);

        // Evaluate h0 = 34: installNow = 4, continue = 3 -> 3 < 4!
        let aw34 = prove_wb_snap_proj(tp, k34, C_SNAP_ACTIVE_WORKER, 0);
        let ap34 = prove_wb_snap_proj(tp, k34, C_SNAP_ACTIVE_POLICY, 1);
        let cur34 = prove_wb_snap_proj(tp, k34, C_SNAP_SEARCH_CURSOR, 3);
        let __sw_d138 = prove_wb_snap_proj(tp, k34, C_SNAP_REMAINING_FUEL, 5);
        let __sw_d139 = prove_nat_add(tp, na, 34, 1);
        let rf34 = tp.trans(__sw_d138, __sw_d139);
        let (a34, h_a34) = prove_conc_rollout_value(tp, &ct, &wb_deployment, snap34, &wb_incumbent_worker, &wb_pending_b_policy, 0, 35, aw34, ap34, cur34, rf34, Some(&wb_patch_a));
        assert_eq!(a34, 4);
        let (c34, h_c34) = prove_conc_rollout_value(tp, &ct, &wb_deployment, snap34, &wb_incumbent_worker, &wb_pending_b_policy, 0, 35, aw34, ap34, cur34, rf34, None);
        assert_eq!(c34, 3);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let __sw_d140 = tp.app2_eq(lt_c, h_c34, h_a34);
        let __sw_d141 = prove_nat_lt(tp, na, 3, 4);
        let dom34 = tp.eq_mp_rev(__sw_d140, __sw_d141);
        let __sw_d142 = mk_dom(tp.arena_mut(), d_tm, s0_tm, pa_tm, vh0);
        let pred_h0 = mk_lam(tp.arena_mut(), 3, n, __sw_d142);
        let ex34 = tp.exists_intro(&l, n, pred_h0, k34, dom34);

        let __sw_d143 = tp.forall_elim_many(&l, a_claim, &[d_tm, s0_tm, pa_tm]);
        let inst_all = tp.mp(&l, __sw_d143, ex34);
        let dom100 = tp.forall_elim(&l, inst_all, k100); // claims 20 < 15!

        // Evaluate h = 100: installNow = 15, continue = 20 -> 20 < 15 is FALSE!
        let aw100 = prove_wb_snap_proj(tp, k100, C_SNAP_ACTIVE_WORKER, 0);
        let ap100 = prove_wb_snap_proj(tp, k100, C_SNAP_ACTIVE_POLICY, 1);
        let cur100 = prove_wb_snap_proj(tp, k100, C_SNAP_SEARCH_CURSOR, 3);
        let __sw_d144 = prove_wb_snap_proj(tp, k100, C_SNAP_REMAINING_FUEL, 5);
        let __sw_d145 = prove_nat_add(tp, na, 100, 1);
        let rf100 = tp.trans(__sw_d144, __sw_d145);
        let (a100, h_a100) = prove_conc_rollout_value(tp, &ct, &wb_deployment, snap100, &wb_incumbent_worker, &wb_pending_b_policy, 0, 101, aw100, ap100, cur100, rf100, Some(&wb_patch_a));
        assert_eq!(a100, 15);
        let (c100, h_c100) = prove_conc_rollout_value(tp, &ct, &wb_deployment, snap100, &wb_incumbent_worker, &wb_pending_b_policy, 0, 101, aw100, ap100, cur100, rf100, None);
        assert_eq!(c100, 20);
        let __sw_d146 = tp.app2_eq(lt_c, h_c100, h_a100);
        let lt_20_15 = tp.eq_mp(__sw_d146, dom100);
        let __sw_d147 = prove_nat_lt_eq(tp, na, 20, 15);
        let th_f = tp.eq_mp(__sw_d147, lt_20_15);
        tp.not_intro(&l, claim, th_f)
    })?;

    // ---- 15. Archive-Native Negative Theorem B: Beating a frozen baseline does NOT entail Authorize ----
    let frozen_baseline_does_not_entail_dominance = admit_thm_gs(core, |tp| {
        let dep_ty = ty_deployment(tp.arena_mut());
        let snap_ty = ty_snapshot(tp.arena_mut());
        let pat_ty = ty_patch(tp.arena_mut());
        let cert_ty = ty_switch_cert(tp.arena_mut());
        let dec_ty = ty_switch_decision(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, dep_ty);
        let vs = tp.arena_mut().mk_fvar(1, snap_ty);
        let vp = tp.arena_mut().mk_fvar(2, pat_ty);

        let aw = mk_c0(tp.arena_mut(), C_SNAP_ACTIVE_WORKER, &[vs]);
        let rf = mk_c0(tp.arena_mut(), C_SNAP_REMAINING_FUEL, &[vs]);
        let eff = mk_c0(tp.arena_mut(), C_EFF_SWITCH_CHECK_COST, &[vd]);
        let __sw_d148 = mk_nat_sub(tp.arena_mut(), rf, eff);
        let frz = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[vd, aw, __sw_d148]);
        let __sw_d149 = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[vp]);
        let rvi = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[vd, vs, __sw_d149]);
        let beats_frozen = mk_nat_lt(tp.arena_mut(), frz, rvi);
        let auth = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[vd, vs, vp]);
        let __sw_d150 = mk_c_imp(tp.arena_mut(), beats_frozen, auth);
        let claim = mk_forall_many(tp.arena_mut(), &[(0, dep_ty), (1, snap_ty), (2, pat_ty)], __sw_d150,);
        let a_claim = tp.assume(claim);

        let d_tm = tp.arena_mut().mk_const0(C_WB_DEPLOYMENT);
        let winc_tm = tp.arena_mut().mk_const0(C_WB_INCUMBENT_WORKER);
        let pa_tm = tp.arena_mut().mk_const0(C_WB_PATCH_A);
        let k100 = mk_nat_numeral(tp.arena_mut(), 100);
        let k10 = mk_nat_numeral(tp.arena_mut(), 10);
        let k15 = mk_nat_numeral(tp.arena_mut(), 15);
        let k20 = mk_nat_numeral(tp.arena_mut(), 20);
        let snap100 = mk_c0(tp.arena_mut(), C_WB_SNAPSHOT, &[k100]);
        let arm_a = mk_c0(tp.arena_mut(), C_ARM_INSTALL_NOW, &[pa_tm]);
        let arm_c = tp.arena_mut().mk_const0(C_ARM_CONTINUE_CURRENT);
        let rej = tp.arena_mut().mk_const0(C_DEC_REJECT);

        // Extract facts from wrong_baseline_counterexample
        let wb_ce = {
            let n = ty_nat(tp.arena_mut());
            let zc = tp.arena_mut().mk_fvar(0, cert_ty);
            let __sw_d151 = mk_c0(tp.arena_mut(), C_FROZEN_JOBS, &[d_tm, winc_tm, k100]);
            let e1 = tp.arena_mut().mk_eq_typed(n, __sw_d151, k10);
            let __sw_d152 = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[d_tm, snap100, arm_a]);
            let e2 = tp.arena_mut().mk_eq_typed(n, __sw_d152, k15);
            let __sw_d153 = mk_c0(tp.arena_mut(), C_ROLLOUT_VALUE, &[d_tm, snap100, arm_c]);
            let e3 = tp.arena_mut().mk_eq_typed(n, __sw_d153, k20);
            let __sw_d154 = mk_c0(tp.arena_mut(), C_CHECK_SWITCH, &[d_tm, snap100, pa_tm, zc]);
            let e4 = tp.arena_mut().mk_eq_typed(dec_ty, __sw_d154, rej);
            let __sw_d155 = mk_c0(tp.arena_mut(), C_AUTHORIZE, &[d_tm, snap100, pa_tm]);
            let e5 = mk_c_not(tp.arena_mut(), __sw_d155);
            let __sw_d156 = mk_c_and(tp.arena_mut(), e4, e5);
            let __sw_d157 = mk_c_and(tp.arena_mut(), e3, __sw_d156);
            let __sw_d158 = mk_c_and(tp.arena_mut(), e2, __sw_d157);
            let s = mk_c_and(tp.arena_mut(), e1, __sw_d158);
            tp.ref_thm_concl(wrong_baseline_counterexample, s)
        };
        let h_f10 = tp.conj_l(&l, wb_ce);
        let r2345 = tp.conj_r(&l, wb_ce);
        let h_a15 = tp.conj_l(&l, r2345);
        let r345 = tp.conj_r(&l, r2345);
        let r45 = tp.conj_r(&l, r345);
        let h_not_auth = tp.conj_r(&l, r45);

        // Prove frozenJobs wbDeployment (snap100.activeWorker) (snap100.remainingFuel - eff) = 10
        let aw_eq = prove_wb_snap_proj(tp, k100, C_SNAP_ACTIVE_WORKER, 0);
        let __sw_d159 = prove_wb_snap_proj(tp, k100, C_SNAP_REMAINING_FUEL, 5);
        let __sw_d160 = prove_nat_add(tp, na, 100, 1);
        let rf_eq = tp.trans(__sw_d159, __sw_d160);
        let eff_eq = wb_deployment.prove_eff_check_cost(tp, m);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let __sw_d161 = tp.app2_eq(sub_c, rf_eq, eff_eq);
        let __sw_d162 = prove_nat_sub(tp, na, 101, 1);
        let ac_eq = tp.trans(__sw_d161, __sw_d162);
        let fj_c = tp.arena_mut().mk_const0(C_FROZEN_JOBS);
        let rd = tp.refl(d_tm);
        let __sw_d163 = tp.app_many_eq(fj_c, &[rd, aw_eq, ac_eq]);
        let frz_eq_10 = tp.trans(__sw_d163, h_f10);

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let __sw_d164 = tp.app2_eq(lt_c, frz_eq_10, h_a15);
        let __sw_d165 = prove_nat_lt(tp, na, 10, 15);
        let beats_100 = tp.eq_mp_rev(__sw_d164, __sw_d165);
        let __sw_d166 = tp.forall_elim_many(&l, a_claim, &[d_tm, snap100, pa_tm]);
        let auth_100 = tp.mp(&l, __sw_d166, beats_100);
        let th_f = tp.not_elim(&l, h_not_auth, auth_100);
        tp.not_intro(&l, claim, th_f)
    })?;

    // ---- 16. `NAT_TO_SW : TY_NAT -> TY_SW_NAT` Homomorphism Bridging Full Theory to Fast SwitchGateBase ----
    let mk_nat_to_sw_rhs = |a: &mut HolArena| -> TermId {
        let n = ty_nat(a);
        let sn = ty_sw_nat(a);
        let vn = a.mk_fvar(0, n);
        let sw_z = mk_sw_zero(a);
        let vy = a.mk_fvar(2, sn);
        let step_b = mk_sw_suc(a, vy);
        let step = mk_lam_many(a, &[(1, n), (2, sn)], step_b);
        let body = mk_nat_rec(a, sn, sw_z, step, vn);
        mk_lam(a, 0, n, body)
    };
    let nat_to_sw_def = admit_or_reuse_def_const(
        core,
        C_NAT_TO_SW,
        0,
        register_godel_switch_sigs,
        mk_nat_to_sw_rhs,
    )?;
    let nat_to_sw_unfold = admit_unfold_eq(
        core,
        C_NAT_TO_SW,
        0,
        nat_to_sw_def,
        |a| vec![ty_nat(a)],
        register_godel_switch_sigs,
        mk_nat_to_sw_rhs,
    )?;

    let nat_to_sw_zero = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let sn = ty_sw_nat(tp.arena_mut());
        let nz = mk_nat_zero(tp.arena_mut());
        let sw_z = mk_sw_zero(tp.arena_mut());
        let vy = tp.arena_mut().mk_fvar(2, sn);
        let __sw_d167 = mk_sw_suc(tp.arena_mut(), vy);
        let step = mk_lam_many(tp.arena_mut(), &[(1, n), (2, sn)], __sw_d167);
        let u = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let lhs = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[v0]);
            let rhs = mk_nat_rec(tp.arena_mut(), sn, sw_z, step, v0);
            let s = tp.arena_mut().mk_eq_typed(sn, lhs, rhs);
            let r = tp.ref_thm_concl(nat_to_sw_unfold, s);
            tp.inst_term(r, vec![(0, n, nz)])
        };
        let nrz = {
            let tv0 = tp.arena_mut().ty_var(0);
            let a_a = tp.arena_mut().ty_fun(tv0, tv0);
            let fty = tp.arena_mut().ty_fun(n, a_a);
            let zz = tp.arena_mut().mk_fvar(0, tv0);
            let zf = tp.arena_mut().mk_fvar(1, fty);
            let lhs = mk_nat_rec(tp.arena_mut(), tv0, zz, zf, nz);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, zz);
            let r = tp.ref_thm_concl(na.nat_rec_zero, s);
            let rt = tp.inst_type(r, vec![(0, sn)]);
            let sn_sn = tp.arena_mut().ty_fun(sn, sn);
            let fty_c = tp.arena_mut().ty_fun(n, sn_sn);
            tp.inst_term(rt, vec![(0, sn, sw_z), (1, fty_c, step)])
        };
        tp.trans(u, nrz)
    })?;

    let nat_to_sw_suc = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let sn = ty_sw_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, n);
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let sw_z = mk_sw_zero(tp.arena_mut());
        let vy = tp.arena_mut().mk_fvar(2, sn);
        let __sw_d168 = mk_sw_suc(tp.arena_mut(), vy);
        let step = mk_lam_many(tp.arena_mut(), &[(1, n), (2, sn)], __sw_d168);
        let u_r = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let lhs = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[v0]);
            let rhs = mk_nat_rec(tp.arena_mut(), sn, sw_z, step, v0);
            let s = tp.arena_mut().mk_eq_typed(sn, lhs, rhs);
            tp.ref_thm_concl(nat_to_sw_unfold, s)
        };
        let u1 = tp.inst_term(u_r, vec![(0, n, sm)]);
        let nrs = {
            let tv0 = tp.arena_mut().ty_var(0);
            let a_a = tp.arena_mut().ty_fun(tv0, tv0);
            let fty = tp.arena_mut().ty_fun(n, a_a);
            let zz = tp.arena_mut().mk_fvar(0, tv0);
            let zf = tp.arena_mut().mk_fvar(1, fty);
            let zn = tp.arena_mut().mk_fvar(2, n);
            let szn = mk_nat_suc(tp.arena_mut(), zn);
            let lhs = mk_nat_rec(tp.arena_mut(), tv0, zz, zf, szn);
            let rec_n = mk_nat_rec(tp.arena_mut(), tv0, zz, zf, zn);
            let rhs = mk_app2(tp.arena_mut(), zf, zn, rec_n);
            let s = tp.arena_mut().mk_eq_typed(tv0, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_rec_suc, s);
            let rt = tp.inst_type(r, vec![(0, sn)]);
            let sn_sn = tp.arena_mut().ty_fun(sn, sn);
            let fty_c = tp.arena_mut().ty_fun(n, sn_sn);
            tp.inst_term(rt, vec![(0, sn, sw_z), (1, fty_c, step), (2, n, vm)])
        };
        let rec_m = mk_nat_rec(tp.arena_mut(), sn, sw_z, step, vm);
        let bt = tp.beta_n(step, &[vm, rec_m]);
        let u2 = tp.inst_term(u_r, vec![(0, n, vm)]);
        let sw_suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
        let __sw_d169 = tp.sym(u2);
        let back = tp.app_eq(sw_suc_c, __sw_d169);
        tp.trans_chain(&[u1, nrs, bt, back])
    })?;

    // nat_to_sw_add: NAT_TO_SW (m + k) = SW_ADD (NAT_TO_SW m) (NAT_TO_SW k)
    let nat_to_sw_add = admit_thm_gs(core, |tp| {
        let n = ty_nat(tp.arena_mut());
        let sn = ty_sw_nat(tp.arena_mut());
        let vm = tp.arena_mut().mk_fvar(0, n);
        let vk = tp.arena_mut().mk_fvar(1, n);
        let nz = mk_nat_zero(tp.arena_mut());
        let sw_z = mk_sw_zero(tp.arena_mut());
        let bundle = SwBundleSteps::unpack(tp, switch_gate_base.bundle_thm_hash);

        let __sw_d170 = mk_nat_add(tp.arena_mut(), vm, vk);
        let lhs = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[__sw_d170]);
        let __sw_d171 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[vm]);
        let __sw_d172 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[vk]);
        let rhs = mk_sw_add(tp.arena_mut(), __sw_d171, __sw_d172,);
        let eq = tp.arena_mut().mk_eq_typed(sn, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, n, eq);

        let n2s_c = tp.arena_mut().mk_const0(C_NAT_TO_SW);
        let sw_add_c = tp.arena_mut().mk_const0(C_SW_ADD);
        let sw_suc_c = tp.arena_mut().mk_const0(C_SW_SUC);
        let n2s_k = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[vk]);
        let r_n2sk = tp.refl(n2s_k);

        let base = {
            let __sw_d173 = ref_na_add_zl(tp, na, vk);
            let e1 = tp.app_eq(n2s_c, __sw_d173);
            let __sw_d174 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[nz]);
            let s_z = tp.arena_mut().mk_eq_typed(sn, __sw_d174, sw_z);
            let th_z = tp.ref_thm_concl(nat_to_sw_zero, s_z);
            let az = tp.inst_term(bundle.add_zero_l, vec![(1, sn, n2s_k)]);
            let __sw_d175 = tp.app2_eq(sw_add_c, th_z, r_n2sk);
            let e2 = tp.trans(__sw_d175, az);
            let __sw_d176 = tp.sym(e2);
            let eq0 = tp.trans(e1, __sw_d176);
            let b = tp.beta(pred, nz);
            tp.eq_mp_rev(b, eq0)
        };
        let step = {
            let vi = tp.arena_mut().mk_fvar(10, n);
            let si = mk_nat_suc(tp.arena_mut(), vi);
            let pi_app = tp.arena_mut().mk_app(pred, vi);
            let a_pi = tp.assume(pi_app);
            let __sw_d177 = tp.beta(pred, vi);
            let ih = tp.eq_mp(__sw_d177, a_pi);
            let __sw_d178 = ref_na_add_sl(tp, na, vi, vk);
            let e1 = tp.app_eq(n2s_c, __sw_d178);
            let ref_s = |tp: &mut TheoryProof<'_>, x: TermId| -> Step {
                let v0 = tp.arena_mut().mk_fvar(0, n);
                let __sw_d179 = mk_nat_suc(tp.arena_mut(), v0);
                let l0 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[__sw_d179]);
                let __sw_d180 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[v0]);
                let r0 = mk_sw_suc(tp.arena_mut(), __sw_d180);
                let s = tp.arena_mut().mk_eq_typed(sn, l0, r0);
                let r = tp.ref_thm_concl(nat_to_sw_suc, s);
                tp.inst_term(r, vec![(0, n, x)])
            };
            let __sw_d181 = mk_nat_add(tp.arena_mut(), vi, vk);
            let e2 = ref_s(tp, __sw_d181);
            let e3 = tp.app_eq(sw_suc_c, ih);
            let n2s_i = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[vi]);
            let asl = tp.inst_term(bundle.add_suc_l, vec![(0, sn, n2s_i), (1, sn, n2s_k)]);
            let e4 = tp.sym(asl);
            let __sw_d182 = ref_s(tp, vi);
            let __sw_d183 = tp.sym(__sw_d182);
            let e5 = tp.app2_eq(sw_add_c, __sw_d183, r_n2sk);
            let eq_s = tp.trans_chain(&[e1, e2, e3, e4, e5]);
            let b = tp.beta(pred, si);
            let psi = tp.eq_mp_rev(b, eq_s);
            let __sw_d184 = tp.disch(&l, pi_app, psi);
            tp.forall_intro(&l, 10, n, __sw_d184)
        };
        let ind = nat_ind_step(tp, &na.nl, pred, base, step);
        tp.forall_elim(&l, ind, vm)
    })?;

    // nat_to_sw_le: (LE a b) -> SW_LE (NAT_TO_SW a) (NAT_TO_SW b)
    let nat_to_sw_le = admit_thm_gs(core, |tp| {
        let bt = tp.arena().ty_bool();
        let n = ty_nat(tp.arena_mut());
        let sn = ty_sw_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, n);
        let vb = tp.arena_mut().mk_fvar(1, n);
        let h_le = mk_nat_le(tp.arena_mut(), va, vb);
        let a_le = tp.assume(h_le);
        let bundle = SwBundleSteps::unpack(tp, switch_gate_base.bundle_thm_hash);

        let le_u = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let vd = tp.arena_mut().mk_fvar(2, n);
            let lhs = mk_nat_le(tp.arena_mut(), v0, v1);
            let __sw_d185 = mk_nat_add(tp.arena_mut(), v0, vd);
            let eq = tp.arena_mut().mk_eq_typed(n, __sw_d185, v1);
            let rhs = mk_c_exists(tp.arena_mut(), 2, n, eq);
            let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_le_unfold, s);
            tp.inst_term(r, vec![(0, n, va), (1, n, vb)])
        };
        let ex_d = tp.eq_mp(le_u, a_le);
        let vd = tp.arena_mut().mk_fvar(10, n);
        let __sw_d186 = mk_nat_add(tp.arena_mut(), va, vd);
        let h_eqd = tp.arena_mut().mk_eq_typed(n, __sw_d186, vb);
        let a_eqd = tp.assume(h_eqd);
        let n2s_c = tp.arena_mut().mk_const0(C_NAT_TO_SW);
        let e1 = tp.app_eq(n2s_c, a_eqd);
        let add_h = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let __sw_d187 = mk_nat_add(tp.arena_mut(), v0, v1);
            let l0 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[__sw_d187]);
            let __sw_d188 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[v0]);
            let __sw_d189 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[v1]);
            let r0 = mk_sw_add(tp.arena_mut(), __sw_d188, __sw_d189);
            let s = tp.arena_mut().mk_eq_typed(sn, l0, r0);
            let r = tp.ref_thm_concl(nat_to_sw_add, s);
            tp.inst_term(r, vec![(0, n, va), (1, n, vd)])
        };
        let __sw_d190 = tp.sym(add_h);
        let sw_eq = tp.trans(__sw_d190, e1);
        let sw_a = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[va]);
        let sw_b = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[vb]);
        let sw_d = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[vd]);
        let le_i = tp.inst_term(bundle.le_from_add, vec![(0, sn, sw_a), (1, sn, sw_b), (2, sn, sw_d)]);
        let th_sw_le = bundle.mp(tp, le_i, sw_eq);
        let el = tp.exists_elim(&l, ex_d, 10, n, th_sw_le);
        tp.disch(&l, h_le, el)
    })?;

    // nat_to_sw_lt: (LT a b) -> SW_LT (NAT_TO_SW a) (NAT_TO_SW b)
    let nat_to_sw_lt = admit_thm_gs(core, |tp| {
        let bt = tp.arena().ty_bool();
        let n = ty_nat(tp.arena_mut());
        let sn = ty_sw_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, n);
        let vb = tp.arena_mut().mk_fvar(1, n);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let h_lt = mk_nat_lt(tp.arena_mut(), va, vb);
        let a_lt = tp.assume(h_lt);
        let bundle = SwBundleSteps::unpack(tp, switch_gate_base.bundle_thm_hash);

        let lt_u = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let sv0 = mk_nat_suc(tp.arena_mut(), v0);
            let lhs = mk_nat_lt(tp.arena_mut(), v0, v1);
            let rhs = mk_nat_le(tp.arena_mut(), sv0, v1);
            let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_lt_unfold, s);
            tp.inst_term(r, vec![(0, n, va), (1, n, vb)])
        };
        let le_sab = tp.eq_mp(lt_u, a_lt);
        let le_u = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let vd = tp.arena_mut().mk_fvar(2, n);
            let lhs = mk_nat_le(tp.arena_mut(), v0, v1);
            let a0d = mk_nat_add(tp.arena_mut(), v0, vd);
            let eq = tp.arena_mut().mk_eq_typed(n, a0d, v1);
            let rhs = mk_c_exists(tp.arena_mut(), 2, n, eq);
            let s = tp.arena_mut().mk_eq_typed(bt, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_le_unfold, s);
            tp.inst_term(r, vec![(0, n, sa), (1, n, vb)])
        };
        let ex_d = tp.eq_mp(le_u, le_sab);
        let vd = tp.arena_mut().mk_fvar(10, n);
        let sad_tm = mk_nat_add(tp.arena_mut(), sa, vd);
        let h_eqd = tp.arena_mut().mk_eq_typed(n, sad_tm, vb);
        let a_eqd = tp.assume(h_eqd);
        let add_sr = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let sv1 = mk_nat_suc(tp.arena_mut(), v1);
            let lhs = mk_nat_add(tp.arena_mut(), v0, sv1);
            let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
            let rhs = mk_nat_suc(tp.arena_mut(), a01);
            let s = tp.arena_mut().mk_eq_typed(n, lhs, rhs);
            let r = tp.ref_thm_concl(na.nat_add_suc_r, s);
            tp.inst_term(r, vec![(0, n, va), (1, n, vd)])
        };
        let add_sl = ref_na_add_sl(tp, na, va, vd);
        let s_asl = tp.sym(add_sl);
        let a_sd_eq_b = tp.trans_chain(&[add_sr, s_asl, a_eqd]);

        let n2s_c = tp.arena_mut().mk_const0(C_NAT_TO_SW);
        let e1 = tp.app_eq(n2s_c, a_sd_eq_b);
        let sd = mk_nat_suc(tp.arena_mut(), vd);
        let add_h = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let v1 = tp.arena_mut().mk_fvar(1, n);
            let a01 = mk_nat_add(tp.arena_mut(), v0, v1);
            let l0 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[a01]);
            let n0 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[v0]);
            let n1 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[v1]);
            let r0 = mk_sw_add(tp.arena_mut(), n0, n1);
            let s = tp.arena_mut().mk_eq_typed(sn, l0, r0);
            let r = tp.ref_thm_concl(nat_to_sw_add, s);
            tp.inst_term(r, vec![(0, n, va), (1, n, sd)])
        };
        let suc_h = {
            let v0 = tp.arena_mut().mk_fvar(0, n);
            let sv0 = mk_nat_suc(tp.arena_mut(), v0);
            let l0 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[sv0]);
            let n0 = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[v0]);
            let r0 = mk_sw_suc(tp.arena_mut(), n0);
            let s = tp.arena_mut().mk_eq_typed(sn, l0, r0);
            let r = tp.ref_thm_concl(nat_to_sw_suc, s);
            tp.inst_term(r, vec![(0, n, vd)])
        };
        let sw_a = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[va]);
        let sw_b = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[vb]);
        let sw_d = mk_c0(tp.arena_mut(), C_NAT_TO_SW, &[vd]);
        let sw_add_c = tp.arena_mut().mk_const0(C_SW_ADD);
        let r_swa = tp.refl(sw_a);
        let s_sh = tp.sym(suc_h);
        let s_ah = tp.sym(add_h);
        let app_s = tp.app2_eq(sw_add_c, r_swa, s_sh);
        let sw_eq = tp.trans_chain(&[app_s, s_ah, e1]);
        let lt_i = tp.inst_term(bundle.lt_from_add_suc, vec![(0, sn, sw_a), (1, sn, sw_b), (2, sn, sw_d)]);
        let th_sw_lt = bundle.mp(tp, lt_i, sw_eq);
        let el = tp.exists_elim(&l, ex_d, 10, n, th_sw_lt);
        tp.disch(&l, h_lt, el)
    })?;

    Ok(GodelSwitchHashes {
        switch_gate_base,
        core: ct,
        wb_incumbent_worker_def: wb_incumbent_worker.def_hash,
        wb_worker_a_def: wb_worker_a.def_hash,
        wb_worker_b_def: wb_worker_b.def_hash,
        wb_halt_policy_def: wb_halt_policy.def_hash,
        wb_pending_b_policy_def: wb_pending_b_policy.def_hash,
        wb_patch_a_def: wb_patch_a.def_hash,
        wb_patch_b_def: wb_patch_b.def_hash,
        wb_deployment_def: wb_deployment.def_hash,
        wb_snapshot_def,
        wb_snapshot_unfold,
        sm_base_worker_def: sm_base_worker.def_hash,
        sm_slow_worker_def: sm_slow_worker.def_hash,
        sm_unsafe_worker_def: sm_unsafe_worker.def_hash,
        sm_fast_worker_def: sm_fast_worker.def_hash,
        sm_fast_migrated_worker_def: sm_fast_migrated_worker.def_hash,
        sm_halt_policy_def: sm_halt_policy.def_hash,
        sm_flat_levin_policy_def: sm_flat_levin_policy.def_hash,
        sm_adaptive_levin_policy_def: sm_adaptive_levin_policy.def_hash,
        sm_slow_patch_def: sm_slow_patch.def_hash,
        sm_unsafe_patch_def: sm_unsafe_patch.def_hash,
        sm_fast_worker_patch_def: sm_fast_worker_patch.def_hash,
        sm_self_upgrade_patch_def: sm_self_upgrade_patch.def_hash,
        sm_bad_migration_patch_def: sm_bad_migration_patch.def_hash,
        sm_deployment_def: sm_deployment.def_hash,
        sm_snapshot_def,
        sm_valid_cert_def,
        wb_install_a_value,
        wb_continue_value,
        wrong_baseline_for_all_horizon,
        wrong_baseline_counterexample,
        wrong_baseline_tie_rejected,
        positive_self_modification_accepted,
        stale_snapshot_rejected,
        stale_cursor_rejected,
        stale_horizon_rejected,
        forged_cert_rejected,
        forged_bounds_cert_rejected,
        unverified_migration_rejected,
        single_sample_rollout_does_not_entail_dominance,
        frozen_baseline_does_not_entail_dominance,
        nat_to_sw_def,
        nat_to_sw_zero,
        nat_to_sw_suc,
        nat_to_sw_add,
        nat_to_sw_le,
        nat_to_sw_lt,
    })
}

// ============================================================================
// Complete Lean-to-HOL-W Inventory (56 Exported Definitions/Types + 23 Theorems)
// ============================================================================

/// Complete inventory of all 56 exported types and definitions in
/// `metatheory/Metatheory/GodelSwitch.lean` mapped to their conservative
/// HOL-W `DefType` / `DefConst` counterparts in `archive/theories/src/godel_switch.rs`.
pub const LEAN_GODEL_SWITCH_DEFINITION_INVENTORY: &[DefinitionInventoryEntry] = &[
    // 9 Data Types
    DefinitionInventoryEntry { lean_name: "Worker", lean_kind: "structure", holw_counterpart: "godel_switch::TY_WORKER + C_MK_WORKER / C_WORKER_*" },
    DefinitionInventoryEntry { lean_name: "SearchPolicy", lean_kind: "structure", holw_counterpart: "godel_switch::TY_SEARCH_POLICY + C_MK_POLICY / C_POLICY_*" },
    DefinitionInventoryEntry { lean_name: "PatchKind", lean_kind: "inductive", holw_counterpart: "godel_switch::TY_PATCH_KIND + C_PK_WORKER_UPGRADE / C_PK_POLICY_SELF_UPGRADE / C_PK_CASE" },
    DefinitionInventoryEntry { lean_name: "Patch", lean_kind: "structure", holw_counterpart: "godel_switch::TY_PATCH + C_MK_PATCH / C_PATCH_*" },
    DefinitionInventoryEntry { lean_name: "Snapshot", lean_kind: "structure", holw_counterpart: "godel_switch::TY_SNAPSHOT + C_MK_SNAPSHOT / C_SNAP_*" },
    DefinitionInventoryEntry { lean_name: "Deployment", lean_kind: "structure", holw_counterpart: "godel_switch::TY_DEPLOYMENT + C_MK_DEPLOYMENT / C_DEP_*" },
    DefinitionInventoryEntry { lean_name: "SwitchArm", lean_kind: "inductive", holw_counterpart: "godel_switch::TY_SWITCH_ARM + C_ARM_INSTALL_NOW / C_ARM_CONTINUE_CURRENT / C_ARM_CASE" },
    DefinitionInventoryEntry { lean_name: "SwitchDecision", lean_kind: "inductive", holw_counterpart: "godel_switch::TY_SWITCH_DECISION + C_DEC_ACCEPT / C_DEC_REJECT" },
    DefinitionInventoryEntry { lean_name: "SwitchCert", lean_kind: "structure", holw_counterpart: "godel_switch::TY_SWITCH_CERT + C_MK_SWITCH_CERT / C_CERT_*" },
    // 22 Core Definitions
    DefinitionInventoryEntry { lean_name: "mixNat", lean_kind: "def", holw_counterpart: "godel_switch::C_MIX_NAT" },
    DefinitionInventoryEntry { lean_name: "mixList", lean_kind: "def", holw_counterpart: "godel_switch::C_MIX_LIST" },
    DefinitionInventoryEntry { lean_name: "hashWorker", lean_kind: "def", holw_counterpart: "godel_switch::C_HASH_WORKER" },
    DefinitionInventoryEntry { lean_name: "hashPolicy", lean_kind: "def", holw_counterpart: "godel_switch::C_HASH_POLICY" },
    DefinitionInventoryEntry { lean_name: "snapshotId", lean_kind: "def", holw_counterpart: "godel_switch::C_SNAPSHOT_ID" },
    DefinitionInventoryEntry { lean_name: "patchHash", lean_kind: "def", holw_counterpart: "godel_switch::C_PATCH_HASH" },
    DefinitionInventoryEntry { lean_name: "computeCertDigest", lean_kind: "def", holw_counterpart: "godel_switch::C_COMPUTE_CERT_DIGEST" },
    DefinitionInventoryEntry { lean_name: "Deployment.effSwitchCheckCost", lean_kind: "def", holw_counterpart: "godel_switch::C_EFF_SWITCH_CHECK_COST" },
    DefinitionInventoryEntry { lean_name: "patchApplyCost", lean_kind: "def", holw_counterpart: "godel_switch::C_PATCH_APPLY_COST" },
    DefinitionInventoryEntry { lean_name: "PolicyWellFormed", lean_kind: "def", holw_counterpart: "godel_switch::C_POLICY_WELL_FORMED" },
    DefinitionInventoryEntry { lean_name: "policyWellFormedBool", lean_kind: "def", holw_counterpart: "godel_switch::C_POLICY_WELL_FORMED_BOOL" },
    DefinitionInventoryEntry { lean_name: "SafeMigrationAndBehavior", lean_kind: "def", holw_counterpart: "godel_switch::C_SAFE_MIGRATION_AND_BEHAVIOR" },
    DefinitionInventoryEntry { lean_name: "safePatchBool", lean_kind: "def", holw_counterpart: "godel_switch::C_SAFE_PATCH_BOOL" },
    DefinitionInventoryEntry { lean_name: "frozenJobs", lean_kind: "def", holw_counterpart: "godel_switch::C_FROZEN_JOBS" },
    DefinitionInventoryEntry { lean_name: "applyPatchState", lean_kind: "def", holw_counterpart: "godel_switch::C_APPLY_PATCH_STATE" },
    DefinitionInventoryEntry { lean_name: "applyPatchSnapshot", lean_kind: "def", holw_counterpart: "godel_switch::C_APPLY_PATCH_SNAPSHOT" },
    DefinitionInventoryEntry { lean_name: "evalRolloutFuel", lean_kind: "def", holw_counterpart: "godel_switch::C_EVAL_ROLLOUT_FUEL (via C_NAT_REC + C_EVAL_ROLLOUT_STEP)" },
    DefinitionInventoryEntry { lean_name: "evalRollout", lean_kind: "def", holw_counterpart: "godel_switch::C_EVAL_ROLLOUT" },
    DefinitionInventoryEntry { lean_name: "rolloutValue", lean_kind: "def", holw_counterpart: "godel_switch::C_ROLLOUT_VALUE" },
    DefinitionInventoryEntry { lean_name: "Authorize", lean_kind: "def", holw_counterpart: "godel_switch::C_AUTHORIZE" },
    DefinitionInventoryEntry { lean_name: "checkSwitch", lean_kind: "def", holw_counterpart: "godel_switch::C_CHECK_SWITCH" },
    DefinitionInventoryEntry { lean_name: "mkSwitchCert", lean_kind: "def", holw_counterpart: "godel_switch::C_MK_SWITCH_CERT_FN" },
    // 9 WrongBaselineExample Definitions
    DefinitionInventoryEntry { lean_name: "wbIncumbentWorker", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_INCUMBENT_WORKER" },
    DefinitionInventoryEntry { lean_name: "wbWorkerA", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_WORKER_A" },
    DefinitionInventoryEntry { lean_name: "wbWorkerB", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_WORKER_B" },
    DefinitionInventoryEntry { lean_name: "wbHaltPolicy", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_HALT_POLICY" },
    DefinitionInventoryEntry { lean_name: "wbPendingBPolicy", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_PENDING_B_POLICY" },
    DefinitionInventoryEntry { lean_name: "wbPatchA", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_PATCH_A" },
    DefinitionInventoryEntry { lean_name: "wbPatchB", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_PATCH_B" },
    DefinitionInventoryEntry { lean_name: "wbDeployment", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_DEPLOYMENT" },
    DefinitionInventoryEntry { lean_name: "wbSnapshot", lean_kind: "def", holw_counterpart: "godel_switch::C_WB_SNAPSHOT" },
    // 16 SelfModificationAndNegativeExamples Definitions
    DefinitionInventoryEntry { lean_name: "smBaseWorker", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_BASE_WORKER" },
    DefinitionInventoryEntry { lean_name: "smSlowWorker", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_SLOW_WORKER" },
    DefinitionInventoryEntry { lean_name: "smUnsafeWorker", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_UNSAFE_WORKER" },
    DefinitionInventoryEntry { lean_name: "smFastWorker", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_FAST_WORKER" },
    DefinitionInventoryEntry { lean_name: "smFastMigratedWorker", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_FAST_MIGRATED_WORKER" },
    DefinitionInventoryEntry { lean_name: "smHaltPolicy", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_HALT_POLICY" },
    DefinitionInventoryEntry { lean_name: "smFlatLevinPolicy", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_FLAT_LEVIN_POLICY" },
    DefinitionInventoryEntry { lean_name: "smAdaptiveLevinPolicy", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_ADAPTIVE_LEVIN_POLICY" },
    DefinitionInventoryEntry { lean_name: "smSlowPatch", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_SLOW_PATCH" },
    DefinitionInventoryEntry { lean_name: "smUnsafePatch", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_UNSAFE_PATCH" },
    DefinitionInventoryEntry { lean_name: "smFastWorkerPatch", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_FAST_WORKER_PATCH" },
    DefinitionInventoryEntry { lean_name: "smSelfUpgradePatch", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_SELF_UPGRADE_PATCH" },
    DefinitionInventoryEntry { lean_name: "smBadMigrationPatch", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_BAD_MIGRATION_PATCH" },
    DefinitionInventoryEntry { lean_name: "smDeployment", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_DEPLOYMENT" },
    DefinitionInventoryEntry { lean_name: "smSnapshot", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_SNAPSHOT" },
    DefinitionInventoryEntry { lean_name: "smValidCert", lean_kind: "def", holw_counterpart: "godel_switch::C_SM_VALID_CERT" },
];

/// Complete 1-to-1 mapping of all 23 exported theorems in
/// `metatheory/Metatheory/GodelSwitch.lean` to their checked HOL-W `.holb`
/// theorem hashes in `archive/theories/src/godel_switch.rs`.
pub fn godel_switch_inventory(h: &GodelSwitchHashes) -> Vec<TheoremInventoryEntry> {
    vec![
        TheoremInventoryEntry { index: 1, lean_name: "policyWellFormedBool_eq_true_iff", lean_section: "Core", holw_module: "godel_switch", holw_name: "policy_well_formed_bool_eq_true_iff", thm_hash: h.core.policy_well_formed_bool_eq_true_iff, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 2, lean_name: "safePatchBool_eq_true_iff", lean_section: "Core", holw_module: "godel_switch", holw_name: "safe_patch_bool_eq_true_iff", thm_hash: h.core.safe_patch_bool_eq_true_iff, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 3, lean_name: "evalRolloutFuel_eq_of_ge", lean_section: "Core", holw_module: "godel_switch", holw_name: "eval_rollout_fuel_eq_of_ge", thm_hash: h.core.eval_rollout_fuel_eq_of_ge, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 4, lean_name: "evalRollout_unfold", lean_section: "Core", holw_module: "godel_switch", holw_name: "eval_rollout_unfold", thm_hash: h.core.eval_rollout_unfold, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 5, lean_name: "checkSwitch_sound", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_sound", thm_hash: h.core.check_switch_sound, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 6, lean_name: "checkSwitch_reject_stale_snapshot", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_reject_stale_snapshot", thm_hash: h.core.check_switch_reject_stale_snapshot, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 7, lean_name: "checkSwitch_reject_stale_cursor", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_reject_stale_cursor", thm_hash: h.core.check_switch_reject_stale_cursor, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 8, lean_name: "checkSwitch_reject_stale_horizon", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_reject_stale_horizon", thm_hash: h.core.check_switch_reject_stale_horizon, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 9, lean_name: "checkSwitch_reject_patch_hash_mismatch", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_reject_patch_hash_mismatch", thm_hash: h.core.check_switch_reject_patch_hash_mismatch, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 10, lean_name: "checkSwitch_reject_forged_digest", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_reject_forged_digest", thm_hash: h.core.check_switch_reject_forged_digest, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 11, lean_name: "checkSwitch_reject_unverified_migration", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_reject_unverified_migration", thm_hash: h.core.check_switch_reject_unverified_migration, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 12, lean_name: "checkSwitch_reject_unsafe_patch", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_reject_unsafe_patch", thm_hash: h.core.check_switch_reject_unsafe_patch, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 13, lean_name: "checkSwitch_reject_tie_or_worse", lean_section: "Soundness & Rejection", holw_module: "godel_switch", holw_name: "check_switch_reject_tie_or_worse", thm_hash: h.core.check_switch_reject_tie_or_worse, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 14, lean_name: "wrong_baseline_for_all_horizon", lean_section: "WrongBaselineExample", holw_module: "godel_switch", holw_name: "wrong_baseline_for_all_horizon", thm_hash: h.wrong_baseline_for_all_horizon, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 15, lean_name: "wrong_baseline_counterexample", lean_section: "WrongBaselineExample", holw_module: "godel_switch", holw_name: "wrong_baseline_counterexample", thm_hash: h.wrong_baseline_counterexample, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 16, lean_name: "wrong_baseline_tie_rejected", lean_section: "WrongBaselineExample", holw_module: "godel_switch", holw_name: "wrong_baseline_tie_rejected", thm_hash: h.wrong_baseline_tie_rejected, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 17, lean_name: "positive_self_modification_accepted", lean_section: "SelfModificationAndNegativeExamples", holw_module: "godel_switch", holw_name: "positive_self_modification_accepted", thm_hash: h.positive_self_modification_accepted, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 18, lean_name: "stale_snapshot_rejected", lean_section: "SelfModificationAndNegativeExamples", holw_module: "godel_switch", holw_name: "stale_snapshot_rejected", thm_hash: h.stale_snapshot_rejected, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 19, lean_name: "stale_cursor_rejected", lean_section: "SelfModificationAndNegativeExamples", holw_module: "godel_switch", holw_name: "stale_cursor_rejected", thm_hash: h.stale_cursor_rejected, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 20, lean_name: "stale_horizon_rejected", lean_section: "SelfModificationAndNegativeExamples", holw_module: "godel_switch", holw_name: "stale_horizon_rejected", thm_hash: h.stale_horizon_rejected, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 21, lean_name: "forged_cert_rejected", lean_section: "SelfModificationAndNegativeExamples", holw_module: "godel_switch", holw_name: "forged_cert_rejected", thm_hash: h.forged_cert_rejected, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 22, lean_name: "forged_bounds_cert_rejected", lean_section: "SelfModificationAndNegativeExamples", holw_module: "godel_switch", holw_name: "forged_bounds_cert_rejected", thm_hash: h.forged_bounds_cert_rejected, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 23, lean_name: "unverified_migration_rejected", lean_section: "SelfModificationAndNegativeExamples", holw_module: "godel_switch", holw_name: "unverified_migration_rejected", thm_hash: h.unverified_migration_rejected, premise_layer: PremiseLayer::MathematicalTheory },
    ]
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use holw_core::core::Core;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;

    use super::{
        admit_godel_switch_core_theorems, admit_godel_switch_model, admit_godel_switch_theory,
        admit_nat_arith, admit_switch_gate_base, admit_switch_gate_instance,
        godel_switch_inventory, verify_switch_gate_claim, SwitchGateInstanceParams,
        LEAN_GODEL_SWITCH_DEFINITION_INVENTORY,
    };

    #[test]
    fn godel_switch_full_theory_admits_all_23_lean_theorems_and_replays_from_genesis() {
        let dir = std::env::temp_dir().join(format!(
            "wrela_pr21_godel_switch_theory_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let mut core = Core::open(&dir).expect("open temp CAS");
        let t0 = Instant::now();
        let h1 = admit_godel_switch_theory(&mut core).expect("admit_godel_switch_theory");
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        let h2 = admit_godel_switch_theory(&mut core).expect("idempotent full theory");

        assert_eq!(LEAN_GODEL_SWITCH_DEFINITION_INVENTORY.len(), 56);
        let inv1 = godel_switch_inventory(&h1);
        let inv2 = godel_switch_inventory(&h2);
        assert_eq!(inv1.len(), 23);
        assert_eq!(inv1, inv2);

        // Verify all 23 Lean theorems + archive-native theorems have empty hyps and foundational axioms only
        for entry in &inv1 {
            let thm = core.kernel().get_thm(&entry.thm_hash).expect("thm in kernel");
            assert!(thm.hyps.is_empty(), "non-empty hyps for {}", entry.lean_name);
            let le = core.by_thm(&entry.thm_hash).expect("ledger entry");
            assert_eq!(
                le.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
                0,
                "disallowed axioms {:?} for {}",
                le.used_axioms,
                entry.lean_name
            );
        }
        for &extra in &[
            h1.core.switch_strict_improvement,
            h1.core.switch_gate_optimal,
            h1.single_sample_rollout_does_not_entail_dominance,
            h1.frozen_baseline_does_not_entail_dominance,
            h1.nat_to_sw_le,
            h1.nat_to_sw_lt,
        ] {
            let thm = core.kernel().get_thm(&extra).expect("extra thm in kernel");
            assert!(thm.hyps.is_empty());
            let le = core.by_thm(&extra).expect("extra ledger entry");
            assert_eq!(le.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        // Clean-slate genesis replay from disk CAS!
        drop(core);
        let replayed = Core::replay(&dir).expect("clean-slate Core::replay");
        for entry in &inv1 {
            assert!(
                replayed.kernel().get_thm(&entry.thm_hash).is_some(),
                "replayed kernel missing {}",
                entry.lean_name
            );
        }
        assert!(replayed
            .kernel()
            .get_thm(&h1.single_sample_rollout_does_not_entail_dominance)
            .is_some());
        assert!(replayed
            .kernel()
            .get_thm(&h1.frozen_baseline_does_not_entail_dominance)
            .is_some());
        println!(
            "admit_godel_switch_theory (23 Lean + archive-native theorems + disk replay) passed in {ms:.3} ms"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn godel_switch_core_theorems_admit_cleanly() {
        let mut core = Core::in_memory();
        let t0 = Instant::now();
        let c1 = admit_godel_switch_core_theorems(&mut core)
            .expect("admit_godel_switch_core_theorems");
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        let c2 = admit_godel_switch_core_theorems(&mut core).expect("idempotent core thms");
        assert_eq!(c1.eval_rollout_unfold, c2.eval_rollout_unfold);
        assert_eq!(c1.check_switch_sound, c2.check_switch_sound);
        assert_eq!(c1.switch_gate_optimal, c2.switch_gate_optimal);
        println!("admit_godel_switch_core_theorems passed in {ms:.3} ms");
    }

    #[test]
    fn godel_switch_model_admits_cleanly() {
        let mut core = Core::in_memory();
        let t0 = Instant::now();
        let m1 = admit_godel_switch_model(&mut core).expect("admit_godel_switch_model");
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        let m2 = admit_godel_switch_model(&mut core).expect("idempotent model");
        assert_eq!(m1.mix_list_inj_acc, m2.mix_list_inj_acc);
        assert_eq!(m1.check_switch_unfold, m2.check_switch_unfold);
        println!("admit_godel_switch_model passed in {ms:.3} ms");
    }

    #[test]
    fn nat_arith_admits_all_theorems() {
        let mut core = Core::in_memory();
        let t0 = Instant::now();
        let h1 = admit_nat_arith(&mut core).expect("admit_nat_arith");
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        let h2 = admit_nat_arith(&mut core).expect("idempotent admit_nat_arith");
        assert_eq!(h1.nat_mod_mul_compat, h2.nat_mod_mul_compat);
        assert_eq!(h1.list_nth_cons_suc, h2.list_nth_cons_suc);
        println!("admit_nat_arith passed in {ms:.3} ms");
    }

    #[test]
    fn fast_switch_gate_base_and_instance_admit_and_verify() {
        let mut core = Core::in_memory();
        let t0 = Instant::now();
        let base = admit_switch_gate_base(&mut core).expect("admit switch gate base");
        let base_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let base2 = admit_switch_gate_base(&mut core).expect("idempotent base");
        assert_eq!(base, base2);

        let params = SwitchGateInstanceParams {
            prev_snapshot_id: [1u8; 32],
            prev_module_hash: [2u8; 32],
            prev_policy_hash: [3u8; 32],
            candidate_module_hash: [4u8; 32],
            patch_hash: [5u8; 32],
            cert_digest: [6u8; 32],
            search_cursor: 31,
            remaining_horizon: 4_000_000,
            check_overhead_fuel: 64,
            install_apply_cost: 1_309_487,
            continue_search_cost: 1_115_408,
            proven_install_lower_bound: 5471,
            proven_continue_upper_bound: 1620,
            install_now_value: 5471,
            continue_current_value: 1620,
            migration_verified: true,
            is_policy_self_upgrade: false,
        };
        let t1 = Instant::now();
        let thm_hash = admit_switch_gate_instance(&mut core, &params).expect("admit instance");
        let inst_ms = t1.elapsed().as_secs_f64() * 1000.0;
        verify_switch_gate_claim(&core, &params, thm_hash).expect("verify instance");
        println!("SwitchGateBase cold={base_ms:.3} ms | instance={inst_ms:.3} ms");

        // Negative: tie rejected
        let mut tie = params;
        tie.proven_install_lower_bound = 1620;
        tie.install_now_value = 1620;
        assert!(admit_switch_gate_instance(&mut core, &tie).is_err());

        // Negative: tampered param fails verification against admitted thm_hash
        let mut tampered = params;
        tampered.remaining_horizon -= 1;
        assert!(verify_switch_gate_claim(&core, &tampered, thm_hash).is_err());
    }
}
