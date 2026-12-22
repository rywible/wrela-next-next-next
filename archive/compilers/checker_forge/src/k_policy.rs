#![forbid(unsafe_code)]

//! Stage 4 PR-50b: Genuine, non-vacuous, Phase-2-verified `ChkISA` policy
//! activation checker `K_policy` over the REAL `specs/policy/policy_laws.hol`
//! (`0x301A_0000..=0x301A_0100`, 816-byte `S_cur`/`S_new`, 128-byte
//! `H_policy`/`H_contract`).
//!
//! Architecture:
//! 1. Loads and admits ALL 105 real `DefConst` definitions verbatim from
//!    `specs/policy/policy_laws.hol` (`holw_sdk::v2::parse_hol_v2(src, true)`).
//!    NEVER redefines any `0x301A_xxxx` constant!
//! 2. Proves and admits a mandatory `0x07` non-vacuity disproof on real
//!    `0x301A_0100`: `⊢ ¬(ActivateAuthorized h_pol h_con s_cur bad_s_new)`.
//! 3. Compiles `K_policy` (`CheckIR -> ChkISA`) that verifies `sig ++ ctx`,
//!    parses `(h_pol, h_con, s_cur, s_new)` directly from the claim bytes into
//!    scratch RAM (`>= MAX_CHK_ENV`), and checks ALL 7 real `policy_laws.hol`
//!    clauses (`0x301a0081..=0x301a0087`) via `ChkISA` `EQ`/`LTU`/`JZ -> HALT 0`
//!    (with `HALT 2` Fallback for non-policy claims).
//! 4. Synthesizes a genuine Phase-2 backward Hoare `C_CF_SAFE` soundness proof
//!    from `HALT 1` through all 7 clause checks -> `reflected_hol` ->
//!    `rh_close_prov_holw` -> `C_PROV_HOLW_V2 p` -> `soundness_template(&code)`.
//!
//! Zero external crates, zero `unsafe`, zero `unwrap`/`expect`/`panic!` in `src/`.

use std::collections::HashMap;
use std::path::Path;

use archive_theories::logic::{
    mk_app2, mk_app3, mk_c_cond, mk_c_exists, mk_c_forall, mk_c_not, mk_c_or, mk_lam, mk_lam_many,
    ty_pair, Step, TheoryArena, TheoryProof, C_COND, C_EXISTS, C_FALSE, C_FORALL, C_NOT, C_OR,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, list_cons_inj_step, list_induction_step, mk_append, mk_cons,
    mk_list_fold, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat, C_APPEND, C_CONS, C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_byte_to_nat, mk_htm_app, mk_htm_const, mk_list_len, mk_nat_add, mk_nat_div,
    mk_nat_le, mk_nat_lit, mk_nat_lt, mk_nat_mod, mk_nat_mul, mk_nat_pow2, mk_nat_rec, mk_nat_sub,
    mk_nat_to_byte, mk_nib_const, mk_nib_to_nat, ty_byte, ty_bytes_v2, ty_htm, ty_hty, ty_nib,
    C_B8, C_BCONS, C_BNIL, C_BYTE_TO_NAT, C_LIST_LEN, C_N16, C_N2, C_N4, C_N8, C_NAT_ADD,
    C_NAT_LE, C_NAT_LT, C_NAT_MUL, C_NIB_BASE, C_NIB_TO_NAT, C_POW2_8,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId, CONST_CHOICE, CONST_EQ};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    encode_pkg, legacy_term_to_v2, legacy_type_to_v2, parse_hol_v2, HolV2Form, V2Term, V2Type,
};
use holw_sdk::{mk_c_and, mk_c_imp, C_AND, C_IMP, C_TRUE};

use crate::hoare::CheckerForgeBundle;
use crate::ir::{BinOpKind, IrBuilder, LoopInvHol, MemWidth, ReturnCode, VarId};
use crate::lower::{lower_check_ir, CompiledChecker};
use crate::pkg_reader::{OFF_CLAIM_LEN, OFF_PKG_START, SCRATCH_REGION_0};
use crate::synth::{emit_check_bytes_exact_chunked, CheckBytesSpec};
use crate::num_lemmas::{lookup_const_def_thm, lookup_thm_concl};
use crate::proof_helpers::{
    admit_def, admit_tp, dest_app_res, dest_eq_res, nat_induction_step, nat_suc_inj_step,
    nat_suc_neq_zero_step,
};
use crate::vm_lemmas::register_cf_vm_sigs;

// ============================================================================
// 1. Real `specs/policy/policy_laws.hol` Constants (`0x301A_0000..=0x301A_0100`)
// ============================================================================

pub const C_POL_TRUE: u32 = 0x301A_0000;
pub const C_POL_FALSE: u32 = 0x301A_0001;
pub const C_POL_AND: u32 = 0x301A_0002;
pub const C_POL_IMP: u32 = 0x301A_0003;
pub const C_POL_NOT: u32 = 0x301A_0004;
pub const C_POL_FORALL: u32 = 0x301A_0005;
pub const C_POL_EXISTS: u32 = 0x301A_0006;
pub const C_POL_OR: u32 = 0x301A_0007;
pub const C_POL_IFF: u32 = 0x301A_0008;
pub const C_POL_COND: u32 = 0x301A_0009;
pub const C_POL_FST: u32 = 0x301A_000A;
pub const C_POL_SND: u32 = 0x301A_000B;
pub const C_POL_U16_LE: u32 = 0x301A_000F;

pub const C_POL_LE: u32 = 0x301A_0010;
pub const C_POL_LT: u32 = 0x301A_0011;
pub const C_POL_ADD: u32 = 0x301A_0012;
pub const C_POL_SUB: u32 = 0x301A_0013;
pub const C_POL_MUL: u32 = 0x301A_0014;
pub const C_POL_POW2: u32 = 0x301A_0015;
pub const C_POL_DIV: u32 = 0x301A_0016;
pub const C_POL_MOD: u32 = 0x301A_0017;
pub const C_POL_MAX: u32 = 0x301A_0018;
pub const C_POL_ABS_DIFF: u32 = 0x301A_0019;
pub const C_POL_ONE: u32 = 0x301A_001A;
pub const C_POL_N4: u32 = 0x301A_001B;
pub const C_POL_N5: u32 = 0x301A_001C;
pub const C_POL_N8: u32 = 0x301A_001D;
pub const C_POL_N128: u32 = 0x301A_001E;
pub const C_POL_N816: u32 = 0x301A_001F;
pub const C_POL_N10000: u32 = 0x301A_0020;
pub const C_POL_N65536: u32 = 0x301A_0021;

pub const C_POL_DYADIC_LE: u32 = 0x301A_0022;
pub const C_POL_DYADIC_ADD_EQ: u32 = 0x301A_0023;
pub const C_POL_DYADIC_ADD_LE: u32 = 0x301A_0024;
pub const C_POL_ROLLOUT_DOM: u32 = 0x301A_0025;
pub const C_POL_METRIC_DOM: u32 = 0x301A_0026;
pub const C_POL_ROLLOUT_RATIO: u32 = 0x301A_0027;

pub const C_POL_BAPP: u32 = 0x301A_0030;
pub const C_POL_BLEN: u32 = 0x301A_0031;
pub const C_POL_BSLICE_REL: u32 = 0x301A_0032;
pub const C_POL_BSLICE: u32 = 0x301A_0033;
pub const C_POL_BALL_ZERO: u32 = 0x301A_0034;
pub const C_POL_LE64_OF_8: u32 = 0x301A_0035;
pub const C_POL_READ_LE64: u32 = 0x301A_0036;
pub const C_POL_MAGIC: u32 = 0x301A_0037;

pub const C_POL_CLAUSE_1: u32 = 0x301A_0081;
pub const C_POL_CLAUSE_2: u32 = 0x301A_0082;
pub const C_POL_CLAUSE_3: u32 = 0x301A_0083;
pub const C_POL_CLAUSE_4: u32 = 0x301A_0084;
pub const C_POL_CLAUSE_5: u32 = 0x301A_0085;
pub const C_POL_CLAUSE_6: u32 = 0x301A_0086;
pub const C_POL_CLAUSE_7: u32 = 0x301A_0087;
pub const C_ACTIVATE_AUTHORIZED: u32 = 0x301A_0100;

/// Length of `H_policy` and `H_contract` in bytes (`0x301a001e`).
pub const POLICY_HASH_LEN: usize = 128;
/// Length of `S_cur` and `S_new` in bytes (`0x301a001f`).
pub const POLICY_STATE_LEN: usize = 816;
/// 8-byte state magic (`0x301a0037`).
pub const POLICY_MAGIC: &[u8; 8] = b"WRELAPV2";

// ============================================================================
// 2. 816-Byte `PolicyStateV2` Encoder & Test Vector Builders
// ============================================================================

/// Structured 816-byte `WRELAPV2` policy activation state vector matching
/// `specs/policy/policy_laws.hol` (`0x301a0040..=0x301a0074`) byte for byte.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyStateV2 {
    pub magic: [u8; 8],             // [0..8)
    pub epoch: u64,                 // [8..16)   0x301a0048
    pub state_hash: [u8; 64],       // [16..80)  0x301a0040
    pub prev_state_hash: [u8; 64],  // [80..144) 0x301a0041
    pub policy_hash_64: [u8; 64],   // [144..208) 0x301a0042
    pub contract_hash_64: [u8; 64], // [208..272) 0x301a0043
    pub candidate_hash: [u8; 64],   // [272..336) 0x301a0044
    pub heldout_hash: [u8; 64],     // [336..400) 0x301a0045
    pub tcb_lock_hash: [u8; 64],    // [400..464) 0x301a0046
    pub chain_counter: u64,         // [464..472) 0x301a0049
    pub is_upgrade: u64,            // [472..480) 0x301a004a (0=cold_install, 1=ProvedUpgrade)
    pub is_override: u64,           // [480..488) 0x301a004b (0 or 1)
    pub chain_verified: u64,        // [488..496) 0x301a004c (=1)
    pub cold_flag_1: u64,           // [496..504) 0x301a004d
    pub cold_flag_2: u64,           // [504..512) 0x301a004e
    pub mig_flag_1: u64,            // [512..520) 0x301a004f (=1)
    pub mig_flag_2: u64,            // [520..528) 0x301a0050 (=1)
    pub step_count: u64,            // [528..536) 0x301a0051 (0 < step_count <= step_budget)
    pub step_budget: u64,           // [536..544) 0x301a0052
    pub upg_flag_1: u64,            // [544..552) 0x301a0053
    pub upg_lt_lhs: u64,            // [552..560) 0x301a0054
    pub upg_lt_rhs: u64,            // [560..568) 0x301a0055
    pub upg_flag_2: u64,            // [568..576) 0x301a0056
    pub upg_flag_3: u64,            // [576..584) 0x301a0057
    pub upg_flag_4: u64,            // [584..592) 0x301a0058
    pub upg_le_lhs: u64,            // [592..600) 0x301a0059
    pub upg_le_rhs: u64,            // [600..608) 0x301a005a (unchanged)
    pub min_alpha_exp: u64,         // [608..616) 0x301a005b (unchanged)
    pub delta_min: u64,             // [616..624) 0x301a005c (unchanged)
    pub v_lo: u64,                  // [624..632) 0x301a005d
    pub v_hi: u64,                  // [632..640) 0x301a005e
    pub bps_margin: u64,            // [640..648) 0x301a005f
    pub metric_a4: u64,             // [648..656) 0x301a0060
    pub metric_a4_den: u64,         // [656..664) 0x301a0061
    pub metric_a3: u64,             // [664..672) 0x301a0062
    pub metric_a2_den: u64,         // [672..680) 0x301a0063
    pub metric_a2: u64,             // [680..688) 0x301a0064
    pub metric_a1: u64,             // [688..696) 0x301a0065
    pub rollout_samples: u64,       // [696..704) 0x301a0066
    pub rollout_hi: u64,            // [704..712) 0x301a0067
    pub rollout_lo: u64,            // [712..720) 0x301a0068
    pub rollout_err: u64,           // [720..728) 0x301a0069 (=0)
    pub cum_risk_num: u64,          // [728..736) 0x301a006a
    pub cum_risk_exp: u64,          // [736..744) 0x301a006b
    pub step_risk_num: u64,         // [744..752) 0x301a006c
    pub step_risk_exp: u64,         // [752..760) 0x301a006d
    pub budget_risk_num: u64,       // [760..768) 0x301a006e (unchanged)
    pub budget_risk_exp: u64,       // [768..776) 0x301a006f (unchanged)
    pub tamper_flag_0: u64,         // [776..784) 0x301a0070 (=0)
    pub tamper_flag_1: u64,         // [784..792) 0x301a0071 (=0)
    pub tamper_flag_2: u64,         // [792..800) 0x301a0072 (=0)
    pub override_ack: u64,          // [800..808) 0x301a0073 (=1 if is_override=1)
    pub ref_thm_iso_flag: u64,      // [808..816) 0x301a0074 (=0)
}

impl PolicyStateV2 {
    /// Encodes this state vector into its canonical 816-byte representation.
    pub fn encode(&self) -> [u8; POLICY_STATE_LEN] {
        let mut out = [0u8; POLICY_STATE_LEN];
        out[0..8].copy_from_slice(&self.magic);
        out[8..16].copy_from_slice(&self.epoch.to_le_bytes());
        out[16..80].copy_from_slice(&self.state_hash);
        out[80..144].copy_from_slice(&self.prev_state_hash);
        out[144..208].copy_from_slice(&self.policy_hash_64);
        out[208..272].copy_from_slice(&self.contract_hash_64);
        out[272..336].copy_from_slice(&self.candidate_hash);
        out[336..400].copy_from_slice(&self.heldout_hash);
        out[400..464].copy_from_slice(&self.tcb_lock_hash);
        let words: [u64; 44] = [
            self.chain_counter,
            self.is_upgrade,
            self.is_override,
            self.chain_verified,
            self.cold_flag_1,
            self.cold_flag_2,
            self.mig_flag_1,
            self.mig_flag_2,
            self.step_count,
            self.step_budget,
            self.upg_flag_1,
            self.upg_lt_lhs,
            self.upg_lt_rhs,
            self.upg_flag_2,
            self.upg_flag_3,
            self.upg_flag_4,
            self.upg_le_lhs,
            self.upg_le_rhs,
            self.min_alpha_exp,
            self.delta_min,
            self.v_lo,
            self.v_hi,
            self.bps_margin,
            self.metric_a4,
            self.metric_a4_den,
            self.metric_a3,
            self.metric_a2_den,
            self.metric_a2,
            self.metric_a1,
            self.rollout_samples,
            self.rollout_hi,
            self.rollout_lo,
            self.rollout_err,
            self.cum_risk_num,
            self.cum_risk_exp,
            self.step_risk_num,
            self.step_risk_exp,
            self.budget_risk_num,
            self.budget_risk_exp,
            self.tamper_flag_0,
            self.tamper_flag_1,
            self.tamper_flag_2,
            self.override_ack,
            self.ref_thm_iso_flag,
        ];
        for (i, w) in words.iter().enumerate() {
            let off = 464 + i * 8;
            out[off..off + 8].copy_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Builds a valid genesis state `S_0`, cold-install state `S_1`, and
    /// `ProvedUpgrade` state `S_2` for `(h_pol, h_con)` satisfying ALL 7 real
    /// `specs/policy/policy_laws.hol` clauses (`0x301a0081..=0x301a0087`).
    pub fn sample_chain(
        h_pol: &[u8; POLICY_HASH_LEN],
        h_con: &[u8; POLICY_HASH_LEN],
    ) -> (Self, Self, Self) {
        let mut pol64 = [0u8; 64];
        pol64.copy_from_slice(&h_pol[..64]);
        let mut con64 = [0u8; 64];
        con64.copy_from_slice(&h_con[..64]);
        let heldout = [0x45u8; 64];
        let tcb = [0x46u8; 64];
        let sh0 = [0x10u8; 64];
        let sh1 = [0x11u8; 64];
        let sh2 = [0x12u8; 64];

        let s0 = Self {
            magic: *POLICY_MAGIC,
            epoch: 0,
            state_hash: sh0,
            prev_state_hash: [0u8; 64],
            policy_hash_64: pol64,
            contract_hash_64: con64,
            candidate_hash: [0x20u8; 64],
            heldout_hash: heldout,
            tcb_lock_hash: tcb,
            chain_counter: 0,
            is_upgrade: 0,
            is_override: 0,
            chain_verified: 1,
            cold_flag_1: 1,
            cold_flag_2: 1,
            mig_flag_1: 1,
            mig_flag_2: 1,
            step_count: 1,
            step_budget: 10,
            upg_flag_1: 0,
            upg_lt_lhs: 0,
            upg_lt_rhs: 0,
            upg_flag_2: 0,
            upg_flag_3: 0,
            upg_flag_4: 0,
            upg_le_lhs: 0,
            upg_le_rhs: 100,
            min_alpha_exp: 4,
            delta_min: 5,
            v_lo: 200,
            v_hi: 100,
            bps_margin: 100,
            metric_a4: 90,
            metric_a4_den: 10,
            metric_a3: 100,
            metric_a2_den: 20,
            metric_a2: 80,
            metric_a1: 120,
            rollout_samples: 10,
            rollout_hi: 20,
            rollout_lo: 10,
            rollout_err: 0,
            cum_risk_num: 0,
            cum_risk_exp: 8,
            step_risk_num: 0,
            step_risk_exp: 8,
            budget_risk_num: 32,
            budget_risk_exp: 8,
            tamper_flag_0: 0,
            tamper_flag_1: 0,
            tamper_flag_2: 0,
            override_ack: 0,
            ref_thm_iso_flag: 0,
        };

        let mut s1 = s0.clone();
        s1.epoch = 1;
        s1.state_hash = sh1;
        s1.prev_state_hash = sh0;
        s1.candidate_hash = [0x21u8; 64];
        s1.chain_counter = 1;
        s1.is_upgrade = 0;
        s1.cold_flag_1 = 1;
        s1.cold_flag_2 = 1;
        s1.step_risk_num = 0;
        s1.step_risk_exp = 8;
        s1.cum_risk_num = 0;
        s1.cum_risk_exp = 8;

        let mut s2 = s1.clone();
        s2.epoch = 2;
        s2.state_hash = sh2;
        s2.prev_state_hash = sh1;
        s2.candidate_hash = [0x22u8; 64];
        s2.chain_counter = 2;
        s2.is_upgrade = 1;
        s2.is_override = 0;
        s2.upg_flag_1 = 1;
        s2.upg_lt_lhs = 10;
        s2.upg_lt_rhs = 20;
        s2.upg_flag_2 = 1;
        s2.upg_flag_3 = 1;
        s2.upg_flag_4 = 1;
        s2.upg_le_lhs = 50;
        s2.step_risk_num = 1;
        s2.step_risk_exp = 8;
        s2.cum_risk_num = 1;
        s2.cum_risk_exp = 8;

        (s0, s1, s2)
    }
}

// ============================================================================
// 3. Verbatim Loader for REAL `specs/policy/policy_laws.hol` (105 DefConsts)
// ============================================================================

/// Result of admitting the 105 real `DefConst` definitions from
/// `specs/policy/policy_laws.hol` verbatim into `Core`.
#[derive(Debug, Clone)]
pub struct AdmittedPolicyLaws {
    pub def_count: usize,
    pub def_thms: HashMap<u32, Hash>,
}

fn lower_v2_type(a: &mut HolArena, ty: &V2Type) -> TypeId {
    match ty {
        V2Type::Var(v) => a.ty_var(*v),
        V2Type::App(ctor, args) => {
            let tids: Vec<TypeId> = args.iter().map(|arg| lower_v2_type(a, arg)).collect();
            let mapped = match *ctor {
                holw_sdk::v2::V2_TY_BOOL => holw_core::hol::TY_BOOL,
                holw_sdk::v2::V2_TY_FUN => holw_core::hol::TY_FUN,
                holw_sdk::v2::V2_TY_IND => holw_core::hol::CONST_IND_TYPE_ID,
                other => other,
            };
            a.ty_app(mapped, tids)
        }
    }
}

fn lower_v2_term(a: &mut HolArena, tm: &V2Term) -> TermId {
    match tm {
        V2Term::BVar(idx, ty) => {
            let tid = lower_v2_type(a, ty);
            a.mk_bvar(*idx, tid)
        }
        V2Term::FVar(id, ty) => {
            let tid = lower_v2_type(a, ty);
            a.mk_fvar(*id, tid)
        }
        V2Term::Const(ext, ty_args) => {
            let tids: Vec<TypeId> = ty_args.iter().map(|arg| lower_v2_type(a, arg)).collect();
            let mapped = match *ext {
                holw_sdk::v2::V2_CONST_EQ => CONST_EQ,
                holw_sdk::v2::V2_CONST_CHOICE => CONST_CHOICE,
                other => other,
            };
            a.mk_const(mapped, tids)
        }
        V2Term::App(f, x) => {
            let ft = lower_v2_term(a, f);
            let xt = lower_v2_term(a, x);
            a.mk_app(ft, xt)
        }
        V2Term::Abs(ty, body) => {
            let tid = lower_v2_type(a, ty);
            let bt = lower_v2_term(a, body);
            a.mk_abs(tid, bt)
        }
    }
}

/// Registers the `0x301A_0000..=0x301A_0100` `policy_laws.hol` constant signatures
/// into a `TheoryArena` (alongside all `CheckerForge` / `prov_holw_v2` signatures).
pub fn register_policy_laws_sigs(a: &mut TheoryArena) {
    register_cf_vm_sigs(a);
    let b = a.arena.ty_bool();
    let t0 = a.arena.ty_var(0);
    let t1 = a.arena.ty_var(1);
    let nat = ty_nat(&mut a.arena);
    let byte = ty_byte(&mut a.arena);
    let bytes = ty_bytes_v2(&mut a.arena);

    let b_b = a.arena.ty_fun(b, b);
    let b_b_b = a.arena.ty_fun(b, b_b);
    let pred0 = a.arena.ty_fun(t0, b);
    let quant0 = a.arena.ty_fun(pred0, b);
    let cond0 = {
        let t0_t0 = a.arena.ty_fun(t0, t0);
        let t0_t0_t0 = a.arena.ty_fun(t0, t0_t0);
        a.arena.ty_fun(b, t0_t0_t0)
    };
    let pair01 = ty_pair(&mut a.arena, t0, t1);
    let fst_ty = a.arena.ty_fun(pair01, t0);
    let snd_ty = a.arena.ty_fun(pair01, t1);
    let u16_ty = {
        let bn = a.arena.ty_fun(byte, nat);
        a.arena.ty_fun(byte, bn)
    };
    let nat_nat_b = {
        let nb = a.arena.ty_fun(nat, b);
        a.arena.ty_fun(nat, nb)
    };
    let nat_nat_nat = {
        let nn = a.arena.ty_fun(nat, nat);
        a.arena.ty_fun(nat, nn)
    };
    let nat_nat = a.arena.ty_fun(nat, nat);
    let mut nat4_b = b;
    for _ in 0..4 {
        nat4_b = a.arena.ty_fun(nat, nat4_b);
    }
    let mut nat5_b = b;
    for _ in 0..5 {
        nat5_b = a.arena.ty_fun(nat, nat5_b);
    }
    let mut nat6_b = b;
    for _ in 0..6 {
        nat6_b = a.arena.ty_fun(nat, nat6_b);
    }
    let bytes_bytes_bytes = {
        let bb = a.arena.ty_fun(bytes, bytes);
        a.arena.ty_fun(bytes, bb)
    };
    let bytes_nat = a.arena.ty_fun(bytes, nat);
    let bytes_b = a.arena.ty_fun(bytes, b);
    let bytes_bytes = a.arena.ty_fun(bytes, bytes);
    let bytes_bytes_b = a.arena.ty_fun(bytes, bytes_b);
    let mut bytes4_b = b;
    for _ in 0..4 {
        bytes4_b = a.arena.ty_fun(bytes, bytes4_b);
    }
    let bslice_rel_ty = {
        let t1 = a.arena.ty_fun(bytes, b);
        let t2 = a.arena.ty_fun(nat, t1);
        let t3 = a.arena.ty_fun(nat, t2);
        a.arena.ty_fun(bytes, t3)
    };
    let bslice_ty = {
        let t1 = a.arena.ty_fun(nat, bytes);
        let t2 = a.arena.ty_fun(nat, t1);
        a.arena.ty_fun(bytes, t2)
    };
    let read_le64_ty = {
        let t1 = a.arena.ty_fun(nat, nat);
        a.arena.ty_fun(bytes, t1)
    };

    let entries: &[(u32, u16, TypeId)] = &[
        (C_POL_TRUE, 0, b),
        (C_POL_FALSE, 0, b),
        (C_POL_AND, 0, b_b_b),
        (C_POL_IMP, 0, b_b_b),
        (C_POL_NOT, 0, b_b),
        (C_POL_FORALL, 1, quant0),
        (C_POL_EXISTS, 1, quant0),
        (C_POL_OR, 0, b_b_b),
        (C_POL_IFF, 0, b_b_b),
        (C_POL_COND, 1, cond0),
        (C_POL_FST, 2, fst_ty),
        (C_POL_SND, 2, snd_ty),
        (C_POL_U16_LE, 0, u16_ty),
        (C_POL_LE, 0, nat_nat_b),
        (C_POL_LT, 0, nat_nat_b),
        (C_POL_ADD, 0, nat_nat_nat),
        (C_POL_SUB, 0, nat_nat_nat),
        (C_POL_MUL, 0, nat_nat_nat),
        (C_POL_POW2, 0, nat_nat),
        (C_POL_DIV, 0, nat_nat_nat),
        (C_POL_MOD, 0, nat_nat_nat),
        (C_POL_MAX, 0, nat_nat_nat),
        (C_POL_ABS_DIFF, 0, nat_nat_nat),
        (C_POL_ONE, 0, nat),
        (C_POL_N4, 0, nat),
        (C_POL_N5, 0, nat),
        (C_POL_N8, 0, nat),
        (C_POL_N128, 0, nat),
        (C_POL_N816, 0, nat),
        (C_POL_N10000, 0, nat),
        (C_POL_N65536, 0, nat),
        (C_POL_DYADIC_LE, 0, nat4_b),
        (C_POL_DYADIC_ADD_EQ, 0, nat6_b),
        (C_POL_DYADIC_ADD_LE, 0, nat6_b),
        (C_POL_ROLLOUT_DOM, 0, nat5_b),
        (C_POL_METRIC_DOM, 0, nat5_b),
        (C_POL_ROLLOUT_RATIO, 0, nat6_b),
        (C_POL_BAPP, 0, bytes_bytes_bytes),
        (C_POL_BLEN, 0, bytes_nat),
        (C_POL_BSLICE_REL, 0, bslice_rel_ty),
        (C_POL_BSLICE, 0, bslice_ty),
        (C_POL_BALL_ZERO, 0, bytes_b),
        (C_POL_LE64_OF_8, 0, bytes_nat),
        (C_POL_READ_LE64, 0, read_le64_ty),
        (C_POL_MAGIC, 0, bytes),
        (C_POL_CLAUSE_1, 0, bytes4_b),
        (C_POL_CLAUSE_2, 0, bytes_bytes_b),
        (C_POL_CLAUSE_3, 0, bytes_b),
        (C_POL_CLAUSE_4, 0, bytes_b),
        (C_POL_CLAUSE_5, 0, bytes_bytes_b),
        (C_POL_CLAUSE_6, 0, bytes_b),
        (C_POL_CLAUSE_7, 0, bytes_bytes_b),
        (C_ACTIVATE_AUTHORIZED, 0, bytes4_b),
    ];
    for &(id, arity, ty) in entries {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: arity, ty });
    }
    for id in 0x301A_0040u32..=0x301A_0046u32 {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: 0, ty: bytes_bytes });
    }
    for id in 0x301A_0048u32..=0x301A_0074u32 {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: 0, ty: bytes_nat });
    }
}

/// Loads `specs/policy/policy_laws.hol` directly from disk, verifies its
/// `v2:sha512+sha3_512` pin via `holw_sdk::v2::parse_hol_v2(src, true)`, and
/// admits EVERY ONE of its 105 real `DefConst` definitions (`0x301A_0000..=0x301A_0100`)
/// verbatim into `core`.
pub fn admit_real_policy_laws(
    core: &mut Core,
    policy_laws_path: &Path,
) -> Result<AdmittedPolicyLaws, String> {
    let src = std::fs::read_to_string(policy_laws_path)
        .map_err(|e| format!("read {}: {e}", policy_laws_path.display()))?;
    let parsed = parse_hol_v2(&src, true)
        .map_err(|e| format!("parse_hol_v2({}): {e}", policy_laws_path.display()))?;

    let mut def_thms = HashMap::new();
    for form in &parsed.forms {
        if let HolV2Form::Def { ext_id, arity, rhs } = form {
            let h = admit_def(core, *ext_id, *arity, register_policy_laws_sigs, |a| {
                lower_v2_term(a, rhs)
            })?;
            def_thms.insert(*ext_id, h);
        }
    }

    if def_thms.len() != 105 {
        return Err(format!(
            "expected 105 DefConst definitions in specs/policy/policy_laws.hol, got {}",
            def_thms.len()
        ));
    }
    if !def_thms.contains_key(&C_ACTIVATE_AUTHORIZED) {
        return Err("missing ActivateAuthorized (0x301a0100) in policy_laws.hol".to_string());
    }
    for clause in C_POL_CLAUSE_1..=C_POL_CLAUSE_7 {
        if !def_thms.contains_key(&clause) {
            return Err(format!("missing clause 0x{clause:08x} in policy_laws.hol"));
        }
    }

    Ok(AdmittedPolicyLaws {
        def_count: def_thms.len(),
        def_thms,
    })
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

fn unfold_const_app(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    cid: u32,
    ty_inst: &[(u16, TypeId)],
    args: &[TermId],
) -> Result<Step, String> {
    let (dh, dc, _) = lookup_const_def_thm(core, cid, tp.arena_mut())?;
    let mut d = tp.ref_thm_concl(dh, dc);
    if !ty_inst.is_empty() {
        d = tp.inst_type(d, ty_inst.to_vec());
    }
    Ok(tp.unfold_const_app(d, args))
}

/// Applies `fun_ext` (`∀ f g. (∀ x. f x = g x) ==> f = g`) to a pointwise equality `f vx = g vx`.
fn apply_fun_ext(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    dom: TypeId,
    cod: TypeId,
    fvar_id: u32,
    ptwise_eq: Step,
) -> Result<Step, String> {
    let (_, lhs, rhs) = dest_eq_res(tp, ptwise_eq.concl, "fun_ext ptwise")?;
    let (f_tm, _) = dest_app_res(tp, lhs, "fun_ext lhs")?;
    let (g_tm, _) = dest_app_res(tp, rhs, "fun_ext rhs")?;
    let all_eq = tp.forall_intro(l, fvar_id, dom, ptwise_eq);
    let fe_raw = ref_core(core, tp, l.fun_ext)?;
    let fe_ty = tp.inst_type(fe_raw, vec![(0, dom), (1, cod)]);
    let fun_ty = tp.arena_mut().ty_fun(dom, cod);
    let fe_i = tp.inst_term(fe_ty, vec![(0, fun_ty, f_tm), (1, fun_ty, g_tm)]);
    Ok(tp.mp(l, fe_i, all_eq))
}

fn abs_eq_ext(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    dom: TypeId,
    cod: TypeId,
    fvar_id: u32,
    eq_pt: Step,
) -> Result<Step, String> {
    let (_, _, rhs_body) = dest_eq_res(tp, eq_pt.concl, "abs_eq_ext")?;
    let rhs_abs = mk_lam(tp.arena_mut(), fvar_id, dom, rhs_body);
    let vx = tp.arena_mut().mk_fvar(fvar_id, dom);
    let bt_r = tp.beta(rhs_abs, vx);
    let bt_rs = tp.sym(bt_r);
    let eq_app = tp.trans(eq_pt, bt_rs);
    apply_fun_ext(core, tp, l, dom, cod, fvar_id, eq_app)
}

fn mk_comb2(tp: &mut TheoryProof<'_>, f_eq: Step, a_eq: Step, b_eq: Step) -> Step {
    let c1 = tp.mk_comb(f_eq, a_eq);
    tp.mk_comb(c1, b_eq)
}

// ============================================================================
// 4. `policy_laws.hol` <-> `archive_theories` Equivalence Lemmas + Non-Vacuity
// ============================================================================

/// Admitted `0x07` equivalence lemmas between `specs/policy/policy_laws.hol`
/// (`0x301A_00xx`) and `archive_theories::{logic, nat_list, prov_holw_v2}`,
/// plus the mandatory `0x07` non-vacuity disproof on real `0x301A_0100`.
#[derive(Debug, Clone)]
pub struct PolicyLawsLemmas {
    pub pol_true_eq: Hash,
    pub pol_false_eq: Hash,
    pub pol_and_eq: Hash,
    pub pol_imp_eq: Hash,
    pub pol_not_eq: Hash,
    pub pol_forall_eq: Hash,
    pub pol_exists_eq: Hash,
    pub pol_or_eq: Hash,
    pub pol_cond_eq: Hash,
    pub pol_bapp_nil: Hash,
    pub pol_bapp_cons: Hash,
    pub pol_blen_nil: Hash,
    pub pol_blen_cons: Hash,
    pub pol_bslice_intro: Hash,
    pub pol_le64_of_8_eq: Hash,
    pub pol_u16_le_eq: Hash,
    pub pol_add_eq: Hash,
    pub pol_add_zero: Hash,
    pub pol_add_suc: Hash,
    pub pol_mul_zero: Hash,
    /// Mandatory `0x07` non-vacuity disproof:
    /// `⊢ C_NOT (ActivateAuthorized h_pol_128B h_con_128B s_cur_816B bad_s_new_816B)`
    pub non_vacuity_disproof: Hash,
}

pub fn admit_policy_laws_lemmas_and_disproof(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<PolicyLawsLemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `0x301a0000 = C_TRUE`
    let pol_true_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_TRUE, &[], &[])?;
        let u2 = unfold_const_app(core, &mut tp, C_TRUE, &[], &[])?;
        let u2s = tp.sym(u2);
        let _ = tp.trans(u1, u2s);
        admit_tp(core, &tp, "pol_true_eq")?
    };

    // 2. `0x301a0001 = C_FALSE`
    let pol_false_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_FALSE, &[], &[])?;
        let u2 = unfold_const_app(core, &mut tp, C_FALSE, &[], &[])?;
        let (_, _, r2) = dest_eq_res(&tp, u2.concl, "pf u2")?;
        let (_, id_lam) = dest_app_res(&tp, r2, "pf id_lam")?;
        let u2_fa = unfold_const_app(core, &mut tp, C_FORALL, &[(0, b)], &[id_lam])?;
        let u2_full = tp.trans(u2, u2_fa);
        let pt = ref_core(core, &mut tp, pol_true_eq)?;
        let (_, _, r1) = dest_eq_res(&tp, u1.concl, "pf1")?;
        let (f1, _) = dest_app_res(&tp, r1, "pf2")?;
        let abs_eq = tp.abs(0, b, pt);
        let rw = tp.app_eq(f1, abs_eq);
        let u2s = tp.sym(u2_full);
        let _ = tp.trans_chain(&[u1, rw, u2s]);
        admit_tp(core, &tp, "pol_false_eq")?
    };

    // 3. `0x301a0002 = C_AND`
    let pol_and_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let bb = a.ty_fun(b, b);
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_AND, &[], &[vp, vq])?;
        let u2 = unfold_const_app(core, &mut tp, C_AND, &[], &[vp, vq])?;
        let pt = ref_core(core, &mut tp, pol_true_eq)?;
        let (_, _, r1) = dest_eq_res(&tp, u1.concl, "pa1")?;
        let (f1, _) = dest_app_res(&tp, r1, "pa2")?;
        let f_ty = tp.arena_mut().ty_fun(b, bb);
        let vf = tp.arena_mut().mk_fvar(2, f_ty);
        let app_t1 = tp.app_eq(vf, pt);
        let app_t2 = tp.mk_comb(app_t1, pt);
        let abs_t = tp.abs(2, f_ty, app_t2);
        let rw = tp.app_eq(f1, abs_t);
        let u2s = tp.sym(u2);
        let body = tp.trans_chain(&[u1, rw, u2s]);
        let eq1 = apply_fun_ext(core, &mut tp, l, b, b, 1, body)?;
        let _ = apply_fun_ext(core, &mut tp, l, b, bb, 0, eq1)?;
        admit_tp(core, &tp, "pol_and_eq")?
    };

    // 4. `0x301a0003 = C_IMP`
    let pol_imp_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let bb = a.ty_fun(b, b);
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_IMP, &[], &[vp, vq])?;
        let u2 = unfold_const_app(core, &mut tp, C_IMP, &[], &[vp, vq])?;
        let pa = ref_core(core, &mut tp, pol_and_eq)?;
        let rp = tp.refl(vp);
        let rq = tp.refl(vq);
        let c2 = mk_comb2(&mut tp, pa, rp, rq);
        let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![b]);
        let rw = tp.app2_eq(eq_c, c2, rp);
        let u2s = tp.sym(u2);
        let body = tp.trans_chain(&[u1, rw, u2s]);
        let eq1 = apply_fun_ext(core, &mut tp, l, b, b, 1, body)?;
        let _ = apply_fun_ext(core, &mut tp, l, b, bb, 0, eq1)?;
        admit_tp(core, &tp, "pol_imp_eq")?
    };

    // 5. `0x301a0004 = C_NOT`
    let pol_not_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_NOT, &[], &[vp])?;
        let u2 = unfold_const_app(core, &mut tp, C_NOT, &[], &[vp])?;
        let pi = ref_core(core, &mut tp, pol_imp_eq)?;
        let pf = ref_core(core, &mut tp, pol_false_eq)?;
        let rp = tp.refl(vp);
        let c2 = mk_comb2(&mut tp, pi, rp, pf);
        let u2s = tp.sym(u2);
        let body = tp.trans_chain(&[u1, c2, u2s]);
        let _ = apply_fun_ext(core, &mut tp, l, b, b, 0, body)?;
        admit_tp(core, &tp, "pol_not_eq")?
    };

    // 6. `0x301a0005 = C_FORALL`
    let pol_forall_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let t0 = a.ty_var(0);
        let b = a.ty_bool();
        let pred_ty = a.ty_fun(t0, b);
        let vp = a.mk_fvar(0, pred_ty);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_FORALL, &[(0, t0)], &[vp])?;
        let u2 = unfold_const_app(core, &mut tp, C_FORALL, &[(0, t0)], &[vp])?;
        let pt = ref_core(core, &mut tp, pol_true_eq)?;
        let abs_t = tp.abs(1, t0, pt);
        let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![pred_ty]);
        let rp = tp.refl(vp);
        let rw = tp.app2_eq(eq_c, rp, abs_t);
        let u2s = tp.sym(u2);
        let body = tp.trans_chain(&[u1, rw, u2s]);
        let _ = apply_fun_ext(core, &mut tp, l, pred_ty, b, 0, body)?;
        admit_tp(core, &tp, "pol_forall_eq")?
    };

    // 7. `0x301a0006 = C_EXISTS`
    let pol_exists_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let t0 = a.ty_var(0);
        let b = a.ty_bool();
        let pred_ty = a.ty_fun(t0, b);
        let vp = a.mk_fvar(0, pred_ty);
        let vq = a.mk_fvar(1, b);
        let vx = a.mk_fvar(2, t0);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_EXISTS, &[(0, t0)], &[vp])?;
        let u2 = unfold_const_app(core, &mut tp, C_EXISTS, &[(0, t0)], &[vp])?;
        let pi = ref_core(core, &mut tp, pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, pol_forall_eq)?;
        let pf_b = tp.inst_type(pf_raw, vec![(0, b)]);
        let pf_0 = tp.inst_type(pf_raw, vec![(0, t0)]);
        let px = tp.arena_mut().mk_app(vp, vx);
        let rpx = tp.refl(px);
        let rq = tp.refl(vq);
        let i_px_q = mk_comb2(&mut tp, pi, rpx, rq);
        let abs_x = tp.abs(2, t0, i_px_q);
        let fa_x = tp.mk_comb(pf_0, abs_x);
        let imp_outer = mk_comb2(&mut tp, pi, fa_x, rq);
        let abs_q = tp.abs(1, b, imp_outer);
        let fa_q = tp.mk_comb(pf_b, abs_q);
        let u2s = tp.sym(u2);
        let body = tp.trans_chain(&[u1, fa_q, u2s]);
        let _ = apply_fun_ext(core, &mut tp, l, pred_ty, b, 0, body)?;
        admit_tp(core, &tp, "pol_exists_eq")?
    };

    // 8. `0x301a0007 = C_OR`
    let pol_or_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let bb = a.ty_fun(b, b);
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let vr = a.mk_fvar(2, b);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_OR, &[], &[vp, vq])?;
        let u2 = unfold_const_app(core, &mut tp, C_OR, &[], &[vp, vq])?;
        let pi = ref_core(core, &mut tp, pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, pol_forall_eq)?;
        let pf_b = tp.inst_type(pf_raw, vec![(0, b)]);
        let rp = tp.refl(vp);
        let rq = tp.refl(vq);
        let rr = tp.refl(vr);
        let i_pr = mk_comb2(&mut tp, pi, rp, rr);
        let i_qr = mk_comb2(&mut tp, pi, rq, rr);
        let i2 = mk_comb2(&mut tp, pi, i_qr, rr);
        let i1 = mk_comb2(&mut tp, pi, i_pr, i2);
        let abs_r = tp.abs(2, b, i1);
        let fa_r = tp.mk_comb(pf_b, abs_r);
        let u2s = tp.sym(u2);
        let body = tp.trans_chain(&[u1, fa_r, u2s]);
        let eq1 = apply_fun_ext(core, &mut tp, l, b, b, 1, body)?;
        let _ = apply_fun_ext(core, &mut tp, l, b, bb, 0, eq1)?;
        admit_tp(core, &tp, "pol_or_eq")?
    };

    // 9. `0x301a0009 = C_COND`
    let pol_cond_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let t0 = a.ty_var(0);
        let b = a.ty_bool();
        let t0_t0 = a.ty_fun(t0, t0);
        let t0_t0_t0 = a.ty_fun(t0, t0_t0);
        let vc = a.mk_fvar(0, b);
        let vt = a.mk_fvar(1, t0);
        let ve = a.mk_fvar(2, t0);
        let vx = a.mk_fvar(3, t0);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_COND, &[(0, t0)], &[vc, vt, ve])?;
        let u2 = unfold_const_app(core, &mut tp, C_COND, &[(0, t0)], &[vc, vt, ve])?;
        let pa = ref_core(core, &mut tp, pol_and_eq)?;
        let pi = ref_core(core, &mut tp, pol_imp_eq)?;
        let pn = ref_core(core, &mut tp, pol_not_eq)?;
        let rc = tp.refl(vc);
        let eq_xt_tm = tp.arena_mut().mk_eq_typed(t0, vx, vt);
        let eq_xe_tm = tp.arena_mut().mk_eq_typed(t0, vx, ve);
        let eq_xt = tp.refl(eq_xt_tm);
        let eq_xe = tp.refl(eq_xe_tm);
        let p1 = mk_comb2(&mut tp, pi, rc, eq_xt);
        let nc = tp.mk_comb(pn, rc);
        let p2 = mk_comb2(&mut tp, pi, nc, eq_xe);
        let conj = mk_comb2(&mut tp, pa, p1, p2);
        let ch_c = tp.arena_mut().mk_const(CONST_CHOICE, vec![t0]);
        let abs_x = tp.abs(3, t0, conj);
        let ch_eq = tp.app_eq(ch_c, abs_x);
        let u2s = tp.sym(u2);
        let body = tp.trans_chain(&[u1, ch_eq, u2s]);
        let eq2 = apply_fun_ext(core, &mut tp, l, t0, t0, 2, body)?;
        let eq1 = apply_fun_ext(core, &mut tp, l, t0, t0_t0, 1, eq2)?;
        let _ = apply_fun_ext(core, &mut tp, l, b, t0_t0_t0, 0, eq1)?;
        admit_tp(core, &tp, "pol_cond_eq")?
    };

    // 10. `pol_u16_le_eq`
    let pol_u16_le_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let vlo = a.mk_fvar(0, byte);
        let vhi = a.mk_fvar(1, byte);
        let mut tp = TheoryProof::new(&mut a);
        let _ = unfold_const_app(core, &mut tp, C_POL_U16_LE, &[], &[vlo, vhi])?;
        admit_tp(core, &tp, "pol_u16_le_eq")?
    };

    // 11. `pol_bapp_nil`, `pol_bapp_cons`, `pol_blen_nil`, `pol_blen_cons`
    let (pol_bapp_nil, pol_bapp_cons) =
        prove_pol_bapp_lemmas(core, bundle, pol_and_eq, pol_imp_eq, pol_forall_eq)?;
    let (pol_blen_nil, pol_blen_cons) =
        prove_pol_blen_lemmas(core, bundle, pol_and_eq, pol_imp_eq, pol_forall_eq)?;

    // 12. `pol_bslice_intro`
    let pol_bslice_intro = prove_pol_bslice_intro(
        core,
        bundle,
        pol_and_eq,
        pol_exists_eq,
        pol_bapp_nil,
        pol_bapp_cons,
        pol_blen_nil,
        pol_blen_cons,
    )?;

    // 13. `pol_add_eq`, `pol_add_zero`, `pol_add_suc`, `pol_mul_zero`
    let (pol_add_eq, pol_add_zero, pol_add_suc) =
        prove_pol_add_lemmas(core, bundle, pol_and_eq, pol_imp_eq, pol_forall_eq)?;
    let pol_mul_zero = prove_pol_mul_zero(core, bundle, pol_and_eq, pol_imp_eq, pol_forall_eq)?;

    // 14. `pol_le64_of_8_eq`
    let pol_le64_of_8_eq = prove_pol_le64_of_8_eq(core, bundle, pol_and_eq, pol_exists_eq)?;

    // 15. Mandatory `0x07` non-vacuity disproof on REAL `0x301A_0100`
    let non_vacuity_disproof = prove_non_vacuity_disproof(
        core,
        bundle,
        pol_and_eq,
        pol_bapp_nil,
        pol_bapp_cons,
        pol_blen_nil,
        pol_blen_cons,
        pol_bslice_intro,
        pol_le64_of_8_eq,
        pol_u16_le_eq,
        pol_add_zero,
        pol_add_suc,
    )?;

    Ok(PolicyLawsLemmas {
        pol_true_eq,
        pol_false_eq,
        pol_and_eq,
        pol_imp_eq,
        pol_not_eq,
        pol_forall_eq,
        pol_exists_eq,
        pol_or_eq,
        pol_cond_eq,
        pol_bapp_nil,
        pol_bapp_cons,
        pol_blen_nil,
        pol_blen_cons,
        pol_bslice_intro,
        pol_le64_of_8_eq,
        pol_u16_le_eq,
        pol_add_eq,
        pol_add_zero,
        pol_add_suc,
        pol_mul_zero,
        non_vacuity_disproof,
    })
}

fn prove_pol_bapp_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    pol_and_eq: Hash,
    pol_imp_eq: Hash,
    pol_forall_eq: Hash,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let eq_append_h = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let rel_ty = {
            let bb = a.ty_fun(bytes, b);
            a.ty_fun(bytes, bb)
        };
        let vxs = a.mk_fvar(0, bytes);
        let vys = a.mk_fvar(1, bytes);
        let vb = a.mk_fvar(2, byte);
        let vxr = a.mk_fvar(3, bytes);
        let vr = a.mk_fvar(4, bytes);
        let vrel = a.mk_fvar(5, rel_ty);
        let vr_outer = a.mk_fvar(6, bytes);

        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, pol_and_eq)?;
        let pi = ref_core(core, &mut tp, pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, pol_forall_eq)?;
        let pf_rel = tp.inst_type(pf_raw, vec![(0, rel_ty)]);
        let pf_byte = tp.inst_type(pf_raw, vec![(0, byte)]);
        let pf_bytes = tp.inst_type(pf_raw, vec![(0, bytes)]);

        let u_bapp = unfold_const_app(core, &mut tp, C_POL_BAPP, &[], &[vxs, vys])?;
        let (_, _, ch_tm) = dest_eq_res(&tp, u_bapp.concl, "bapp ch")?;
        let (_, pred_raw) = dest_app_res(&tp, ch_tm, "bapp pred")?;

        let bnil = tp.arena_mut().mk_const0(C_BNIL);
        let bcons = tp.arena_mut().mk_const0(C_BCONS);
        let r_bnil_ys = mk_app2(tp.arena_mut(), vrel, bnil, vys);
        let r_x_r2 = mk_app2(tp.arena_mut(), vrel, vxr, vr);
        let bx = mk_app2(tp.arena_mut(), bcons, vb, vxr);
        let br = mk_app2(tp.arena_mut(), bcons, vb, vr);
        let r_bx_br = mk_app2(tp.arena_mut(), vrel, bx, br);
        let r_xs_ro = mk_app2(tp.arena_mut(), vrel, vxs, vr_outer);

        let pred_ro = tp.beta(pred_raw, vr_outer);
        let eq_pred_ro = {
            let r1 = tp.refl(r_x_r2);
            let r2 = tp.refl(r_bx_br);
            let i_step = mk_comb2(&mut tp, pi, r1, r2);
            let abs_r = tp.abs(4, bytes, i_step);
            let fa_r = tp.mk_comb(pf_bytes, abs_r);
            let abs_x = tp.abs(3, bytes, fa_r);
            let fa_x = tp.mk_comb(pf_bytes, abs_x);
            let abs_b = tp.abs(2, byte, fa_x);
            let fa_b = tp.mk_comb(pf_byte, abs_b);
            let r_base = tp.refl(r_bnil_ys);
            let conj = mk_comb2(&mut tp, pa, r_base, fa_b);
            let r_concl = tp.refl(r_xs_ro);
            let imp = mk_comb2(&mut tp, pi, conj, r_concl);
            let abs_rel = tp.abs(5, rel_ty, imp);
            let fa_rel = tp.mk_comb(pf_rel, abs_rel);
            tp.trans(pred_ro, fa_rel)
        };
        let (_, _, p_std_ro) = dest_eq_res(&tp, eq_pred_ro.concl, "p_std_ro")?;

        let app_xs_ys = mk_append(tp.arena_mut(), byte, vxs, vys);
        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;

        let (_, body_rel) = dest_app_res(&tp, p_std_ro, "p_std fa")?;
        let bt_rel = tp.beta(body_rel, vrel);
        let (_, _, rel_imp) = dest_eq_res(&tp, bt_rel.concl, "bt rel")?;
        let (imp_f, _) = dest_app_res(&tp, rel_imp, "imp_f")?;
        let (_, hyp_rel) = dest_app_res(&tp, imp_f, "hyp_rel")?;
        let a_hyp = tp.assume(hyp_rel);
        let h_base = tp.conj_l(l, a_hyp);
        let h_step = tp.conj_r(l, a_hyp);

        let ind_body = mk_app2(tp.arena_mut(), vrel, vxs, app_xs_ys);
        let ind_pred = mk_lam(tp.arena_mut(), 0, bytes, ind_body);

        let nil_b = mk_nil(tp.arena_mut(), byte);
        let p_nil = {
            let app_nil = append_nil_step(&mut tp, nl, byte, vys);
            let r_ys = tp.refl(vys);
            let e_rel = tp.app_eq(vrel, u_bnil);
            let r_nil_ys2 = tp.mk_comb(e_rel, r_ys);
            let s1 = tp.eq_mp(r_nil_ys2, h_base);
            let vrel_nil = tp.arena_mut().mk_app(vrel, nil_b);
            let an_s = tp.sym(app_nil);
            let rw_app = tp.app_eq(vrel_nil, an_s);
            let s2 = tp.eq_mp(rw_app, s1);
            let bt = tp.beta(ind_pred, nil_b);
            tp.eq_mp_rev(bt, s2)
        };
        let p_step = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let ih_app = tp.arena_mut().mk_app(ind_pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(ind_pred, vt);
            let r_t = tp.eq_mp(bt_t, a_ih);
            let app_t_ys = mk_append(tp.arena_mut(), byte, vt, vys);
            let s3 = tp.forall_elim_many(l, h_step, &[vh, vt, app_t_ys]);
            let r_bcons = tp.mp(l, s3, r_t);
            let ub1 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let ub2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, app_t_ys])?;
            let e_v1 = tp.app_eq(vrel, ub1);
            let rw1 = tp.mk_comb(e_v1, ub2);
            let r_cons = tp.eq_mp(rw1, r_bcons);
            let app_cons = append_cons_step(&mut tp, nl, byte, vh, vt, vys);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let vrel_c = tp.arena_mut().mk_app(vrel, cons_ht);
            let ac_s = tp.sym(app_cons);
            let rw2 = tp.app_eq(vrel_c, ac_s);
            let r_goal = tp.eq_mp(rw2, r_cons);
            let bt_c = tp.beta(ind_pred, cons_ht);
            let p_c = tp.eq_mp_rev(bt_c, r_goal);
            let d = tp.disch(l, ih_app, p_c);
            tp.forall_intro_many(l, &[(10, byte), (11, bytes)], d)
        };
        let all_xs = list_induction_step(&mut tp, nl, byte, ind_pred, p_nil, p_step);
        let r_xs = tp.forall_elim(l, all_xs, vxs);
        let d_rel = tp.disch(l, hyp_rel, r_xs);
        let p_std_app = tp.forall_intro(l, 5, rel_ty, d_rel);
        let eq_pred_app = tp.inst_term(eq_pred_ro, vec![(6, bytes, app_xs_ys)]);
        let p_raw_app = tp.eq_mp_rev(eq_pred_app, p_std_app);

        let r_eq_rel = {
            let vx = tp.arena_mut().mk_fvar(12, bytes);
            let vr2 = tp.arena_mut().mk_fvar(13, bytes);
            let app_x_ys = mk_append(tp.arena_mut(), byte, vx, vys);
            let eq = tp.arena_mut().mk_eq_typed(bytes, vr2, app_x_ys);
            mk_lam_many(tp.arena_mut(), &[(12, bytes), (13, bytes)], eq)
        };
        let pr_ro_tm = tp.arena_mut().mk_app(pred_raw, vr_outer);
        let a_pr_ro = tp.assume(pr_ro_tm);
        let std_ro = tp.eq_mp(eq_pred_ro, a_pr_ro);
        let inst_rel = tp.forall_elim(l, std_ro, r_eq_rel);
        let base_eq = {
            let app_nil = append_nil_step(&mut tp, nl, byte, vys);
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let e_ap = tp.app_eq(app_c, u_bnil);
            let r_ys = tp.refl(vys);
            let rw_ap = tp.mk_comb(e_ap, r_ys);
            let eq1 = tp.trans(rw_ap, app_nil);
            let eq1s = tp.sym(eq1);
            let bt = tp.beta_n(r_eq_rel, &[bnil, vys]);
            tp.eq_mp_rev(bt, eq1s)
        };
        let step_eq = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let vr2 = tp.arena_mut().mk_fvar(14, bytes);
            let h_tm = mk_app2(tp.arena_mut(), r_eq_rel, vt, vr2);
            let a_h = tp.assume(h_tm);
            let bt1 = tp.beta_n(r_eq_rel, &[vt, vr2]);
            let r_eq_at = tp.eq_mp(bt1, a_h);
            let bc_h = tp.arena_mut().mk_app(bcons, vh);
            let eq_b = tp.app_eq(bc_h, r_eq_at);
            let app_t_ys = mk_append(tp.arena_mut(), byte, vt, vys);
            let ub1 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, app_t_ys])?;
            let app_cons = append_cons_step(&mut tp, nl, byte, vh, vt, vys);
            let ub2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let e_ap = tp.app_eq(app_c, ub2);
            let r_ys = tp.refl(vys);
            let rw_lhs = tp.mk_comb(e_ap, r_ys);
            let ac_s = tp.sym(app_cons);
            let rwl_s = tp.sym(rw_lhs);
            let final_eq = tp.trans_chain(&[eq_b, ub1, ac_s, rwl_s]);
            let bc_ht = mk_app2(tp.arena_mut(), bcons, vh, vt);
            let bc_hr = mk_app2(tp.arena_mut(), bcons, vh, vr2);
            let bt2 = tp.beta_n(r_eq_rel, &[bc_ht, bc_hr]);
            let p2 = tp.eq_mp_rev(bt2, final_eq);
            let d = tp.disch(l, h_tm, p2);
            tp.forall_intro_many(l, &[(10, byte), (11, bytes), (14, bytes)], d)
        };
        let cj_bs = tp.conj(l, base_eq, step_eq);
        let r_rel_ro = tp.mp(l, inst_rel, cj_bs);
        let bt_ro = tp.beta_n(r_eq_rel, &[vxs, vr_outer]);
        let ro_eq_app = tp.eq_mp(bt_ro, r_rel_ro);

        let ch_inst = tp.choice_inst(l, bytes, pred_raw, app_xs_ys);
        let p_ch = tp.mp(l, ch_inst, p_raw_app);
        let d_ro = tp.disch(l, pr_ro_tm, ro_eq_app);
        let uniq_ch = tp.inst_term(d_ro, vec![(6, bytes, ch_tm)]);
        let ch_eq = tp.mp(l, uniq_ch, p_ch);
        let _ = tp.trans(u_bapp, ch_eq);
        admit_tp(core, &tp, "pol_bapp_eq_append")?
    };

    let pol_bapp_nil = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vys = a.mk_fvar(1, bytes);
        let bnil = a.mk_const0(C_BNIL);
        let mut tp = TheoryProof::new(&mut a);
        let eq_r = ref_core(core, &mut tp, eq_append_h)?;
        let eq_i = tp.inst_term(eq_r, vec![(0, bytes, bnil), (1, bytes, vys)]);
        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let e_ap = tp.app_eq(app_c, u_bnil);
        let r_ys = tp.refl(vys);
        let rw = tp.mk_comb(e_ap, r_ys);
        let anil = append_nil_step(&mut tp, nl, byte, vys);
        let _ = tp.trans_chain(&[eq_i, rw, anil]);
        admit_tp(core, &tp, "pol_bapp_nil")?
    };

    let pol_bapp_cons = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vb = a.mk_fvar(2, byte);
        let vxs = a.mk_fvar(0, bytes);
        let vys = a.mk_fvar(1, bytes);
        let bcons = a.mk_const0(C_BCONS);
        let bcons_b_xs = mk_app2(&mut a, bcons, vb, vxs);
        let mut tp = TheoryProof::new(&mut a);
        let eq_r = ref_core(core, &mut tp, eq_append_h)?;
        let eq_1 = tp.inst_term(eq_r, vec![(0, bytes, bcons_b_xs), (1, bytes, vys)]);
        let eq_2 = tp.inst_term(eq_r, vec![(0, bytes, vxs), (1, bytes, vys)]);
        let ub1 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vb, vxs])?;
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let e_ap = tp.app_eq(app_c, ub1);
        let r_ys = tp.refl(vys);
        let rw1 = tp.mk_comb(e_ap, r_ys);
        let acons = append_cons_step(&mut tp, nl, byte, vb, vxs, vys);
        let app_xs_ys = mk_append(tp.arena_mut(), byte, vxs, vys);
        let ub2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vb, app_xs_ys])?;
        let ub2_s = tp.sym(ub2);
        let eq2_s = tp.sym(eq_2);
        let bc_b = tp.arena_mut().mk_app(bcons, vb);
        let rw2 = tp.app_eq(bc_b, eq2_s);
        let _ = tp.trans_chain(&[eq_1, rw1, acons, ub2_s, rw2]);
        admit_tp(core, &tp, "pol_bapp_cons")?
    };

    Ok((pol_bapp_nil, pol_bapp_cons))
}

fn prove_pol_blen_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    pol_and_eq: Hash,
    pol_imp_eq: Hash,
    pol_forall_eq: Hash,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let eq_len_h = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let rel_ty = {
            let nb = a.ty_fun(nat, b);
            a.ty_fun(bytes, nb)
        };
        let vxs = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(2, byte);
        let vxr = a.mk_fvar(3, bytes);
        let vn = a.mk_fvar(4, nat);
        let vrel = a.mk_fvar(5, rel_ty);
        let vn_outer = a.mk_fvar(6, nat);

        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, pol_and_eq)?;
        let pi = ref_core(core, &mut tp, pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, pol_forall_eq)?;
        let pf_rel = tp.inst_type(pf_raw, vec![(0, rel_ty)]);
        let pf_byte = tp.inst_type(pf_raw, vec![(0, byte)]);
        let pf_bytes = tp.inst_type(pf_raw, vec![(0, bytes)]);
        let pf_nat = tp.inst_type(pf_raw, vec![(0, nat)]);

        let u_blen = unfold_const_app(core, &mut tp, C_POL_BLEN, &[], &[vxs])?;
        let (_, _, ch_tm) = dest_eq_res(&tp, u_blen.concl, "blen ch")?;
        let (_, pred_raw) = dest_app_res(&tp, ch_tm, "blen pred")?;

        let bnil = tp.arena_mut().mk_const0(C_BNIL);
        let bcons = tp.arena_mut().mk_const0(C_BCONS);
        let nz = mk_nat_zero(tp.arena_mut());
        let r_bnil_0 = mk_app2(tp.arena_mut(), vrel, bnil, nz);
        let r_x_n = mk_app2(tp.arena_mut(), vrel, vxr, vn);
        let bx = mk_app2(tp.arena_mut(), bcons, vb, vxr);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let r_bx_sn = mk_app2(tp.arena_mut(), vrel, bx, sn);
        let r_xs_no = mk_app2(tp.arena_mut(), vrel, vxs, vn_outer);

        let pred_no = tp.beta(pred_raw, vn_outer);
        let eq_pred_no = {
            let r1 = tp.refl(r_x_n);
            let r2 = tp.refl(r_bx_sn);
            let i_step = mk_comb2(&mut tp, pi, r1, r2);
            let fa_n = {
                let abs_n = tp.abs(4, nat, i_step);
                tp.mk_comb(pf_nat, abs_n)
            };
            let fa_x = {
                let abs_x = tp.abs(3, bytes, fa_n);
                tp.mk_comb(pf_bytes, abs_x)
            };
            let fa_b = {
                let abs_b = tp.abs(2, byte, fa_x);
                tp.mk_comb(pf_byte, abs_b)
            };
            let r_base = tp.refl(r_bnil_0);
            let conj = mk_comb2(&mut tp, pa, r_base, fa_b);
            let r_concl = tp.refl(r_xs_no);
            let imp = mk_comb2(&mut tp, pi, conj, r_concl);
            let abs_rel = tp.abs(5, rel_ty, imp);
            let fa_rel = tp.mk_comb(pf_rel, abs_rel);
            tp.trans(pred_no, fa_rel)
        };
        let (_, _, p_std_no) = dest_eq_res(&tp, eq_pred_no.concl, "blen p_std")?;

        let (_, body_rel) = dest_app_res(&tp, p_std_no, "blen fa")?;
        let bt_rel = tp.beta(body_rel, vrel);
        let (_, _, rel_imp) = dest_eq_res(&tp, bt_rel.concl, "blen bt")?;
        let (imp_f, _) = dest_app_res(&tp, rel_imp, "blen imp")?;
        let (_, hyp_rel) = dest_app_res(&tp, imp_f, "blen hyp")?;
        let a_hyp = tp.assume(hyp_rel);
        let h_base = tp.conj_l(l, a_hyp);
        let h_step = tp.conj_r(l, a_hyp);

        let len_xs = mk_list_len(tp.arena_mut(), byte, vxs);
        let ind_body = mk_app2(tp.arena_mut(), vrel, vxs, len_xs);
        let ind_pred = mk_lam(tp.arena_mut(), 0, bytes, ind_body);

        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let p_nil = {
            let e_v = tp.app_eq(vrel, u_bnil);
            let r_0 = tp.refl(nz);
            let rw1 = tp.mk_comb(e_v, r_0);
            let s1 = tp.eq_mp(rw1, h_base);
            let vrel_n = tp.arena_mut().mk_app(vrel, nil_b);
            let ln_s = tp.sym(ln_nil);
            let rw2 = tp.app_eq(vrel_n, ln_s);
            let s2 = tp.eq_mp(rw2, s1);
            let bt = tp.beta(ind_pred, nil_b);
            tp.eq_mp_rev(bt, s2)
        };
        let p_step = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let ih_app = tp.arena_mut().mk_app(ind_pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(ind_pred, vt);
            let r_t = tp.eq_mp(bt_t, a_ih);
            let len_t = mk_list_len(tp.arena_mut(), byte, vt);
            let s3 = tp.forall_elim_many(l, h_step, &[vh, vt, len_t]);
            let r_bc = tp.mp(l, s3, r_t);
            let ub = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let e_v = tp.app_eq(vrel, ub);
            let slt = mk_nat_suc(tp.arena_mut(), len_t);
            let r_slt = tp.refl(slt);
            let rw1 = tp.mk_comb(e_v, r_slt);
            let r_c = tp.eq_mp(rw1, r_bc);
            let lc_i = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vt)]);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let vrel_c = tp.arena_mut().mk_app(vrel, cons_ht);
            let lc_s = tp.sym(lc_i);
            let rw2 = tp.app_eq(vrel_c, lc_s);
            let r_g = tp.eq_mp(rw2, r_c);
            let bt_c = tp.beta(ind_pred, cons_ht);
            let p_c = tp.eq_mp_rev(bt_c, r_g);
            let d = tp.disch(l, ih_app, p_c);
            tp.forall_intro_many(l, &[(10, byte), (11, bytes)], d)
        };
        let all_xs = list_induction_step(&mut tp, nl, byte, ind_pred, p_nil, p_step);
        let r_xs = tp.forall_elim(l, all_xs, vxs);
        let d_rel = tp.disch(l, hyp_rel, r_xs);
        let p_std_len = tp.forall_intro(l, 5, rel_ty, d_rel);
        let eq_pred_len = tp.inst_term(eq_pred_no, vec![(6, nat, len_xs)]);
        let p_raw_len = tp.eq_mp_rev(eq_pred_len, p_std_len);

        let r_eq_rel = {
            let vx = tp.arena_mut().mk_fvar(12, bytes);
            let vn2 = tp.arena_mut().mk_fvar(13, nat);
            let lx = mk_list_len(tp.arena_mut(), byte, vx);
            let eq = tp.arena_mut().mk_eq_typed(nat, vn2, lx);
            mk_lam_many(tp.arena_mut(), &[(12, bytes), (13, nat)], eq)
        };
        let pr_no_tm = tp.arena_mut().mk_app(pred_raw, vn_outer);
        let a_pr = tp.assume(pr_no_tm);
        let std_no = tp.eq_mp(eq_pred_no, a_pr);
        let inst_rel = tp.forall_elim(l, std_no, r_eq_rel);
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let base_eq = {
            let e_l = tp.app_eq(len_c, u_bnil);
            let eq1 = tp.trans(e_l, ln_nil);
            let eq1s = tp.sym(eq1);
            let bt = tp.beta_n(r_eq_rel, &[bnil, nz]);
            tp.eq_mp_rev(bt, eq1s)
        };
        let step_eq = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let vn2 = tp.arena_mut().mk_fvar(14, nat);
            let h_tm = mk_app2(tp.arena_mut(), r_eq_rel, vt, vn2);
            let a_h = tp.assume(h_tm);
            let bt1 = tp.beta_n(r_eq_rel, &[vt, vn2]);
            let n_eq = tp.eq_mp(bt1, a_h);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let sn_eq = tp.app_eq(suc_c, n_eq);
            let lc_i = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vt)]);
            let ub = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let lc_s = tp.sym(lc_i);
            let el_ub = tp.app_eq(len_c, ub);
            let el_s = tp.sym(el_ub);
            let final_eq = tp.trans_chain(&[sn_eq, lc_s, el_s]);
            let bc_ht = mk_app2(tp.arena_mut(), bcons, vh, vt);
            let sn2 = mk_nat_suc(tp.arena_mut(), vn2);
            let bt2 = tp.beta_n(r_eq_rel, &[bc_ht, sn2]);
            let p2 = tp.eq_mp_rev(bt2, final_eq);
            let d = tp.disch(l, h_tm, p2);
            tp.forall_intro_many(l, &[(10, byte), (11, bytes), (14, nat)], d)
        };
        let cj_bs = tp.conj(l, base_eq, step_eq);
        let r_no = tp.mp(l, inst_rel, cj_bs);
        let bt_no = tp.beta_n(r_eq_rel, &[vxs, vn_outer]);
        let no_eq = tp.eq_mp(bt_no, r_no);
        let ch_inst = tp.choice_inst(l, nat, pred_raw, len_xs);
        let p_ch = tp.mp(l, ch_inst, p_raw_len);
        let d_no = tp.disch(l, pr_no_tm, no_eq);
        let uniq_ch = tp.inst_term(d_no, vec![(6, nat, ch_tm)]);
        let ch_eq = tp.mp(l, uniq_ch, p_ch);
        let _ = tp.trans(u_blen, ch_eq);
        admit_tp(core, &tp, "pol_blen_eq_list_len")?
    };

    let pol_blen_nil = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let bnil = a.mk_const0(C_BNIL);
        let mut tp = TheoryProof::new(&mut a);
        let eq_r = ref_core(core, &mut tp, eq_len_h)?;
        let eq_i = tp.inst_term(eq_r, vec![(0, bytes, bnil)]);
        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let e_l = tp.app_eq(len_c, u_bnil);
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let _ = tp.trans_chain(&[eq_i, e_l, ln_nil]);
        admit_tp(core, &tp, "pol_blen_nil")?
    };

    let pol_blen_cons = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vb = a.mk_fvar(2, byte);
        let vxs = a.mk_fvar(0, bytes);
        let bcons = a.mk_const0(C_BCONS);
        let bcons_b_xs = mk_app2(&mut a, bcons, vb, vxs);
        let mut tp = TheoryProof::new(&mut a);
        let eq_r = ref_core(core, &mut tp, eq_len_h)?;
        let eq_1 = tp.inst_term(eq_r, vec![(0, bytes, bcons_b_xs)]);
        let eq_2 = tp.inst_term(eq_r, vec![(0, bytes, vxs)]);
        let ub = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vb, vxs])?;
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let e_l = tp.app_eq(len_c, ub);
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let rt = tp.inst_type(r, vec![(0, byte)]);
            tp.inst_term(rt, vec![(0, byte, vb), (1, bytes, vxs)])
        };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let eq2_s = tp.sym(eq_2);
        let s_eq = tp.app_eq(suc_c, eq2_s);
        let _ = tp.trans_chain(&[eq_1, e_l, ln_cons, s_eq]);
        admit_tp(core, &tp, "pol_blen_cons")?
    };

    Ok((pol_blen_nil, pol_blen_cons))
}

fn prove_pol_add_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    pol_and_eq: Hash,
    pol_imp_eq: Hash,
    pol_forall_eq: Hash,
) -> Result<(Hash, Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let eq_add_h = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let rel_ty = {
            let nb = a.ty_fun(nat, b);
            a.ty_fun(nat, nb)
        };
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let va = a.mk_fvar(2, nat);
        let vr = a.mk_fvar(3, nat);
        let vrel = a.mk_fvar(4, rel_ty);
        let vr_o = a.mk_fvar(5, nat);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, pol_and_eq)?;
        let pi = ref_core(core, &mut tp, pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, pol_forall_eq)?;
        let pf_rel = tp.inst_type(pf_raw, vec![(0, rel_ty)]);
        let pf_nat = tp.inst_type(pf_raw, vec![(0, nat)]);

        let u_add = unfold_const_app(core, &mut tp, C_POL_ADD, &[], &[vx, vy])?;
        let (_, _, ch_tm) = dest_eq_res(&tp, u_add.concl, "add ch")?;
        let (_, pred_raw) = dest_app_res(&tp, ch_tm, "add pred")?;

        let nz = mk_nat_zero(tp.arena_mut());
        let r_0_x = mk_app2(tp.arena_mut(), vrel, nz, vx);
        let r_a_r = mk_app2(tp.arena_mut(), vrel, va, vr);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let sr = mk_nat_suc(tp.arena_mut(), vr);
        let r_sa_sr = mk_app2(tp.arena_mut(), vrel, sa, sr);
        let r_y_ro = mk_app2(tp.arena_mut(), vrel, vy, vr_o);

        let eq_pred_ro = {
            let pred_ro = tp.beta(pred_raw, vr_o);
            let r1 = tp.refl(r_a_r);
            let r2 = tp.refl(r_sa_sr);
            let i_step = mk_comb2(&mut tp, pi, r1, r2);
            let fa_r = {
                let abs_r = tp.abs(3, nat, i_step);
                tp.mk_comb(pf_nat, abs_r)
            };
            let fa_a = {
                let abs_a = tp.abs(2, nat, fa_r);
                tp.mk_comb(pf_nat, abs_a)
            };
            let r_base = tp.refl(r_0_x);
            let conj = mk_comb2(&mut tp, pa, r_base, fa_a);
            let r_concl = tp.refl(r_y_ro);
            let imp = mk_comb2(&mut tp, pi, conj, r_concl);
            let abs_rel = tp.abs(4, rel_ty, imp);
            let fa_rel = tp.mk_comb(pf_rel, abs_rel);
            tp.trans(pred_ro, fa_rel)
        };
        let (_, _, p_std_ro) = dest_eq_res(&tp, eq_pred_ro.concl, "add p_std")?;
        let (_, body_rel) = dest_app_res(&tp, p_std_ro, "add fa")?;
        let bt_rel = tp.beta(body_rel, vrel);
        let (_, _, rel_imp) = dest_eq_res(&tp, bt_rel.concl, "add bt")?;
        let (imp_f, _) = dest_app_res(&tp, rel_imp, "add imp")?;
        let (_, hyp_rel) = dest_app_res(&tp, imp_f, "add hyp")?;
        let a_hyp = tp.assume(hyp_rel);
        let h_base = tp.conj_l(l, a_hyp);
        let h_step = tp.conj_r(l, a_hyp);

        let add_yx = mk_nat_add(tp.arena_mut(), vy, vx);
        let ind_body = mk_app2(tp.arena_mut(), vrel, vy, add_yx);
        let ind_pred = mk_lam(tp.arena_mut(), 1, nat, ind_body);
        let az = {
            let r = ref_core(core, &mut tp, prov.nat_add_zero)?;
            tp.inst_term(r, vec![(0, nat, vx)])
        };
        let asuc_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let p0 = {
            let vrel_0 = tp.arena_mut().mk_app(vrel, nz);
            let az_s = tp.sym(az);
            let rw = tp.app_eq(vrel_0, az_s);
            let s = tp.eq_mp(rw, h_base);
            let bt = tp.beta(ind_pred, nz);
            tp.eq_mp_rev(bt, s)
        };
        let ps = {
            let vn = tp.arena_mut().mk_fvar(10, nat);
            let ih_tm = tp.arena_mut().mk_app(ind_pred, vn);
            let a_ih = tp.assume(ih_tm);
            let bt_n = tp.beta(ind_pred, vn);
            let r_n = tp.eq_mp(bt_n, a_ih);
            let add_nx = mk_nat_add(tp.arena_mut(), vn, vx);
            let s2 = tp.forall_elim_many(l, h_step, &[vn, add_nx]);
            let r_sn = tp.mp(l, s2, r_n);
            let as_i = tp.inst_term(asuc_r, vec![(0, nat, vn), (1, nat, vx)]);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let vrel_sn = tp.arena_mut().mk_app(vrel, sn);
            let as_s = tp.sym(as_i);
            let rw = tp.app_eq(vrel_sn, as_s);
            let r_g = tp.eq_mp(rw, r_sn);
            let bt_sn = tp.beta(ind_pred, sn);
            let p_sn = tp.eq_mp_rev(bt_sn, r_g);
            let d = tp.disch(l, ih_tm, p_sn);
            tp.forall_intro(l, 10, nat, d)
        };
        let all_y = nat_induction_step(&mut tp, nl, ind_pred, p0, ps);
        let r_y = tp.forall_elim(l, all_y, vy);
        let d_rel = tp.disch(l, hyp_rel, r_y);
        let p_std_add = tp.forall_intro(l, 4, rel_ty, d_rel);
        let eq_pred_add = tp.inst_term(eq_pred_ro, vec![(5, nat, add_yx)]);
        let p_raw_add = tp.eq_mp_rev(eq_pred_add, p_std_add);

        let r_eq_rel = {
            let vn1 = tp.arena_mut().mk_fvar(11, nat);
            let vr1 = tp.arena_mut().mk_fvar(12, nat);
            let add_n1_x = mk_nat_add(tp.arena_mut(), vn1, vx);
            let eq = tp.arena_mut().mk_eq_typed(nat, vr1, add_n1_x);
            mk_lam_many(tp.arena_mut(), &[(11, nat), (12, nat)], eq)
        };
        let pr_ro_tm = tp.arena_mut().mk_app(pred_raw, vr_o);
        let a_pr = tp.assume(pr_ro_tm);
        let std_ro = tp.eq_mp(eq_pred_ro, a_pr);
        let inst_rel = tp.forall_elim(l, std_ro, r_eq_rel);
        let base_eq = {
            let bt = tp.beta_n(r_eq_rel, &[nz, vx]);
            let az_s = tp.sym(az);
            tp.eq_mp_rev(bt, az_s)
        };
        let step_eq = {
            let vn1 = tp.arena_mut().mk_fvar(11, nat);
            let vr1 = tp.arena_mut().mk_fvar(12, nat);
            let h_tm = mk_app2(tp.arena_mut(), r_eq_rel, vn1, vr1);
            let a_h = tp.assume(h_tm);
            let bt1 = tp.beta_n(r_eq_rel, &[vn1, vr1]);
            let r_eq = tp.eq_mp(bt1, a_h);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let s_req = tp.app_eq(suc_c, r_eq);
            let as_i = tp.inst_term(asuc_r, vec![(0, nat, vn1), (1, nat, vx)]);
            let as_s = tp.sym(as_i);
            let fe = tp.trans(s_req, as_s);
            let sn1 = mk_nat_suc(tp.arena_mut(), vn1);
            let sr1 = mk_nat_suc(tp.arena_mut(), vr1);
            let bt2 = tp.beta_n(r_eq_rel, &[sn1, sr1]);
            let p2 = tp.eq_mp_rev(bt2, fe);
            let d = tp.disch(l, h_tm, p2);
            tp.forall_intro_many(l, &[(11, nat), (12, nat)], d)
        };
        let cj_bs = tp.conj(l, base_eq, step_eq);
        let r_ro = tp.mp(l, inst_rel, cj_bs);
        let bt_ro = tp.beta_n(r_eq_rel, &[vy, vr_o]);
        let ro_eq = tp.eq_mp(bt_ro, r_ro);
        let ch_inst = tp.choice_inst(l, nat, pred_raw, add_yx);
        let p_ch = tp.mp(l, ch_inst, p_raw_add);
        let d_ro = tp.disch(l, pr_ro_tm, ro_eq);
        let uniq_ch = tp.inst_term(d_ro, vec![(5, nat, ch_tm)]);
        let ch_eq = tp.mp(l, uniq_ch, p_ch);
        let comm_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let comm_i = tp.inst_term(comm_r, vec![(0, nat, vy), (1, nat, vx)]);
        let _ = tp.trans_chain(&[u_add, ch_eq, comm_i]);
        admit_tp(core, &tp, "pol_add_eq_nat_add")?
    };

    let pol_add_zero = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vy = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let eq_r = ref_core(core, &mut tp, eq_add_h)?;
        let eq_i = tp.inst_term(eq_r, vec![(0, nat, nz), (1, nat, vy)]);
        let az = {
            let r = ref_core(core, &mut tp, prov.nat_add_zero)?;
            tp.inst_term(r, vec![(0, nat, vy)])
        };
        let _ = tp.trans(eq_i, az);
        admit_tp(core, &tp, "pol_add_zero")?
    };

    let pol_add_suc = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let sx = mk_nat_suc(&mut a, vx);
        let mut tp = TheoryProof::new(&mut a);
        let eq_r = ref_core(core, &mut tp, eq_add_h)?;
        let eq_1 = tp.inst_term(eq_r, vec![(0, nat, sx), (1, nat, vy)]);
        let eq_2 = tp.inst_term(eq_r, vec![(0, nat, vx), (1, nat, vy)]);
        let as_i = {
            let r = ref_core(core, &mut tp, prov.nat_add_suc)?;
            tp.inst_term(r, vec![(0, nat, vx), (1, nat, vy)])
        };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let eq2_s = tp.sym(eq_2);
        let s_eq = tp.app_eq(suc_c, eq2_s);
        let _ = tp.trans_chain(&[eq_1, as_i, s_eq]);
        admit_tp(core, &tp, "pol_add_suc")?
    };

    Ok((eq_add_h, pol_add_zero, pol_add_suc))
}

fn prove_pol_mul_zero(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    pol_and_eq: Hash,
    pol_imp_eq: Hash,
    pol_forall_eq: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let mut a = TheoryArena::new();
    register_policy_laws_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let rel_ty = {
        let nb = a.ty_fun(nat, b);
        a.ty_fun(nat, nb)
    };
    let vy = a.mk_fvar(1, nat);
    let va = a.mk_fvar(2, nat);
    let vr = a.mk_fvar(3, nat);
    let vrel = a.mk_fvar(4, rel_ty);
    let vr_o = a.mk_fvar(5, nat);
    let nz = mk_nat_zero(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let pa = ref_core(core, &mut tp, pol_and_eq)?;
    let pi = ref_core(core, &mut tp, pol_imp_eq)?;
    let pf_raw = ref_core(core, &mut tp, pol_forall_eq)?;
    let pf_rel = tp.inst_type(pf_raw, vec![(0, rel_ty)]);
    let pf_nat = tp.inst_type(pf_raw, vec![(0, nat)]);

    let u_mul = unfold_const_app(core, &mut tp, C_POL_MUL, &[], &[vy, nz])?;
    let (_, _, ch_tm) = dest_eq_res(&tp, u_mul.concl, "mul0 ch")?;
    let (_, pred_raw) = dest_app_res(&tp, ch_tm, "mul0 pred")?;

    let r_0_0 = mk_app2(tp.arena_mut(), vrel, nz, nz);
    let r_a_r = mk_app2(tp.arena_mut(), vrel, va, vr);
    let sa = mk_nat_suc(tp.arena_mut(), va);
    let padd_c = tp.arena_mut().mk_const0(C_POL_ADD);
    let add_ry = mk_app2(tp.arena_mut(), padd_c, vr, vy);
    let r_sa_add = mk_app2(tp.arena_mut(), vrel, sa, add_ry);
    let r_0_ro = mk_app2(tp.arena_mut(), vrel, nz, vr_o);

    let eq_pred_ro = {
        let pred_ro = tp.beta(pred_raw, vr_o);
        let r1 = tp.refl(r_a_r);
        let r2 = tp.refl(r_sa_add);
        let i_step = mk_comb2(&mut tp, pi, r1, r2);
        let fa_r = {
            let abs_r = tp.abs(3, nat, i_step);
            tp.mk_comb(pf_nat, abs_r)
        };
        let fa_a = {
            let abs_a = tp.abs(2, nat, fa_r);
            tp.mk_comb(pf_nat, abs_a)
        };
        let r_base = tp.refl(r_0_0);
        let conj = mk_comb2(&mut tp, pa, r_base, fa_a);
        let r_concl = tp.refl(r_0_ro);
        let imp = mk_comb2(&mut tp, pi, conj, r_concl);
        let abs_rel = tp.abs(4, rel_ty, imp);
        let fa_rel = tp.mk_comb(pf_rel, abs_rel);
        tp.trans(pred_ro, fa_rel)
    };
    let (_, _, p_std_ro) = dest_eq_res(&tp, eq_pred_ro.concl, "mul0 p_std")?;
    let (_, body_rel) = dest_app_res(&tp, p_std_ro, "mul0 fa")?;
    let bt_rel = tp.beta(body_rel, vrel);
    let (_, _, rel_imp) = dest_eq_res(&tp, bt_rel.concl, "mul0 bt")?;
    let (imp_f, _) = dest_app_res(&tp, rel_imp, "mul0 imp")?;
    let (_, hyp_rel) = dest_app_res(&tp, imp_f, "mul0 hyp")?;

    let a_hyp = tp.assume(hyp_rel);
    let cl_hyp = tp.conj_l(l, a_hyp);
    let d_hyp = tp.disch(l, hyp_rel, cl_hyp);
    let p_std_0 = tp.forall_intro(l, 4, rel_ty, d_hyp);
    let eq_pred_0 = tp.inst_term(eq_pred_ro, vec![(5, nat, nz)]);
    let p_raw_0 = tp.eq_mp_rev(eq_pred_0, p_std_0);

    let r_uniq = {
        let vn1 = tp.arena_mut().mk_fvar(11, nat);
        let vr1 = tp.arena_mut().mk_fvar(12, nat);
        let e1 = tp.arena_mut().mk_eq_typed(nat, vn1, nz);
        let e2 = tp.arena_mut().mk_eq_typed(nat, vr1, nz);
        let imp = mk_c_imp(tp.arena_mut(), e1, e2);
        mk_lam_many(tp.arena_mut(), &[(11, nat), (12, nat)], imp)
    };
    let pr_ro_tm = tp.arena_mut().mk_app(pred_raw, vr_o);
    let a_pr = tp.assume(pr_ro_tm);
    let std_ro = tp.eq_mp(eq_pred_ro, a_pr);
    let inst_rel = tp.forall_elim(l, std_ro, r_uniq);
    let base_ok = {
        let e0 = tp.arena_mut().mk_eq_typed(nat, nz, nz);
        let r0 = tp.refl(nz);
        let d = tp.disch(l, e0, r0);
        let bt = tp.beta_n(r_uniq, &[nz, nz]);
        tp.eq_mp_rev(bt, d)
    };
    let step_ok = {
        let vn1 = tp.arena_mut().mk_fvar(11, nat);
        let vr1 = tp.arena_mut().mk_fvar(12, nat);
        let h_tm = mk_app2(tp.arena_mut(), r_uniq, vn1, vr1);
        let sn1 = mk_nat_suc(tp.arena_mut(), vn1);
        let e_sn_0 = tp.arena_mut().mk_eq_typed(nat, sn1, nz);
        let a_sn0 = tp.assume(e_sn_0);
        let neq0 = nat_suc_neq_zero_step(&mut tp, nl, vn1);
        let fls = tp.not_elim(l, neq0, a_sn0);
        let add_r1y = mk_app2(tp.arena_mut(), padd_c, vr1, vy);
        let goal_eq = tp.arena_mut().mk_eq_typed(nat, add_r1y, nz);
        let p_g = tp.false_elim(l, fls, goal_eq);
        let d1 = tp.disch(l, e_sn_0, p_g);
        let bt = tp.beta_n(r_uniq, &[sn1, add_r1y]);
        let p_s = tp.eq_mp_rev(bt, d1);
        let d2 = tp.disch(l, h_tm, p_s);
        tp.forall_intro_many(l, &[(11, nat), (12, nat)], d2)
    };
    let cj_bs = tp.conj(l, base_ok, step_ok);
    let r_0_ro_p = tp.mp(l, inst_rel, cj_bs);
    let bt_0 = tp.beta_n(r_uniq, &[nz, vr_o]);
    let imp_0 = tp.eq_mp(bt_0, r_0_ro_p);
    let r0 = tp.refl(nz);
    let ro_eq_0 = tp.mp(l, imp_0, r0);
    let ch_inst = tp.choice_inst(l, nat, pred_raw, nz);
    let p_ch = tp.mp(l, ch_inst, p_raw_0);
    let d_ro = tp.disch(l, pr_ro_tm, ro_eq_0);
    let uniq_ch = tp.inst_term(d_ro, vec![(5, nat, ch_tm)]);
    let ch_eq = tp.mp(l, uniq_ch, p_ch);
    let _ = tp.trans(u_mul, ch_eq);
    admit_tp(core, &tp, "pol_mul_zero")
}

#[allow(clippy::too_many_arguments)]
fn prove_pol_bslice_intro(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    pol_and_eq: Hash,
    pol_exists_eq: Hash,
    pol_bapp_nil: Hash,
    pol_bapp_cons: Hash,
    pol_blen_nil: Hash,
    pol_blen_cons: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let bapp_len_inj = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vp1 = a.mk_fvar(0, bytes);
        let vp2 = a.mk_fvar(1, bytes);
        let vs1 = a.mk_fvar(2, bytes);
        let vs2 = a.mk_fvar(3, bytes);

        let bapp_c = a.mk_const0(C_POL_BAPP);
        let blen_c = a.mk_const0(C_POL_BLEN);
        let blen_p1 = a.mk_app(blen_c, vp1);
        let blen_p2 = a.mk_app(blen_c, vp2);
        let h_len = a.mk_eq_typed(nat, blen_p1, blen_p2);
        let ba_p1_s1 = mk_app2(&mut a, bapp_c, vp1, vs1);
        let ba_p2_s2 = mk_app2(&mut a, bapp_c, vp2, vs2);
        let h_app = a.mk_eq_typed(bytes, ba_p1_s1, ba_p2_s2);
        let eq_p12 = a.mk_eq_typed(bytes, vp1, vp2);
        let eq_s12 = a.mk_eq_typed(bytes, vs1, vs2);
        let goal = mk_c_and(&mut a, eq_p12, eq_s12);
        let imp2 = mk_c_imp(&mut a, h_app, goal);
        let inner = mk_c_imp(&mut a, h_len, imp2);
        let fa3 = mk_c_forall(&mut a, 3, bytes, inner);
        let fa2 = mk_c_forall(&mut a, 2, bytes, fa3);
        let body = mk_c_forall(&mut a, 1, bytes, fa2);
        let pred = mk_lam(&mut a, 0, bytes, body);

        let mut tp = TheoryProof::new(&mut a);
        let ban = ref_core(core, &mut tp, pol_bapp_nil)?;
        let bac = ref_core(core, &mut tp, pol_bapp_cons)?;
        let bln = ref_core(core, &mut tp, pol_blen_nil)?;
        let blc = ref_core(core, &mut tp, pol_blen_cons)?;
        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
        let u_bnil_s = tp.sym(u_bnil);
        let nil_b = mk_nil(tp.arena_mut(), byte);

        let list_cases = {
            let vxs = tp.arena_mut().mk_fvar(20, bytes);
            let vh = tp.arena_mut().mk_fvar(21, byte);
            let vt = tp.arena_mut().mk_fvar(22, bytes);
            let e_nil = tp.arena_mut().mk_eq_typed(bytes, vxs, nil_b);
            let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let e_cons = tp.arena_mut().mk_eq_typed(bytes, vxs, c_ht);
            let ex_t = mk_c_exists(tp.arena_mut(), 22, bytes, e_cons);
            let ex_c = mk_c_exists(tp.arena_mut(), 21, byte, ex_t);
            let disj = mk_c_or(tp.arena_mut(), e_nil, ex_c);
            let p_c = mk_lam(tp.arena_mut(), 20, bytes, disj);
            let p0 = {
                let bt = tp.beta(p_c, nil_b);
                let (_, _, rhs) = dest_eq_res(&tp, bt.concl, "lc0")?;
                let (_, r_disj) = dest_app_res(&tp, rhs, "lc0 r")?;
                let rn = tp.refl(nil_b);
                let orl = tp.or_intro_l(l, rn, r_disj);
                tp.eq_mp_rev(bt, orl)
            };
            let ps = {
                let bt = tp.beta(p_c, c_ht);
                let (_, _, rhs) = dest_eq_res(&tp, bt.concl, "lcs")?;
                let (or_l, ex_h_tm) = dest_app_res(&tp, rhs, "lcs l")?;
                let (_, l_disj) = dest_app_res(&tp, or_l, "lcs l2")?;
                let (_, ex_h_pred) = dest_app_res(&tp, ex_h_tm, "lcs exh")?;
                let bt_h = tp.beta(ex_h_pred, vh);
                let (_, _, ex_t_tm) = dest_eq_res(&tp, bt_h.concl, "lcs ext")?;
                let (_, ex_t_pred) = dest_app_res(&tp, ex_t_tm, "lcs extp")?;
                let r_c = tp.refl(c_ht);
                let p_t = tp.exists_intro(l, bytes, ex_t_pred, vt, r_c);
                let p_t_f = tp.eq_mp_rev(bt_h, p_t);
                let p_h = tp.exists_intro(l, byte, ex_h_pred, vh, p_t_f);
                let or_r = tp.or_intro_r(l, l_disj, p_h);
                let p_g = tp.eq_mp_rev(bt, or_r);
                let ih_tm = tp.arena_mut().mk_app(p_c, vt);
                let d = tp.disch(l, ih_tm, p_g);
                tp.forall_intro_many(l, &[(21, byte), (22, bytes)], d)
            };
            list_induction_step(&mut tp, nl, byte, p_c, p0, ps)
        };

        // Base case: `vp1 = NIL`
        let p_nil = {
            let bt = tp.beta(pred, nil_b);
            let blen_nil_tm = tp.arena_mut().mk_app(blen_c, nil_b);
            let blen_p2_tm = tp.arena_mut().mk_app(blen_c, vp2);
            let h_len_0 = tp.arena_mut().mk_eq_typed(nat, blen_nil_tm, blen_p2_tm);
            let bapp_n_s1 = mk_app2(tp.arena_mut(), bapp_c, nil_b, vs1);
            let bapp_p2_s2 = mk_app2(tp.arena_mut(), bapp_c, vp2, vs2);
            let h_app_0 = tp.arena_mut().mk_eq_typed(bytes, bapp_n_s1, bapp_p2_s2);
            let a_len = tp.assume(h_len_0);
            let a_app = tp.assume(h_app_0);
            let c_p2_or = tp.forall_elim(l, list_cases, vp2);

            let e_p2_nil = tp.arena_mut().mk_eq_typed(bytes, vp2, nil_b);
            let b1 = {
                let a_p2n = tp.assume(e_p2_nil);
                let e_b1 = tp.app_eq(bapp_c, u_bnil_s);
                let r_s1 = tp.refl(vs1);
                let c_b1 = tp.mk_comb(e_b1, r_s1);
                let ban1 = tp.inst_term(ban, vec![(1, bytes, vs1)]);
                let rw1 = tp.trans(c_b1, ban1);
                let e_p2 = tp.app_eq(bapp_c, a_p2n);
                let r_s2 = tp.refl(vs2);
                let c_p2s = tp.mk_comb(e_p2, r_s2);
                let e_b2 = tp.app_eq(bapp_c, u_bnil_s);
                let c_b2 = tp.mk_comb(e_b2, r_s2);
                let ban2 = tp.inst_term(ban, vec![(1, bytes, vs2)]);
                let rw2 = tp.trans_chain(&[c_p2s, c_b2, ban2]);
                let rw1_s = tp.sym(rw1);
                let eq_s = tp.trans_chain(&[rw1_s, a_app, rw2]);
                let p2n_s = tp.sym(a_p2n);
                tp.conj(l, p2n_s, eq_s)
            };
            let b2 = {
                let vh = tp.arena_mut().mk_fvar(21, byte);
                let vt = tp.arena_mut().mk_fvar(22, bytes);
                let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
                let e_p2c = tp.arena_mut().mk_eq_typed(bytes, vp2, c_ht);
                let a_p2c = tp.assume(e_p2c);
                let e_ln = tp.app_eq(blen_c, u_bnil_s);
                let l_nil = tp.trans(e_ln, bln);
                let ub = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
                let ub_s = tp.sym(ub);
                let e_l1 = tp.app_eq(blen_c, a_p2c);
                let e_l2 = tp.app_eq(blen_c, ub_s);
                let blc_i = tp.inst_term(blc, vec![(2, byte, vh), (0, bytes, vt)]);
                let l_cons = tp.trans_chain(&[e_l1, e_l2, blc_i]);
                let l_nil_s = tp.sym(l_nil);
                let eq_0_suc = tp.trans_chain(&[l_nil_s, a_len, l_cons]);
                let eq_suc_0 = tp.sym(eq_0_suc);
                let blen_t = tp.arena_mut().mk_app(blen_c, vt);
                let neq0 = nat_suc_neq_zero_step(&mut tp, nl, blen_t);
                let fls = tp.not_elim(l, neq0, eq_suc_0);
                let e_np2 = tp.arena_mut().mk_eq_typed(bytes, nil_b, vp2);
                let e_s12 = tp.arena_mut().mk_eq_typed(bytes, vs1, vs2);
                let g0 = mk_c_and(tp.arena_mut(), e_np2, e_s12);
                let p_g = tp.false_elim(l, fls, g0);
                let (_, ex_tm) = dest_app_res(&tp, c_p2_or.concl, "ex_tm")?;
                let (_, ex_inner_lam) = dest_app_res(&tp, ex_tm, "ex_l")?;
                let a_ex = tp.assume(ex_tm);
                let ex_t_tm = tp.arena_mut().mk_app(ex_inner_lam, vh);
                let a_ext = tp.assume(ex_t_tm);
                let bt_h = tp.beta(ex_inner_lam, vh);
                let ex_t_s = tp.eq_mp(bt_h, a_ext);
                let p_from_t = tp.exists_elim(l, ex_t_s, 22, bytes, p_g);
                tp.exists_elim(l, a_ex, 21, byte, p_from_t)
            };
            let (_, ex_tm) = dest_app_res(&tp, c_p2_or.concl, "ex_tm2")?;
            let d_b1 = tp.disch(l, e_p2_nil, b1);
            let d_b2 = tp.disch(l, ex_tm, b2);
            let res = tp.or_elim(l, c_p2_or, d_b1, d_b2);
            let d = tp.disch_many(l, &[h_len_0, h_app_0], res);
            let all = tp.forall_intro_many(l, &[(1, bytes), (2, bytes), (3, bytes)], d);
            tp.eq_mp_rev(bt, all)
        };

        // Step case: `vp1 = CONS h t`
        let p_step = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let ih_tm = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_tm);
            let bt_vt = tp.beta(pred, vt);
            let ih_body = tp.eq_mp(bt_vt, a_ih);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let blen_ht = tp.arena_mut().mk_app(blen_c, cons_ht);
            let blen_p2 = tp.arena_mut().mk_app(blen_c, vp2);
            let h_len_c = tp.arena_mut().mk_eq_typed(nat, blen_ht, blen_p2);
            let bapp_ht_s1 = mk_app2(tp.arena_mut(), bapp_c, cons_ht, vs1);
            let bapp_p2_s2 = mk_app2(tp.arena_mut(), bapp_c, vp2, vs2);
            let h_app_c = tp.arena_mut().mk_eq_typed(bytes, bapp_ht_s1, bapp_p2_s2);
            let a_len = tp.assume(h_len_c);
            let a_app = tp.assume(h_app_c);

            let c_p2_or = tp.forall_elim(l, list_cases, vp2);
            let e_p2_nil = tp.arena_mut().mk_eq_typed(bytes, vp2, nil_b);
            let e_ht_p2 = tp.arena_mut().mk_eq_typed(bytes, cons_ht, vp2);
            let e_s12 = tp.arena_mut().mk_eq_typed(bytes, vs1, vs2);
            let g_step = mk_c_and(tp.arena_mut(), e_ht_p2, e_s12);
            let ub_ht = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let ub_ht_s = tp.sym(ub_ht);
            let e_lht = tp.app_eq(blen_c, ub_ht_s);
            let blc_ht = tp.inst_term(blc, vec![(2, byte, vh), (0, bytes, vt)]);
            let l_ht = tp.trans(e_lht, blc_ht);

            let b1 = {
                let a_p2n = tp.assume(e_p2_nil);
                let e1 = tp.app_eq(blen_c, a_p2n);
                let e2 = tp.app_eq(blen_c, u_bnil_s);
                let l_p2 = tp.trans_chain(&[e1, e2, bln]);
                let l_ht_s = tp.sym(l_ht);
                let eq_s0 = tp.trans_chain(&[l_ht_s, a_len, l_p2]);
                let blen_t = tp.arena_mut().mk_app(blen_c, vt);
                let neq0 = nat_suc_neq_zero_step(&mut tp, nl, blen_t);
                let fls = tp.not_elim(l, neq0, eq_s0);
                tp.false_elim(l, fls, g_step)
            };
            let b2 = {
                let vh2 = tp.arena_mut().mk_fvar(21, byte);
                let vt2 = tp.arena_mut().mk_fvar(22, bytes);
                let cons_h2t2 = mk_cons(tp.arena_mut(), byte, vh2, vt2);
                let e_p2c = tp.arena_mut().mk_eq_typed(bytes, vp2, cons_h2t2);
                let a_p2c = tp.assume(e_p2c);
                let ub_h2t2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh2, vt2])?;
                let ub_h2t2_s = tp.sym(ub_h2t2);
                let e1 = tp.app_eq(blen_c, a_p2c);
                let e2 = tp.app_eq(blen_c, ub_h2t2_s);
                let blc_2 = tp.inst_term(blc, vec![(2, byte, vh2), (0, bytes, vt2)]);
                let l_p2 = tp.trans_chain(&[e1, e2, blc_2]);
                let l_ht_s = tp.sym(l_ht);
                let eq_sucs = tp.trans_chain(&[l_ht_s, a_len, l_p2]);
                let eq_lt = nat_suc_inj_step(&mut tp, nl, eq_sucs)?;
                let bapp_t_s1 = mk_app2(tp.arena_mut(), bapp_c, vt, vs1);
                let bapp_t2_s2 = mk_app2(tp.arena_mut(), bapp_c, vt2, vs2);
                let rw_l = {
                    let e_a = tp.app_eq(bapp_c, ub_ht_s);
                    let r_s1 = tp.refl(vs1);
                    let c_a = tp.mk_comb(e_a, r_s1);
                    let bac1 = tp.inst_term(bac, vec![(2, byte, vh), (0, bytes, vt), (1, bytes, vs1)]);
                    let ub_1 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, bapp_t_s1])?;
                    tp.trans_chain(&[c_a, bac1, ub_1])
                };
                let rw_r = {
                    let e_p = tp.app_eq(bapp_c, a_p2c);
                    let r_s2 = tp.refl(vs2);
                    let c_p = tp.mk_comb(e_p, r_s2);
                    let e_a = tp.app_eq(bapp_c, ub_h2t2_s);
                    let c_a = tp.mk_comb(e_a, r_s2);
                    let bac2 = tp.inst_term(bac, vec![(2, byte, vh2), (0, bytes, vt2), (1, bytes, vs2)]);
                    let ub_2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh2, bapp_t2_s2])?;
                    tp.trans_chain(&[c_p, c_a, bac2, ub_2])
                };
                let rw_l_s = tp.sym(rw_l);
                let eq_cons = tp.trans_chain(&[rw_l_s, a_app, rw_r]);
                let h_and_t = list_cons_inj_step(&mut tp, nl, byte, eq_cons);
                let eq_h = tp.conj_l(l, h_and_t);
                let eq_bapp_t = tp.conj_r(l, h_and_t);
                let ih_i = tp.forall_elim_many(l, ih_body, &[vt2, vs1, vs2]);
                let t_and_s = tp.mp_many(l, ih_i, &[eq_lt, eq_bapp_t]);
                let eq_t = tp.conj_l(l, t_and_s);
                let eq_s = tp.conj_r(l, t_and_s);
                let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);
                let eq_c2 = tp.app2_eq(cons_c, eq_h, eq_t);
                let p2c_s = tp.sym(a_p2c);
                let eq_ht_p2 = tp.trans(eq_c2, p2c_s);
                let p_g = tp.conj(l, eq_ht_p2, eq_s);
                let (_, ex_tm) = dest_app_res(&tp, c_p2_or.concl, "ex_tms")?;
                let (_, ex_inner_lam) = dest_app_res(&tp, ex_tm, "ex_ls")?;
                let a_ex = tp.assume(ex_tm);
                let ex_t_tm = tp.arena_mut().mk_app(ex_inner_lam, vh2);
                let a_ext = tp.assume(ex_t_tm);
                let bt_h2 = tp.beta(ex_inner_lam, vh2);
                let ex_t_s = tp.eq_mp(bt_h2, a_ext);
                let p_from_t = tp.exists_elim(l, ex_t_s, 22, bytes, p_g);
                tp.exists_elim(l, a_ex, 21, byte, p_from_t)
            };
            let (_, ex_tm) = dest_app_res(&tp, c_p2_or.concl, "ex_tms2")?;
            let d_b1 = tp.disch(l, e_p2_nil, b1);
            let d_b2 = tp.disch(l, ex_tm, b2);
            let res = tp.or_elim(l, c_p2_or, d_b1, d_b2);
            let d = tp.disch_many(l, &[h_len_c, h_app_c], res);
            let all = tp.forall_intro_many(l, &[(1, bytes), (2, bytes), (3, bytes)], d);
            let bt_ht = tp.beta(pred, cons_ht);
            let p_c = tp.eq_mp_rev(bt_ht, all);
            let d_ih = tp.disch(l, ih_tm, p_c);
            tp.forall_intro_many(l, &[(10, byte), (11, bytes)], d_ih)
        };

        let all_p1 = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_step);
        let inst_p1 = tp.forall_elim(l, all_p1, vp1);
        let _ = tp.forall_elim_many(l, inst_p1, &[vp2, vs1, vs2]);
        admit_tp(core, &tp, "pol_bapp_len_inj")?
    };

    let mut a = TheoryArena::new();
    register_policy_laws_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let vbs = a.mk_fvar(0, bytes);
    let voff = a.mk_fvar(1, nat);
    let vlen = a.mk_fvar(2, nat);
    let vsub = a.mk_fvar(3, bytes);
    let vpre = a.mk_fvar(4, bytes);
    let vsuf = a.mk_fvar(5, bytes);
    let vsub2 = a.mk_fvar(6, bytes);

    let bapp_c = a.mk_const0(C_POL_BAPP);
    let blen_c = a.mk_const0(C_POL_BLEN);
    let blen_pre = a.mk_app(blen_c, vpre);
    let blen_sub = a.mk_app(blen_c, vsub);
    let h1 = a.mk_eq_typed(nat, blen_pre, voff);
    let h2 = a.mk_eq_typed(nat, blen_sub, vlen);
    let ba_ss = mk_app2(&mut a, bapp_c, vsub, vsuf);
    let ba_all = mk_app2(&mut a, bapp_c, vpre, ba_ss);
    let h3 = a.mk_eq_typed(bytes, ba_all, vbs);

    let mut tp = TheoryProof::new(&mut a);
    let pa = ref_core(core, &mut tp, pol_and_eq)?;
    let pe_raw = ref_core(core, &mut tp, pol_exists_eq)?;
    let pe_b = tp.inst_type(pe_raw, vec![(0, bytes)]);
    let inj = ref_core(core, &mut tp, bapp_len_inj)?;

    let a1 = tp.assume(h1);
    let a2 = tp.assume(h2);
    let a3 = tp.assume(h3);

    let u_sl = unfold_const_app(core, &mut tp, C_POL_BSLICE, &[], &[vbs, voff, vlen])?;
    let (_, _, ch_tm) = dest_eq_res(&tp, u_sl.concl, "sl ch")?;
    let (_, pred_raw) = dest_app_res(&tp, ch_tm, "sl pred")?;

    let mk_rel_std = |tp: &mut TheoryProof<'_>, s_tm: TermId| -> Result<Step, String> {
        let u_rel = unfold_const_app(core, tp, C_POL_BSLICE_REL, &[], &[vbs, voff, vlen, s_tm])?;
        let vp_v = tp.arena_mut().mk_fvar(20, bytes);
        let vs_v = tp.arena_mut().mk_fvar(21, bytes);
        let bl_p = tp.arena_mut().mk_app(blen_c, vp_v);
        let bl_s = tp.arena_mut().mk_app(blen_c, s_tm);
        let e1_tm = tp.arena_mut().mk_eq_typed(nat, bl_p, voff);
        let e2_tm = tp.arena_mut().mk_eq_typed(nat, bl_s, vlen);
        let ba_ss = mk_app2(tp.arena_mut(), bapp_c, s_tm, vs_v);
        let ba_all = mk_app2(tp.arena_mut(), bapp_c, vp_v, ba_ss);
        let e3_tm = tp.arena_mut().mk_eq_typed(bytes, ba_all, vbs);
        let c1 = tp.refl(e1_tm);
        let c2 = tp.refl(e2_tm);
        let c3 = tp.refl(e3_tm);
        let a23 = mk_comb2(tp, pa, c2, c3);
        let a123 = mk_comb2(tp, pa, c1, a23);
        let abs_s = tp.abs(21, bytes, a123);
        let ex_s = tp.mk_comb(pe_b, abs_s);
        let abs_p = tp.abs(20, bytes, ex_s);
        let ex_p = tp.mk_comb(pe_b, abs_p);
        Ok(tp.trans(u_rel, ex_p))
    };

    let p_rel_sub = {
        let eq_std = mk_rel_std(&mut tp, vsub)?;
        let (_, _, ex_p_tm) = dest_eq_res(&tp, eq_std.concl, "ex_p_tm")?;
        let (_, ex_p_pred) = dest_app_res(&tp, ex_p_tm, "ex_p_pred")?;
        let bt_p = tp.beta(ex_p_pred, vpre);
        let (_, _, ex_s_tm) = dest_eq_res(&tp, bt_p.concl, "ex_s_tm")?;
        let (_, ex_s_pred) = dest_app_res(&tp, ex_s_tm, "ex_s_pred")?;
        let cj23 = tp.conj(l, a2, a3);
        let cj = tp.conj(l, a1, cj23);
        let ex1 = tp.exists_intro(l, bytes, ex_s_pred, vsuf, cj);
        let ex1_f = tp.eq_mp_rev(bt_p, ex1);
        let ex2 = tp.exists_intro(l, bytes, ex_p_pred, vpre, ex1_f);
        let p_rel = tp.eq_mp_rev(eq_std, ex2);
        let bt_r = tp.beta(pred_raw, vsub);
        tp.eq_mp_rev(bt_r, p_rel)
    };

    let uniq_s2 = {
        let h_s2 = tp.arena_mut().mk_app(pred_raw, vsub2);
        let a_s2 = tp.assume(h_s2);
        let bt_s2 = tp.beta(pred_raw, vsub2);
        let r_s2 = tp.eq_mp(bt_s2, a_s2);
        let eq_std = mk_rel_std(&mut tp, vsub2)?;
        let ex_p = tp.eq_mp(eq_std, r_s2);
        let (_, ex_p_lam) = dest_app_res(&tp, ex_p.concl, "ex_p_lam")?;
        let vp2 = tp.arena_mut().mk_fvar(20, bytes);
        let vs2 = tp.arena_mut().mk_fvar(21, bytes);
        let ex_s_tm = tp.arena_mut().mk_app(ex_p_lam, vp2);
        let a_exs = tp.assume(ex_s_tm);
        let bt_p2 = tp.beta(ex_p_lam, vp2);
        let ex_s = tp.eq_mp(bt_p2, a_exs);
        let (_, ex_s_lam) = dest_app_res(&tp, ex_s.concl, "ex_s_lam")?;
        let body_tm = tp.arena_mut().mk_app(ex_s_lam, vs2);
        let a_body = tp.assume(body_tm);
        let bt_s2_b = tp.beta(ex_s_lam, vs2);
        let cj = tp.eq_mp(bt_s2_b, a_body);
        let p2_len = tp.conj_l(l, cj);
        let c23 = tp.conj_r(l, cj);
        let s2_len = tp.conj_l(l, c23);
        let p2_app = tp.conj_r(l, c23);

        let a1_s = tp.sym(a1);
        let eq_pre_len = tp.trans(p2_len, a1_s);
        let a3_s = tp.sym(a3);
        let eq_full = tp.trans(p2_app, a3_s);
        let bapp_s2_suf2 = mk_app2(tp.arena_mut(), bapp_c, vsub2, vs2);
        let bapp_s_suf = mk_app2(tp.arena_mut(), bapp_c, vsub, vsuf);
        let inj1 = tp.inst_term(
            inj,
            vec![
                (0, bytes, vp2),
                (1, bytes, vpre),
                (2, bytes, bapp_s2_suf2),
                (3, bytes, bapp_s_suf),
            ],
        );
        let m1 = tp.mp_many(l, inj1, &[eq_pre_len, eq_full]);
        let eq_tail = tp.conj_r(l, m1);
        let a2_s = tp.sym(a2);
        let eq_sub_len = tp.trans(s2_len, a2_s);
        let inj2 = tp.inst_term(
            inj,
            vec![
                (0, bytes, vsub2),
                (1, bytes, vsub),
                (2, bytes, vs2),
                (3, bytes, vsuf),
            ],
        );
        let m2 = tp.mp_many(l, inj2, &[eq_sub_len, eq_tail]);
        let eq_s2_s = tp.conj_l(l, m2);
        let p1 = tp.exists_elim(l, ex_s, 21, bytes, eq_s2_s);
        let p2 = tp.exists_elim(l, ex_p, 20, bytes, p1);
        tp.disch(l, h_s2, p2)
    };

    let ch_inst = tp.choice_inst(l, bytes, pred_raw, vsub);
    let p_ch = tp.mp(l, ch_inst, p_rel_sub);
    let uniq_i = tp.inst_term(uniq_s2, vec![(6, bytes, ch_tm)]);
    let ch_eq_sub = tp.mp(l, uniq_i, p_ch);
    let eq_final = tp.trans(u_sl, ch_eq_sub);
    let _ = tp.disch_many(l, &[h1, h2, h3], eq_final);
    admit_tp(core, &tp, "pol_bslice_intro")
}

fn prove_pol_le64_of_8_eq(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    pol_and_eq: Hash,
    pol_exists_eq: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let mut a = TheoryArena::new();
    register_policy_laws_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let bvars: Vec<TermId> = (0..8u32).map(|i| a.mk_fvar(i, byte)).collect();
    let bcons = a.mk_const0(C_BCONS);
    let bnil = a.mk_const0(C_BNIL);
    let mut bs8 = bnil;
    for &bv in bvars.iter().rev() {
        bs8 = mk_app2(&mut a, bcons, bv, bs8);
    }

    let u16_c = a.mk_const0(C_POL_U16_LE);
    let add_c = a.mk_const0(C_POL_ADD);
    let mul_c = a.mk_const0(C_POL_MUL);
    let p16 = a.mk_const0(C_POL_N65536);
    let w0 = mk_app2(&mut a, u16_c, bvars[0], bvars[1]);
    let w1 = mk_app2(&mut a, u16_c, bvars[2], bvars[3]);
    let w2 = mk_app2(&mut a, u16_c, bvars[4], bvars[5]);
    let w3 = mk_app2(&mut a, u16_c, bvars[6], bvars[7]);
    let m3 = mk_app2(&mut a, mul_c, p16, w3);
    let t3 = mk_app2(&mut a, add_c, w2, m3);
    let m2 = mk_app2(&mut a, mul_c, p16, t3);
    let t2 = mk_app2(&mut a, add_c, w1, m2);
    let m1 = mk_app2(&mut a, mul_c, p16, t2);
    let rhs_val = mk_app2(&mut a, add_c, w0, m1);

    let mut tp = TheoryProof::new(&mut a);
    let pa = ref_core(core, &mut tp, pol_and_eq)?;
    let pe_raw = ref_core(core, &mut tp, pol_exists_eq)?;
    let pe_byte = tp.inst_type(pe_raw, vec![(0, byte)]);

    let u_le = unfold_const_app(core, &mut tp, C_POL_LE64_OF_8, &[], &[bs8])?;
    let (_, _, ch_tm) = dest_eq_res(&tp, u_le.concl, "le64 ch")?;
    let (_, pred_raw) = dest_app_res(&tp, ch_tm, "le64 pred")?;

    let vn_o = tp.arena_mut().mk_fvar(20, nat);
    let c_vars: Vec<TermId> = (21..29u32).map(|i| tp.arena_mut().mk_fvar(i, byte)).collect();
    let mut cs8 = bnil;
    for &cv in c_vars.iter().rev() {
        cs8 = mk_app2(tp.arena_mut(), bcons, cv, cs8);
    }
    let cw0 = mk_app2(tp.arena_mut(), u16_c, c_vars[0], c_vars[1]);
    let cw1 = mk_app2(tp.arena_mut(), u16_c, c_vars[2], c_vars[3]);
    let cw2 = mk_app2(tp.arena_mut(), u16_c, c_vars[4], c_vars[5]);
    let cw3 = mk_app2(tp.arena_mut(), u16_c, c_vars[6], c_vars[7]);
    let m3 = mk_app2(tp.arena_mut(), mul_c, p16, cw3);
    let ct3 = mk_app2(tp.arena_mut(), add_c, cw2, m3);
    let m2 = mk_app2(tp.arena_mut(), mul_c, p16, ct3);
    let ct2 = mk_app2(tp.arena_mut(), add_c, cw1, m2);
    let m1 = mk_app2(tp.arena_mut(), mul_c, p16, ct2);
    let c_val = mk_app2(tp.arena_mut(), add_c, cw0, m1);

    let eq_pred_no = {
        let p_no = tp.beta(pred_raw, vn_o);
        let e1_tm = tp.arena_mut().mk_eq_typed(bytes, bs8, cs8);
        let e2_tm = tp.arena_mut().mk_eq_typed(nat, vn_o, c_val);
        let e1 = tp.refl(e1_tm);
        let e2 = tp.refl(e2_tm);
        let mut cur = mk_comb2(&mut tp, pa, e1, e2);
        for i in (21..29u32).rev() {
            let abs_i = tp.abs(i, byte, cur);
            cur = tp.mk_comb(pe_byte, abs_i);
        }
        tp.trans(p_no, cur)
    };

    let p_raw_val = {
        let eq_at_val = tp.inst_term(eq_pred_no, vec![(20, nat, rhs_val)]);
        let (_, _, mut cur_ex_tm) = dest_eq_res(&tp, eq_at_val.concl, "le64 ex0")?;
        let mut ex_preds: Vec<(TermId, Step)> = Vec::with_capacity(8);
        for &bv in &bvars {
            let (_, pred_i) = dest_app_res(&tp, cur_ex_tm, "le64 pred_i")?;
            let bt_i = tp.beta(pred_i, bv);
            let (_, _, next_tm) = dest_eq_res(&tp, bt_i.concl, "le64 next_i")?;
            ex_preds.push((pred_i, bt_i));
            cur_ex_tm = next_tm;
        }
        let r_bs = tp.refl(bs8);
        let r_val = tp.refl(rhs_val);
        let mut cur = tp.conj(l, r_bs, r_val);
        for i in (0..8usize).rev() {
            let (pred_i, bt_i) = ex_preds[i];
            let folded = tp.eq_mp_rev(bt_i, cur);
            cur = tp.exists_intro(l, byte, pred_i, bvars[i], folded);
        }
        tp.eq_mp_rev(eq_at_val, cur)
    };

    let uniq_no = {
        let h_no = tp.arena_mut().mk_app(pred_raw, vn_o);
        let a_no = tp.assume(h_no);
        let ex0 = tp.eq_mp(eq_pred_no, a_no);
        let mut ex_steps = Vec::with_capacity(8);
        let mut cur_ex = ex0;
        for (i, &var) in c_vars.iter().enumerate() {
            let (_, lam) = dest_app_res(&tp, cur_ex.concl, "le64 ex lam")?;
            let next_tm = tp.arena_mut().mk_app(lam, var);
            ex_steps.push((cur_ex, 21 + i as u32));
            let a_next = tp.assume(next_tm);
            let bt_n = tp.beta(lam, var);
            cur_ex = tp.eq_mp(bt_n, a_next);
        }
        let eq_lists = tp.conj_l(l, cur_ex);
        let eq_n_cval = tp.conj_r(l, cur_ex);

        let mut b_eqs = Vec::with_capacity(8);
        let mut cur_eq = eq_lists;
        for _ in 0..8usize {
            let (_, lhs, rhs) = dest_eq_res(&tp, cur_eq.concl, "le64 list eq")?;
            let (l1, ltl) = dest_app_res(&tp, lhs, "l1")?;
            let (_, lhd) = dest_app_res(&tp, l1, "l2")?;
            let (r1, rtl) = dest_app_res(&tp, rhs, "r1")?;
            let (_, rhd) = dest_app_res(&tp, r1, "r2")?;
            let ul = unfold_const_app(core, &mut tp, C_BCONS, &[], &[lhd, ltl])?;
            let ur = unfold_const_app(core, &mut tp, C_BCONS, &[], &[rhd, rtl])?;
            let ul_s = tp.sym(ul);
            let eq_c = tp.trans_chain(&[ul_s, cur_eq, ur]);
            let pair = list_cons_inj_step(&mut tp, nl, byte, eq_c);
            let hd_eq = tp.conj_l(l, pair);
            b_eqs.push(tp.sym(hd_eq));
            cur_eq = tp.conj_r(l, pair);
        }
        let rw_w0 = tp.app2_eq(u16_c, b_eqs[0], b_eqs[1]);
        let rw_w1 = tp.app2_eq(u16_c, b_eqs[2], b_eqs[3]);
        let rw_w2 = tp.app2_eq(u16_c, b_eqs[4], b_eqs[5]);
        let rw_w3 = tp.app2_eq(u16_c, b_eqs[6], b_eqs[7]);
        let r_p16 = tp.refl(p16);
        let rw_m3 = tp.app2_eq(mul_c, r_p16, rw_w3);
        let rw_t3 = tp.app2_eq(add_c, rw_w2, rw_m3);
        let rw_m2 = tp.app2_eq(mul_c, r_p16, rw_t3);
        let rw_t2 = tp.app2_eq(add_c, rw_w1, rw_m2);
        let rw_m1 = tp.app2_eq(mul_c, r_p16, rw_t2);
        let rw_val = tp.app2_eq(add_c, rw_w0, rw_m1);
        let mut p = tp.trans(eq_n_cval, rw_val);
        for (ex_s, vid) in ex_steps.into_iter().rev() {
            p = tp.exists_elim(l, ex_s, vid, byte, p);
        }
        tp.disch(l, h_no, p)
    };

    let ch_inst = tp.choice_inst(l, nat, pred_raw, rhs_val);
    let p_ch = tp.mp(l, ch_inst, p_raw_val);
    let uniq_i = tp.inst_term(uniq_no, vec![(20, nat, ch_tm)]);
    let ch_eq = tp.mp(l, uniq_i, p_ch);
    let _ = tp.trans(u_le, ch_eq);
    admit_tp(core, &tp, "pol_le64_of_8_eq")
}

/// Builds a concrete `Bytes` literal term `[b0, b1, ...]` using `C_BCONS`/`C_B8`/`C_NIB`/`C_BNIL`
/// matching `specs/policy/launcher.c` byte for byte.
pub fn mk_policy_bytes_lit(a: &mut HolArena, bs: &[u8]) -> TermId {
    let bcons = a.mk_const0(C_BCONS);
    let mut acc = a.mk_const0(C_BNIL);
    for &b in bs.iter().rev() {
        let bt = mk_byte_lit(a, b);
        acc = mk_app2(a, bcons, bt, acc);
    }
    acc
}

#[allow(clippy::too_many_arguments)]
fn prove_non_vacuity_disproof(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    pol_and_eq: Hash,
    pol_bapp_nil: Hash,
    pol_bapp_cons: Hash,
    pol_blen_nil: Hash,
    pol_blen_cons: Hash,
    pol_bslice_intro: Hash,
    pol_le64_of_8_eq: Hash,
    pol_u16_le_eq: Hash,
    pol_add_zero: Hash,
    pol_add_suc: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let h_pol_bytes = [0xA1u8; POLICY_HASH_LEN];
    let h_con_bytes = [0xB2u8; POLICY_HASH_LEN];
    let (s0, mut bad_s1, _) = PolicyStateV2::sample_chain(&h_pol_bytes, &h_con_bytes);
    bad_s1.tamper_flag_0 = 1; // Violates `0x301a0086` (`0x301a0070 s_new = 0`)!
    let s_cur_bytes = s0.encode();
    let bad_s_new_bytes = bad_s1.encode();

    let mut a = TheoryArena::new();
    register_policy_laws_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let hp_tm = mk_policy_bytes_lit(&mut a.arena, &h_pol_bytes);
    let hc_tm = mk_policy_bytes_lit(&mut a.arena, &h_con_bytes);
    let sc_tm = mk_policy_bytes_lit(&mut a.arena, &s_cur_bytes);
    let sn_tm = mk_policy_bytes_lit(&mut a.arena, &bad_s_new_bytes);
    let act_c = a.mk_const0(C_ACTIVATE_AUTHORIZED);
    let c1 = a.mk_app(act_c, hp_tm);
    let c2 = a.mk_app(c1, hc_tm);
    let c3 = a.mk_app(c2, sc_tm);
    let claim_tm = a.mk_app(c3, sn_tm);

    let mut tp = TheoryProof::new(&mut a);
    let pa = ref_core(core, &mut tp, pol_and_eq)?;
    let a_claim = tp.assume(claim_tm);

    // 1. Unfold `0x301a0100` -> extract `0x301a0086 sn_tm`!
    let u_act = unfold_const_app(
        core,
        &mut tp,
        C_ACTIVATE_AUTHORIZED,
        &[],
        &[hp_tm, hc_tm, sc_tm, sn_tm],
    )?;
    let mut cur = tp.eq_mp(u_act, a_claim);
    for _ in 0..5 {
        let (f, r) = dest_app_res(&tp, cur.concl, "act and r")?;
        let (_, l_tm) = dest_app_res(&tp, f, "act and l")?;
        let rl = tp.refl(l_tm);
        let rr = tp.refl(r);
        let rw = mk_comb2(&mut tp, pa, rl, rr);
        let std_c = tp.eq_mp(rw, cur);
        cur = tp.conj_r(l, std_c);
    }
    let c6 = {
        let (f, r) = dest_app_res(&tp, cur.concl, "act c67 r")?;
        let (_, l_tm) = dest_app_res(&tp, f, "act c67 l")?;
        let rl = tp.refl(l_tm);
        let rr = tp.refl(r);
        let rw = mk_comb2(&mut tp, pa, rl, rr);
        let std_c = tp.eq_mp(rw, cur);
        tp.conj_l(l, std_c)
    };

    // 2. Unfold `0x301a0086 sn_tm` -> extract `0x301a0070 sn_tm = 0`!
    let u_c6 = unfold_const_app(core, &mut tp, C_POL_CLAUSE_6, &[], &[sn_tm])?;
    let c6_body = tp.eq_mp(u_c6, c6);
    let t0_eq_0 = {
        let (f, r) = dest_app_res(&tp, c6_body.concl, "c6 r")?;
        let (_, l_tm) = dest_app_res(&tp, f, "c6 l")?;
        let rl = tp.refl(l_tm);
        let rr = tp.refl(r);
        let rw = mk_comb2(&mut tp, pa, rl, rr);
        let std_c = tp.eq_mp(rw, c6_body);
        tp.conj_l(l, std_c)
    };

    // 3. Unfold `0x301a0070 sn_tm` -> `0x301a0036 sn_tm off776` -> `0x301a0035 (0x301a0033 sn_tm off776 0x301a001d)`!
    let u_70 = unfold_const_app(core, &mut tp, 0x301A_0070, &[], &[sn_tm])?;
    let (_, _, r70) = dest_eq_res(&tp, u_70.concl, "u70")?;
    let (_, off776_tm) = dest_app_res(&tp, r70, "off776")?;
    let u_36 = unfold_const_app(core, &mut tp, C_POL_READ_LE64, &[], &[sn_tm, off776_tm])?;
    let eq_70_to_35 = tp.trans(u_70, u_36);
    let (_, _, r35) = dest_eq_res(&tp, eq_70_to_35.concl, "r35")?;
    let (le64_c, _) = dest_app_res(&tp, r35, "sl_tm")?;

    // 4. Evaluate `off776_tm = nat_lit(776)` and `0x301a001d = nat_lit(8)`!
    let eval_u16_eq_unary = |tp: &mut TheoryProof<'_>, lo_b: u8, hi_b: u8| -> Result<Step, String> {
        let lo_tm = mk_byte_lit(tp.arena_mut(), lo_b);
        let hi_tm = mk_byte_lit(tp.arena_mut(), hi_b);
        let u16_r = ref_core(core, tp, pol_u16_le_eq)?;
        let u16_i = tp.inst_term(u16_r, vec![(0, byte, lo_tm), (1, byte, hi_tm)]);
        let b_lo = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, &bundle.num, lo_b);
        let b_hi = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, &bundle.num, hi_b);
        let p8 = ref_core(core, tp, bundle.num.pow2_8_eq_num)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let m_rw = tp.app2_eq(mul_c, p8, b_hi);
        let m_val = crate::num_lemmas::prove_cf_mul(tp, prov, &bundle.num, 256, u64::from(hi_b));
        let m_eq = tp.trans(m_rw, m_val);
        let a_rw = tp.app2_eq(add_c, b_lo, m_eq);
        let a_val = crate::num_lemmas::prove_cf_add(
            tp,
            prov,
            &bundle.num,
            u64::from(lo_b),
            256 * u64::from(hi_b),
        );
        let num_val = (u64::from(lo_b) + 256 * u64::from(hi_b)) as u32;
        let unary_eq = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, &bundle.num, num_val);
        let unary_s = tp.sym(unary_eq);
        Ok(tp.trans_chain(&[u16_i, a_rw, a_val, unary_s]))
    };
    let off776_eq = eval_u16_eq_unary(&mut tp, 0x08, 0x03)?;
    let n8_eq = {
        let u_1d = unfold_const_app(core, &mut tp, C_POL_N8, &[], &[])?;
        let eq8 = eval_u16_eq_unary(&mut tp, 0x08, 0x00)?;
        tp.trans(u_1d, eq8)
    };

    // 5. Prove `0x301a0033 sn_tm off776_tm 0x301a001d = [1, 0, 0, 0, 0, 0, 0, 0]`!
    let pre_tm = mk_policy_bytes_lit(tp.arena_mut(), &bad_s_new_bytes[0..776]);
    let sub_tm = mk_policy_bytes_lit(tp.arena_mut(), &bad_s_new_bytes[776..784]);
    let suf_tm = mk_policy_bytes_lit(tp.arena_mut(), &bad_s_new_bytes[784..816]);

    let bln = ref_core(core, &mut tp, pol_blen_nil)?;
    let blc = ref_core(core, &mut tp, pol_blen_cons)?;
    let ban = ref_core(core, &mut tp, pol_bapp_nil)?;
    let bac = ref_core(core, &mut tp, pol_bapp_cons)?;
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);

    let eval_blen = |tp: &mut TheoryProof<'_>, bs: &[u8]| -> Step {
        let mut cur_eq = bln;
        let mut tail_tm = tp.arena_mut().mk_const0(C_BNIL);
        for &bval in bs.iter().rev() {
            let b_tm = mk_byte_lit(tp.arena_mut(), bval);
            let step = tp.inst_term(blc, vec![(2, byte, b_tm), (0, bytes, tail_tm)]);
            let s_eq = tp.app_eq(suc_c, cur_eq);
            cur_eq = tp.trans(step, s_eq);
            tail_tm = mk_app2(tp.arena_mut(), bcons_c, b_tm, tail_tm);
        }
        cur_eq
    };
    let eval_bapp = |tp: &mut TheoryProof<'_>, xs: &[u8], ys_tm: TermId| -> Step {
        let mut cur_eq = tp.inst_term(ban, vec![(1, bytes, ys_tm)]);
        let mut tail_tm = tp.arena_mut().mk_const0(C_BNIL);
        for &bval in xs.iter().rev() {
            let b_tm = mk_byte_lit(tp.arena_mut(), bval);
            let step = tp.inst_term(
                bac,
                vec![(2, byte, b_tm), (0, bytes, tail_tm), (1, bytes, ys_tm)],
            );
            let bc_b = tp.arena_mut().mk_app(bcons_c, b_tm);
            let a_eq = tp.app_eq(bc_b, cur_eq);
            cur_eq = tp.trans(step, a_eq);
            tail_tm = mk_app2(tp.arena_mut(), bcons_c, b_tm, tail_tm);
        }
        cur_eq
    };

    let pre_len_u = eval_blen(&mut tp, &bad_s_new_bytes[0..776]);
    let off776_s = tp.sym(off776_eq);
    let pre_len = tp.trans(pre_len_u, off776_s);
    let sub_len_u = eval_blen(&mut tp, &bad_s_new_bytes[776..784]);
    let n8_s = tp.sym(n8_eq);
    let sub_len = tp.trans(sub_len_u, n8_s);
    let sub_suf_eq = eval_bapp(&mut tp, &bad_s_new_bytes[776..784], suf_tm);
    let (_, _, sub_suf_lit) = dest_eq_res(&tp, sub_suf_eq.concl, "sub_suf")?;
    let pre_rest_eq = eval_bapp(&mut tp, &bad_s_new_bytes[0..776], sub_suf_lit);
    let bapp_c = tp.arena_mut().mk_const0(C_POL_BAPP);
    let bapp_pre = tp.arena_mut().mk_app(bapp_c, pre_tm);
    let ap_bapp = tp.app_eq(bapp_pre, sub_suf_eq);
    let full_bapp = tp.trans(ap_bapp, pre_rest_eq);

    let bsl_r = ref_core(core, &mut tp, pol_bslice_intro)?;
    let pol_n8_tm = tp.arena_mut().mk_const0(C_POL_N8);
    let bsl_i = tp.inst_term(
        bsl_r,
        vec![
            (0, bytes, sn_tm),
            (1, nat, off776_tm),
            (2, nat, pol_n8_tm),
            (3, bytes, sub_tm),
            (4, bytes, pre_tm),
            (5, bytes, suf_tm),
        ],
    );
    let sl_eq_sub = tp.mp_many(l, bsl_i, &[pre_len, sub_len, full_bapp]);

    // 6. Evaluate `0x301a0035 [1,0,0,0,0,0,0,0] = SUC mul_rest` -> contradicts `= 0`!
    let b0 = mk_byte_lit(tp.arena_mut(), 0);
    let b1 = mk_byte_lit(tp.arena_mut(), 1);
    let le64_r = ref_core(core, &mut tp, pol_le64_of_8_eq)?;
    let le64_i = tp.inst_term(
        le64_r,
        vec![
            (0, byte, b1),
            (1, byte, b0),
            (2, byte, b0),
            (3, byte, b0),
            (4, byte, b0),
            (5, byte, b0),
            (6, byte, b0),
            (7, byte, b0),
        ],
    );
    let w0_eq_1 = eval_u16_eq_unary(&mut tp, 1, 0)?;
    let nz = mk_nat_zero(tp.arena_mut());
    let p_add_c = tp.arena_mut().mk_const0(C_POL_ADD);
    let paz = ref_core(core, &mut tp, pol_add_zero)?;
    let pas = ref_core(core, &mut tp, pol_add_suc)?;

    let (_, _, le64_rhs) = dest_eq_res(&tp, le64_i.concl, "le64 rhs")?;
    let (_, mul_rest) = dest_app_res(&tp, le64_rhs, "mul_rest")?;
    let r_mr = tp.refl(mul_rest);
    let rw_w0 = tp.app2_eq(p_add_c, w0_eq_1, r_mr);
    let pas_i = tp.inst_term(pas, vec![(0, nat, nz), (1, nat, mul_rest)]);
    let paz_i = tp.inst_term(paz, vec![(1, nat, mul_rest)]);
    let s_paz = tp.app_eq(suc_c, paz_i);
    let le64_eq_suc = tp.trans_chain(&[le64_i, rw_w0, pas_i, s_paz]);

    let ap_le64 = tp.app_eq(le64_c, sl_eq_sub);
    let t0_eq_suc = tp.trans_chain(&[eq_70_to_35, ap_le64, le64_eq_suc]);
    let t0_suc_s = tp.sym(t0_eq_suc);
    let suc_eq_0 = tp.trans(t0_suc_s, t0_eq_0);
    let neq0 = nat_suc_neq_zero_step(&mut tp, nl, mul_rest);
    let fls = tp.not_elim(l, neq0, suc_eq_0);
    let _ = tp.not_intro(l, claim_tm, fls);
    let _ = mk_c_not(tp.arena_mut(), claim_tm);
    admit_tp(core, &tp, "k_policy_non_vacuity_disproof")
}

/// Exact canonical byte length of `ActivateAuthorized(h_pol_128B, h_con_128B, s_cur_816B, s_new_816B)`.
/// `4 (App*4) + 7 (Const 0x301a0100) + 2*(128*32 + 7) + 2*(816*32 + 7) = 60455`.
pub const POLICY_CLAIM_CANON_LEN: usize = 11 + 2 * (128 * 32 + 7) + 2 * (816 * 32 + 7);

/// Scratch RAM addresses (`>= MAX_CHK_ENV = 0x400000`) for extracted raw claim bytes.
pub const SCRATCH_H_POL: u64 = SCRATCH_REGION_0;
pub const SCRATCH_H_CON: u64 = SCRATCH_REGION_0 + 0x0100;
pub const SCRATCH_S_CUR: u64 = SCRATCH_REGION_0 + 0x0200;
pub const SCRATCH_S_NEW: u64 = SCRATCH_REGION_0 + 0x0600;

/// Exact 11-byte canonical header of `ActivateAuthorized(h_pol, h_con, s_cur, s_new)`.
pub const POLICY_CLAIM_HEAD_11: [u8; 11] = [
    0x13, 0x13, 0x13, 0x13, // 4 nested TM_APP
    0x12, 0x00, 0x01, 0x1A, 0x30, 0x00, 0x00, // TM_CONST 0x301A0100, 0 ty_args
];

/// Compiled `K_policy` checker artifact with exact `CheckBytesSpec` and phase PCs.
#[derive(Debug, Clone)]
pub struct KPolicyCompiled {
    pub compiled: CompiledChecker,
    pub sig_ctx_specs: Vec<CheckBytesSpec>,
    pub sig_ctx_len: usize,
    pub pc_after_header: usize,
    pub pc_after_sig_ctx: usize,
    pub pc_after_claim_parse: usize,
    pub pc_accept: usize,
}

/// Emits `CheckIR` parsing a `n_bytes` canonical `Bytes` literal from `v_src` into `dst_addr`,
/// checking every 32-byte `C_BCONS (C_B8 (C_NIB lo) (C_NIB hi))` frame + `C_BNIL` terminator.
/// Halts with `ReturnCode::Fallback` on any non-Bytes-literal framing mismatch.
#[allow(clippy::too_many_arguments)]
fn emit_parse_bytes_lit(
    b: &mut IrBuilder,
    v_src: VarId,
    v_dst: VarId,
    v_cnt: VarId,
    v_t1: VarId,
    v_t2: VarId,
    v_t3: VarId,
    v_t4: VarId,
    dst_addr: u64,
    n_bytes: u64,
    label: &str,
) {
    // 18-byte fixed prefix of every byte-cons node:
    // [0..8):  0x13, 0x13, 0x12, 0x01, 0x00, 0x12, 0x30, 0x00
    // [8..16): 0x00, 0x13, 0x13, 0x12, 0x02, 0x00, 0x12, 0x30
    // [16..18): 0x00, 0x00
    const BCONS_W0: u64 = u64::from_le_bytes([0x13, 0x13, 0x12, 0x01, 0x00, 0x12, 0x30, 0x00]);
    const BCONS_W1: u64 = u64::from_le_bytes([0x00, 0x13, 0x13, 0x12, 0x02, 0x00, 0x12, 0x30]);
    // Nibble tail after tag(0x12) + nib_byte(0x20..0x2f): [0x00, 0x11, 0x30, 0x00] (u32 LE) + 0x00 (u8)
    const NIB_TAIL_U32: u64 = u32::from_le_bytes([0x00, 0x11, 0x30, 0x00]) as u64;
    // C_BNIL terminator: 0x12, 0x00, 0x00, 0x12, 0x30, 0x00, 0x00
    const BNIL_W0_U32: u64 = u32::from_le_bytes([0x12, 0x00, 0x00, 0x12]) as u64;

    b.let_const(v_dst, dst_addr);
    b.let_const(v_cnt, n_bytes);
    let mut body = IrBuilder::new();
    // Check bytes [0..8), [8..16), [16], [17]
    body.load(v_t1, MemWidth::U64, v_src, 0);
    body.binop(v_t2, BinOpKind::Eq, v_t1, BCONS_W0);
    body.guard_fallback(v_t2);
    body.load(v_t1, MemWidth::U64, v_src, 8);
    body.binop(v_t2, BinOpKind::Eq, v_t1, BCONS_W1);
    body.guard_fallback(v_t2);
    body.load(v_t1, MemWidth::U8, v_src, 16);
    body.binop(v_t2, BinOpKind::Eq, v_t1, 0u64);
    body.guard_fallback(v_t2);
    body.load(v_t1, MemWidth::U8, v_src, 17);
    body.binop(v_t2, BinOpKind::Eq, v_t1, 0u64);
    body.guard_fallback(v_t2);
    // Low nibble at [18..25): 0x12, lo_byte(0x20..0x2f), 0x00, 0x11, 0x30, 0x00, 0x00
    body.load(v_t1, MemWidth::U8, v_src, 18);
    body.binop(v_t2, BinOpKind::Eq, v_t1, 0x12u64);
    body.guard_fallback(v_t2);
    body.load(v_t3, MemWidth::U8, v_src, 19);
    body.binop(v_t3, BinOpKind::Sub, v_t3, 0x20u64);
    body.binop(v_t2, BinOpKind::LtU, v_t3, 16u64);
    body.guard_fallback(v_t2);
    body.load(v_t1, MemWidth::U32, v_src, 20);
    body.binop(v_t2, BinOpKind::Eq, v_t1, NIB_TAIL_U32);
    body.guard_fallback(v_t2);
    body.load(v_t1, MemWidth::U8, v_src, 24);
    body.binop(v_t2, BinOpKind::Eq, v_t1, 0u64);
    body.guard_fallback(v_t2);
    // High nibble at [25..32): 0x12, hi_byte(0x20..0x2f), 0x00, 0x11, 0x30, 0x00, 0x00
    body.load(v_t1, MemWidth::U8, v_src, 25);
    body.binop(v_t2, BinOpKind::Eq, v_t1, 0x12u64);
    body.guard_fallback(v_t2);
    body.load(v_t4, MemWidth::U8, v_src, 26);
    body.binop(v_t4, BinOpKind::Sub, v_t4, 0x20u64);
    body.binop(v_t2, BinOpKind::LtU, v_t4, 16u64);
    body.guard_fallback(v_t2);
    body.load(v_t1, MemWidth::U32, v_src, 27);
    body.binop(v_t2, BinOpKind::Eq, v_t1, NIB_TAIL_U32);
    body.guard_fallback(v_t2);
    body.load(v_t1, MemWidth::U8, v_src, 31);
    body.binop(v_t2, BinOpKind::Eq, v_t1, 0u64);
    body.guard_fallback(v_t2);
    // Reconstruct raw byte = lo + hi * 16 and STORE8 to scratch RAM (pure Nat arithmetic, zero bitwise ops!)
    body.binop(v_t4, BinOpKind::Mul, v_t4, 16u64);
    body.binop(v_t3, BinOpKind::Add, v_t3, v_t4);
    body.store(v_t3, MemWidth::U8, v_dst, 0);
    // Advance pointers & decrement counter
    body.binop(v_src, BinOpKind::Add, v_src, 32u64);
    body.binop(v_dst, BinOpKind::Add, v_dst, 1u64);
    body.binop(v_cnt, BinOpKind::Sub, v_cnt, 1u64);
    b.while_nz(v_cnt, LoopInvHol::named(label), body.build());

    // Check 7-byte C_BNIL terminator at [v_src..v_src+7) and advance v_src += 7
    b.load(v_t1, MemWidth::U32, v_src, 0);
    b.binop(v_t2, BinOpKind::Eq, v_t1, BNIL_W0_U32);
    b.guard_fallback(v_t2);
    b.load(v_t1, MemWidth::U8, v_src, 4);
    b.binop(v_t2, BinOpKind::Eq, v_t1, 0x30u64);
    b.guard_fallback(v_t2);
    b.load(v_t1, MemWidth::U8, v_src, 5);
    b.binop(v_t2, BinOpKind::Eq, v_t1, 0u64);
    b.guard_fallback(v_t2);
    b.load(v_t1, MemWidth::U8, v_src, 6);
    b.binop(v_t2, BinOpKind::Eq, v_t1, 0u64);
    b.guard_fallback(v_t2);
    b.binop(v_src, BinOpKind::Add, v_src, 7u64);
}

/// Emits `CheckIR` checking two 64-byte slices at `addr_a` and `addr_b` are byte-equal (8 × `LOAD64`).
#[allow(clippy::too_many_arguments)]
fn emit_check_64b_eq(
    b: &mut IrBuilder,
    v_a: VarId,
    v_b: VarId,
    v_cnt: VarId,
    v_t1: VarId,
    v_t2: VarId,
    addr_a: u64,
    addr_b: u64,
    label: &str,
) {
    b.let_const(v_a, addr_a);
    b.let_const(v_b, addr_b);
    b.let_const(v_cnt, 8);
    let mut body = IrBuilder::new();
    body.load(v_t1, MemWidth::U64, v_a, 0);
    body.load(v_t2, MemWidth::U64, v_b, 0);
    body.binop(v_t1, BinOpKind::Eq, v_t1, v_t2);
    body.guard_reject(v_t1);
    body.binop(v_a, BinOpKind::Add, v_a, 8u64);
    body.binop(v_b, BinOpKind::Add, v_b, 8u64);
    body.binop(v_cnt, BinOpKind::Sub, v_cnt, 1u64);
    b.while_nz(v_cnt, LoopInvHol::named(label), body.build());
}

/// Emits `CheckIR` checking a 64-byte slice at `addr` is NOT all zero (pure `EQ` + `if_zero`, zero bitwise ops).
fn emit_check_64b_nonzero(
    b: &mut IrBuilder,
    v_a: VarId,
    v_acc: VarId,
    v_cnt: VarId,
    v_t1: VarId,
    addr: u64,
    label: &str,
) {
    b.let_const(v_a, addr);
    b.let_const(v_acc, 0);
    b.let_const(v_cnt, 8);
    let mut body = IrBuilder::new();
    body.load(v_t1, MemWidth::U64, v_a, 0);
    body.binop(v_t1, BinOpKind::Eq, v_t1, 0u64);
    {
        let mut nz_b = IrBuilder::new();
        nz_b.let_const(v_acc, 1);
        body.if_zero(v_t1, nz_b.build(), IrBuilder::new().build());
    }
    body.binop(v_a, BinOpKind::Add, v_a, 8u64);
    body.binop(v_cnt, BinOpKind::Sub, v_cnt, 1u64);
    b.while_nz(v_cnt, LoopInvHol::named(label), body.build());
    b.guard_reject(v_acc);
}

/// Emits `CheckIR` checking two 64-byte slices at `addr_a` and `addr_b` are NOT equal (pure `EQ` + `if_zero`).
#[allow(clippy::too_many_arguments)]
fn emit_check_64b_neq(
    b: &mut IrBuilder,
    v_a: VarId,
    v_b: VarId,
    v_acc: VarId,
    v_cnt: VarId,
    v_t1: VarId,
    v_t2: VarId,
    addr_a: u64,
    addr_b: u64,
    label: &str,
) {
    b.let_const(v_a, addr_a);
    b.let_const(v_b, addr_b);
    b.let_const(v_acc, 0);
    b.let_const(v_cnt, 8);
    let mut body = IrBuilder::new();
    body.load(v_t1, MemWidth::U64, v_a, 0);
    body.load(v_t2, MemWidth::U64, v_b, 0);
    body.binop(v_t1, BinOpKind::Eq, v_t1, v_t2);
    {
        let mut neq_b = IrBuilder::new();
        neq_b.let_const(v_acc, 1);
        body.if_zero(v_t1, neq_b.build(), IrBuilder::new().build());
    }
    body.binop(v_a, BinOpKind::Add, v_a, 8u64);
    body.binop(v_b, BinOpKind::Add, v_b, 8u64);
    body.binop(v_cnt, BinOpKind::Sub, v_cnt, 1u64);
    b.while_nz(v_cnt, LoopInvHol::named(label), body.build());
    b.guard_reject(v_acc);
}

/// Helper: loads `u64` at `base_addr + field_off` into `dst` (using `v_ptr`).
fn emit_load_field(b: &mut IrBuilder, v_ptr: VarId, dst: VarId, base_addr: u64, field_off: u64) {
    let page = field_off & !0xFFu64;
    let rem = (field_off & 0xFFu64) as u8;
    b.let_const(v_ptr, base_addr + page);
    b.load(dst, MemWidth::U64, v_ptr, rem);
}

/// Helper: checks `lhs <= rhs` (i.e. `!(rhs < lhs)` <=> `(rhs < lhs) == 0`), else `Reject`.
fn emit_guard_le(b: &mut IrBuilder, lhs: VarId, rhs: VarId, v_cmp: VarId) {
    b.binop(v_cmp, BinOpKind::LtU, rhs, lhs);
    b.binop(v_cmp, BinOpKind::Eq, v_cmp, 0u64);
    b.guard_reject(v_cmp);
}

/// Compiles the genuine `K_policy` `ChkISA` checker over `sig_ctx_bytes`:
/// 1. Checks `pkg_len >= sig_ctx_bytes.len()` and `mem[136..136+sig_ctx_len) == sig_ctx_bytes` (`Reject`).
/// 2. Checks `pkg_len == sig_ctx_len + 60455` and 11-byte `ActivateAuthorized` head (`Fallback`).
/// 3. Extracts `(h_pol_128B, h_con_128B, s_cur_816B, s_new_816B)` directly from the claim into scratch RAM (`Fallback`).
/// 4. Checks ALL 7 real `specs/policy/policy_laws.hol` clauses (`0x301a0081..=0x301a0087`) (`Reject`).
/// 5. Returns `Accept` (`HALT 1`).
pub fn build_k_policy_checker(sig_ctx_bytes: &[u8]) -> Result<KPolicyCompiled, String> {
    let v0 = VarId(0);
    let v1 = VarId(1);
    let v2 = VarId(2);
    let v3 = VarId(3);
    let v4 = VarId(4);
    let v5 = VarId(5);
    let v6 = VarId(6);
    let v7 = VarId(7);
    let v8 = VarId(8);
    let v9 = VarId(9);
    let v10 = VarId(10);
    let v11 = VarId(11);
    let v12 = VarId(12);
    let v13 = VarId(13);

    let sig_ctx_len = sig_ctx_bytes.len();
    let expected_pkg_len = sig_ctx_len + POLICY_CLAIM_CANON_LEN;

    let mut b_hdr = IrBuilder::new();
    // Phase 0: Header check (`pkg_len >= sig_ctx_len`, else Reject)
    b_hdr.let_const(v0, 0);
    b_hdr.load(v1, MemWidth::U32, v0, OFF_CLAIM_LEN);
    b_hdr.binop(v2, BinOpKind::LtU, v1, sig_ctx_len as u64);
    b_hdr.binop(v2, BinOpKind::Eq, v2, 0u64);
    b_hdr.guard_reject(v2);
    let ir_hdr = b_hdr.build();
    let pc_after_header = {
        let tmp = lower_check_ir(&ir_hdr).map_err(|e| format!("hdr: {e}"))?;
        tmp.n_instrs - 1
    };

    // Phase 1: Rule 5.4 `sig ++ ctx` verification in 248-byte `emit_check_bytes_exact_chunked`
    // segments (so every `mk_bytes_eq_conj` stays well under `MAX_AST_DEPTH = 1024`!).
    let mut b_sc = IrBuilder::new();
    let mut sig_ctx_specs = Vec::new();
    for (idx, chunk) in sig_ctx_bytes.chunks(248).enumerate() {
        let off = OFF_PKG_START + (idx * 248) as u64;
        let sp = emit_check_bytes_exact_chunked(
            &mut b_sc,
            v3,
            off,
            chunk,
            v1,
            v2,
            ReturnCode::Reject,
        );
        sig_ctx_specs.push(sp);
    }
    let ir_sc = b_sc.build();
    let pc_after_sig_ctx = {
        let tmp = lower_check_ir(&crate::ir::CheckIR::Seq(vec![ir_hdr.clone(), ir_sc.clone()]))
            .map_err(|e| format!("sig_ctx: {e}"))?;
        tmp.n_instrs - 1
    };

    // Phase 2: Claim length & 11-byte `ActivateAuthorized` head check (Fallback on non-policy claim!)
    let mut b_parse = IrBuilder::new();
    b_parse.let_const(v0, 0);
    b_parse.load(v1, MemWidth::U32, v0, OFF_CLAIM_LEN);
    b_parse.binop(v2, BinOpKind::Eq, v1, expected_pkg_len as u64);
    b_parse.guard_fallback(v2);
    b_parse.let_const(v3, OFF_PKG_START + sig_ctx_len as u64);
    let head_w0 = u64::from_le_bytes([
        POLICY_CLAIM_HEAD_11[0],
        POLICY_CLAIM_HEAD_11[1],
        POLICY_CLAIM_HEAD_11[2],
        POLICY_CLAIM_HEAD_11[3],
        POLICY_CLAIM_HEAD_11[4],
        POLICY_CLAIM_HEAD_11[5],
        POLICY_CLAIM_HEAD_11[6],
        POLICY_CLAIM_HEAD_11[7],
    ]);
    b_parse.load(v1, MemWidth::U64, v3, 0);
    b_parse.binop(v2, BinOpKind::Eq, v1, head_w0);
    b_parse.guard_fallback(v2);
    for (idx, &byte_v) in POLICY_CLAIM_HEAD_11[8..11].iter().enumerate() {
        b_parse.load(v1, MemWidth::U8, v3, (8 + idx) as u8);
        b_parse.binop(v2, BinOpKind::Eq, v1, u64::from(byte_v));
        b_parse.guard_fallback(v2);
    }
    b_parse.binop(v3, BinOpKind::Add, v3, 11u64);

    // Extract (H_pol 128B, H_con 128B, S_cur 816B, S_new 816B) directly into scratch RAM
    emit_parse_bytes_lit(&mut b_parse, v3, v4, v5, v1, v2, v6, v7, SCRATCH_H_POL, 128, "parse_h_pol");
    emit_parse_bytes_lit(&mut b_parse, v3, v4, v5, v1, v2, v6, v7, SCRATCH_H_CON, 128, "parse_h_con");
    emit_parse_bytes_lit(&mut b_parse, v3, v4, v5, v1, v2, v6, v7, SCRATCH_S_CUR, 816, "parse_s_cur");
    emit_parse_bytes_lit(&mut b_parse, v3, v4, v5, v1, v2, v6, v7, SCRATCH_S_NEW, 816, "parse_s_new");
    let ir_parse = b_parse.build();
    let pc_after_claim_parse = {
        let tmp = lower_check_ir(&crate::ir::CheckIR::Seq(vec![
            ir_hdr.clone(),
            ir_sc.clone(),
            ir_parse.clone(),
        ]))
        .map_err(|e| format!("parse: {e}"))?;
        tmp.n_instrs - 2
    };

    let mut b = IrBuilder::new();
    b.push(ir_hdr);
    b.push(ir_sc);
    b.push(ir_parse);

    // ========================================================================
    // Phase 3: ALL 7 REAL `specs/policy/policy_laws.hol` CLAUSES (`0x301a0081..0x301a0087`)
    // ========================================================================

    // --- Clause 1 (`0x301a0081`): Fresh snapshot & digest links ---
    let magic_u64 = u64::from_le_bytes(*POLICY_MAGIC);
    emit_load_field(&mut b, v0, v1, SCRATCH_S_CUR, 0);
    b.binop(v2, BinOpKind::Eq, v1, magic_u64);
    b.guard_reject(v2);
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 0);
    b.binop(v2, BinOpKind::Eq, v1, magic_u64);
    b.guard_reject(v2);
    // `~all_zero(0x44 s_new)` at [272..336)
    emit_check_64b_nonzero(&mut b, v3, v4, v5, v1, SCRATCH_S_NEW + 272, "c1_cand_nz");
    // `epoch(s_new) == epoch(s_cur) + 1` (and no u64 wrap: `epoch(s_cur) < u64::MAX`)
    emit_load_field(&mut b, v0, v1, SCRATCH_S_CUR, 8);
    emit_load_field(&mut b, v0, v2, SCRATCH_S_NEW, 8);
    b.binop(v3, BinOpKind::LtU, v1, u64::MAX);
    b.guard_reject(v3);
    b.binop(v1, BinOpKind::Add, v1, 1u64);
    b.binop(v3, BinOpKind::Eq, v2, v1);
    b.guard_reject(v3);
    // `0x41(s_new) == 0x40(s_cur)` ([80..144) == [16..80))
    emit_check_64b_eq(&mut b, v3, v4, v5, v1, v2, SCRATCH_S_NEW + 80, SCRATCH_S_CUR + 16, "c1_prev_eq");
    // `0x42(s_new) == h_pol[0..64]`
    emit_check_64b_eq(&mut b, v3, v4, v5, v1, v2, SCRATCH_S_NEW + 144, SCRATCH_H_POL, "c1_pol_new");
    // `(0x4b(s_new) == 0) ==> (0x42(s_cur) == h_pol[0..64])`
    emit_load_field(&mut b, v0, v8, SCRATCH_S_NEW, 480); // v8 = 0x4b(s_new) = is_override
    {
        let mut then_b = IrBuilder::new();
        emit_check_64b_eq(&mut then_b, v3, v4, v5, v1, v2, SCRATCH_S_CUR + 144, SCRATCH_H_POL, "c1_pol_cur");
        b.if_zero(v8, then_b.build(), IrBuilder::new().build());
    }
    // `0x43(s_new) == h_con[0..64]`
    emit_check_64b_eq(&mut b, v3, v4, v5, v1, v2, SCRATCH_S_NEW + 208, SCRATCH_H_CON, "c1_con_new");
    // `0x45(s_new) == 0x45(s_cur)` and `0x46(s_new) == 0x46(s_cur)`
    emit_check_64b_eq(&mut b, v3, v4, v5, v1, v2, SCRATCH_S_NEW + 336, SCRATCH_S_CUR + 336, "c1_45");
    emit_check_64b_eq(&mut b, v3, v4, v5, v1, v2, SCRATCH_S_NEW + 400, SCRATCH_S_CUR + 400, "c1_46");

    // --- Clause 2 (`0x301a0082`): Monotonic hash chain ---
    // `~all_zero(0x40 s_new)`
    emit_check_64b_nonzero(&mut b, v3, v4, v5, v1, SCRATCH_S_NEW + 16, "c2_sh_nz");
    // `0x40(s_new) != 0x40(s_cur)`
    emit_check_64b_neq(&mut b, v3, v4, v6, v5, v1, v2, SCRATCH_S_NEW + 16, SCRATCH_S_CUR + 16, "c2_sh_neq");
    // `0x49(s_cur) <= 0x49(s_new)` (offset 464)
    emit_load_field(&mut b, v0, v1, SCRATCH_S_CUR, 464);
    emit_load_field(&mut b, v0, v2, SCRATCH_S_NEW, 464);
    emit_guard_le(&mut b, v1, v2, v3);
    // `0x4c(s_new) == 1` (offset 488)
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 488);
    b.binop(v2, BinOpKind::Eq, v1, 1u64);
    b.guard_reject(v2);

    // --- Clause 3 (`0x301a0083`): Verified migration / cold_install vs ProvedUpgrade ---
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 512); // 0x4f == 1
    b.binop(v2, BinOpKind::Eq, v1, 1u64);
    b.guard_reject(v2);
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 520); // 0x50 == 1
    b.binop(v2, BinOpKind::Eq, v1, 1u64);
    b.guard_reject(v2);
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 528); // 0 < 0x51 <= 0x52
    emit_load_field(&mut b, v0, v2, SCRATCH_S_NEW, 536);
    b.binop(v3, BinOpKind::LtU, 0u64, v1);
    b.guard_reject(v3);
    emit_guard_le(&mut b, v1, v2, v3);

    emit_load_field(&mut b, v0, v9, SCRATCH_S_NEW, 472); // v9 = 0x4a(s_new) = is_upgrade
    {
        // Cold install branch: `0x4a == 0`
        let mut cold_b = IrBuilder::new();
        emit_load_field(&mut cold_b, v0, v1, SCRATCH_S_NEW, 496); // 0x4d == 1
        cold_b.binop(v2, BinOpKind::Eq, v1, 1u64);
        cold_b.guard_reject(v2);
        emit_load_field(&mut cold_b, v0, v1, SCRATCH_S_NEW, 504); // 0x4e == 1
        cold_b.binop(v2, BinOpKind::Eq, v1, 1u64);
        cold_b.guard_reject(v2);
        emit_load_field(&mut cold_b, v0, v1, SCRATCH_S_NEW, 744); // 0x6c == 0
        cold_b.binop(v2, BinOpKind::Eq, v1, 0u64);
        cold_b.guard_reject(v2);

        // ProvedUpgrade branch: `0x4a == 1`
        let mut upg_b = IrBuilder::new();
        upg_b.binop(v2, BinOpKind::Eq, v9, 1u64);
        upg_b.guard_reject(v2);
        upg_b.binop(v2, BinOpKind::Eq, v8, 0u64); // 0x4b == 0
        upg_b.guard_reject(v2);
        emit_load_field(&mut upg_b, v0, v1, SCRATCH_S_NEW, 544); // 0x53 == 1
        upg_b.binop(v2, BinOpKind::Eq, v1, 1u64);
        upg_b.guard_reject(v2);
        emit_load_field(&mut upg_b, v0, v1, SCRATCH_S_NEW, 552); // 0x54 < 0x55
        emit_load_field(&mut upg_b, v0, v2, SCRATCH_S_NEW, 560);
        upg_b.binop(v3, BinOpKind::LtU, v1, v2);
        upg_b.guard_reject(v3);
        for off in [568u64, 576, 584] {
            // 0x56, 0x57, 0x58 == 1
            emit_load_field(&mut upg_b, v0, v1, SCRATCH_S_NEW, off);
            upg_b.binop(v2, BinOpKind::Eq, v1, 1u64);
            upg_b.guard_reject(v2);
        }
        emit_load_field(&mut upg_b, v0, v1, SCRATCH_S_NEW, 592); // 0x59 <= 0x5a
        emit_load_field(&mut upg_b, v0, v2, SCRATCH_S_NEW, 600);
        emit_guard_le(&mut upg_b, v1, v2, v3);
        emit_load_field(&mut upg_b, v0, v1, SCRATCH_S_NEW, 608); // v1 = 0x5b (min_alpha_exp)
        emit_load_field(&mut upg_b, v0, v2, SCRATCH_S_NEW, 744); // v2 = 0x6c (step_risk_num)
        emit_load_field(&mut upg_b, v0, v4, SCRATCH_S_NEW, 752); // v4 = 0x6d (step_risk_exp)
        upg_b.binop(v3, BinOpKind::LtU, 0u64, v1); // 0 < 0x5b
        upg_b.guard_reject(v3);
        upg_b.binop(v3, BinOpKind::LtU, 0u64, v2); // 0 < 0x6c
        upg_b.guard_reject(v3);
        emit_guard_le(&mut upg_b, v1, v4, v3); // 0x5b <= 0x6d
        // dyadic_le(0x6c, 0x6d, 1, 0x5b) <=> 0x6c * 2^0x5b <= 2^0x6d (with 0x6d <= 20, 0x6c < 2^20)
        upg_b.binop(v3, BinOpKind::LtU, v4, 21u64);
        upg_b.guard_reject(v3);
        upg_b.binop(v3, BinOpKind::LtU, v2, 1u64 << 20);
        upg_b.guard_reject(v3);
        upg_b.binop(v5, BinOpKind::Shl, v2, v1); // 0x6c << 0x5b
        upg_b.binop(v6, BinOpKind::Shl, 1u64, v4); // 1 << 0x6d
        emit_guard_le(&mut upg_b, v5, v6, v3);

        b.if_zero(v9, cold_b.build(), upg_b.build());
    }

    // --- Clause 4 (`0x301a0084`): Rollout interval dominance ---
    // `0x25(0x5d, 0x5e, 0x5c, 0x6c, 0x6d)`: `0x5e < 0x5d /\ 0x6c * (0x5d + 0x5c) < 2^0x6d * (0x5d - 0x5e)`
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 624); // v1 = 0x5d (v_lo)
    emit_load_field(&mut b, v0, v2, SCRATCH_S_NEW, 632); // v2 = 0x5e (v_hi)
    emit_load_field(&mut b, v0, v3, SCRATCH_S_NEW, 616); // v3 = 0x5c (delta_min)
    emit_load_field(&mut b, v0, v4, SCRATCH_S_NEW, 744); // v4 = 0x6c (step_risk_num)
    emit_load_field(&mut b, v0, v5, SCRATCH_S_NEW, 752); // v5 = 0x6d (step_risk_exp)
    b.binop(v6, BinOpKind::LtU, v2, v1); // v_hi < v_lo
    b.guard_reject(v6);
    // Overflow bounds (< 2^20) so exact u64 arithmetic == Nat arithmetic!
    for &vr in &[v1, v3, v4] {
        b.binop(v6, BinOpKind::LtU, vr, 1u64 << 20);
        b.guard_reject(v6);
    }
    b.binop(v6, BinOpKind::LtU, v5, 21u64);
    b.guard_reject(v6);
    b.binop(v6, BinOpKind::Add, v1, v3); // v_lo + delta_min
    b.binop(v6, BinOpKind::Mul, v4, v6); // step_risk_num * (v_lo + delta_min)
    b.binop(v7, BinOpKind::Sub, v1, v2); // v_lo - v_hi
    b.binop(v10, BinOpKind::Shl, 1u64, v5); // 2^step_risk_exp
    b.binop(v7, BinOpKind::Mul, v10, v7); // 2^step_risk_exp * (v_lo - v_hi)
    b.binop(v6, BinOpKind::LtU, v6, v7);
    b.guard_reject(v6);

    // `0x26(0x60, 0x62, 0x64, 0x65, 0x5f)`
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 648); // v1 = 0x60 (a4)
    emit_load_field(&mut b, v0, v2, SCRATCH_S_NEW, 664); // v2 = 0x62 (a3)
    emit_load_field(&mut b, v0, v3, SCRATCH_S_NEW, 680); // v3 = 0x64 (a2)
    emit_load_field(&mut b, v0, v4, SCRATCH_S_NEW, 688); // v4 = 0x65 (a1)
    emit_load_field(&mut b, v0, v5, SCRATCH_S_NEW, 640); // v5 = 0x5f (bps_margin)
    for &vr in &[v1, v2, v3, v4] {
        b.binop(v6, BinOpKind::LtU, 0u64, vr);
        b.guard_reject(v6);
        b.binop(v6, BinOpKind::LtU, vr, 1u64 << 20);
        b.guard_reject(v6);
    }
    b.binop(v6, BinOpKind::LtU, v5, 1u64 << 20);
    b.guard_reject(v6);
    b.binop(v5, BinOpKind::Add, v5, 10000u64); // 10000 + bps_margin
    b.binop(v6, BinOpKind::Mul, v2, v5); // a3 * (10000 + margin)
    b.binop(v7, BinOpKind::Mul, v4, 10000u64); // a1 * 10000
    emit_guard_le(&mut b, v6, v7, v10);
    // `a2 * (10000 + margin) <= a4 * 10000 \/ (a2 == 1 /\ a4 * 10000 < 10000 + margin)`
    b.binop(v6, BinOpKind::Mul, v3, v5); // a2 * (10000 + margin)
    b.binop(v7, BinOpKind::Mul, v1, 10000u64); // a4 * 10000
    b.binop(v10, BinOpKind::LtU, v7, v6); // 0 iff v6 <= v7
    {
        let mut alt_b = IrBuilder::new();
        alt_b.binop(v11, BinOpKind::Eq, v3, 1u64);
        alt_b.guard_reject(v11);
        alt_b.binop(v11, BinOpKind::LtU, v7, v5);
        alt_b.guard_reject(v11);
        b.if_zero(v10, IrBuilder::new().build(), alt_b.build());
    }

    // `(0x4b == 0) ==> (0 < 0x66 /\ 0x27(0x60, 0x61, 0x62, 0x63, 0x67, 0x68))`
    {
        let mut r_b = IrBuilder::new();
        emit_load_field(&mut r_b, v0, v1, SCRATCH_S_NEW, 696); // 0 < 0x66
        r_b.binop(v2, BinOpKind::LtU, 0u64, v1);
        r_b.guard_reject(v2);
        emit_load_field(&mut r_b, v0, v1, SCRATCH_S_NEW, 648); // v1 = 0x60 (a5)
        emit_load_field(&mut r_b, v0, v2, SCRATCH_S_NEW, 656); // v2 = 0x61 (a4)
        emit_load_field(&mut r_b, v0, v3, SCRATCH_S_NEW, 664); // v3 = 0x62 (a3)
        emit_load_field(&mut r_b, v0, v4, SCRATCH_S_NEW, 672); // v4 = 0x63 (a2)
        emit_load_field(&mut r_b, v0, v5, SCRATCH_S_NEW, 704); // v5 = 0x67 (a1)
        emit_load_field(&mut r_b, v0, v6, SCRATCH_S_NEW, 712); // v6 = 0x68 (a0)
        for &vr in &[v2, v4, v6] {
            r_b.binop(v7, BinOpKind::LtU, 0u64, vr);
            r_b.guard_reject(v7);
        }
        r_b.binop(v7, BinOpKind::LtU, v6, v5); // a0 < a1
        r_b.guard_reject(v7);
        for &vr in &[v1, v2, v3, v4, v5, v6] {
            r_b.binop(v7, BinOpKind::LtU, vr, 1u64 << 18); // safe triple product * 5 < 2^64
            r_b.guard_reject(v7);
        }
        r_b.binop(v10, BinOpKind::Mul, v1, v4);
        r_b.binop(v10, BinOpKind::Mul, v10, v6); // lhs = a5 * a2 * a0
        r_b.binop(v11, BinOpKind::Mul, v3, v2);
        r_b.binop(v11, BinOpKind::Mul, v11, v5); // rhs = a3 * a4 * a1
        r_b.binop(v12, BinOpKind::LtU, v2, v4); // a4 < a2
        {
            let mut ge_b = IrBuilder::new();
            ge_b.binop(v10, BinOpKind::Mul, v10, 4u64);
            ge_b.binop(v11, BinOpKind::Mul, v11, 5u64);
            emit_guard_le(&mut ge_b, v10, v11, v7);
            let mut lt_b = IrBuilder::new();
            emit_guard_le(&mut lt_b, v10, v11, v7);
            r_b.if_zero(v12, ge_b.build(), lt_b.build());
        }
        b.if_zero(v8, r_b.build(), IrBuilder::new().build());
    }
    // `0x69 == 0`
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 720);
    b.binop(v2, BinOpKind::Eq, v1, 0u64);
    b.guard_reject(v2);

    // --- Clause 5 (`0x301a0085`): Cumulative dyadic risk <= budget ---
    for off in [600u64, 608, 616, 760, 768] {
        // 0x5a, 0x5b, 0x5c, 0x6e, 0x6f unchanged
        emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, off);
        emit_load_field(&mut b, v0, v2, SCRATCH_S_CUR, off);
        b.binop(v3, BinOpKind::Eq, v1, v2);
        b.guard_reject(v3);
    }
    emit_load_field(&mut b, v0, v1, SCRATCH_S_CUR, 728); // v1 = p1 = 0x6a(cur)
    emit_load_field(&mut b, v0, v2, SCRATCH_S_CUR, 736); // v2 = e1 = 0x6b(cur)
    emit_load_field(&mut b, v0, v3, SCRATCH_S_NEW, 744); // v3 = p2 = 0x6c(new)
    emit_load_field(&mut b, v0, v4, SCRATCH_S_NEW, 752); // v4 = e2 = 0x6d(new)
    emit_load_field(&mut b, v0, v5, SCRATCH_S_NEW, 728); // v5 = p3 = 0x6a(new)
    emit_load_field(&mut b, v0, v6, SCRATCH_S_NEW, 736); // v6 = e3 = 0x6b(new)
    emit_load_field(&mut b, v0, v7, SCRATCH_S_NEW, 760); // v7 = pb = 0x6e(new)
    emit_load_field(&mut b, v0, v10, SCRATCH_S_NEW, 768); // v10 = eb = 0x6f(new)
    // Bounds: exponents <= 20 (implies <= 65536 and prevents 64-bit shift overflow!), numerators < 2^20
    for &ve in &[v2, v4, v6, v10] {
        b.binop(v11, BinOpKind::LtU, ve, 21u64);
        b.guard_reject(v11);
    }
    for &vp in &[v1, v3, v5, v7] {
        b.binop(v11, BinOpKind::LtU, vp, 1u64 << 20);
        b.guard_reject(v11);
    }
    // `p2 <= 2^e2`, `pb <= 2^eb`
    b.binop(v11, BinOpKind::Shl, 1u64, v4);
    emit_guard_le(&mut b, v3, v11, v12);
    b.binop(v11, BinOpKind::Shl, 1u64, v10);
    emit_guard_le(&mut b, v7, v11, v12);
    // `dyadic_add_eq(p1,e1,p2,e2,p3,e3)`: `p1*2^(e2+e3) + p2*2^(e1+e3) == p3*2^(e1+e2)`
    b.binop(v11, BinOpKind::Add, v4, v6); // e2 + e3
    b.binop(v11, BinOpKind::Shl, v1, v11); // p1 << (e2+e3)
    b.binop(v12, BinOpKind::Add, v2, v6); // e1 + e3
    b.binop(v12, BinOpKind::Shl, v3, v12); // p2 << (e1+e3)
    b.binop(v11, BinOpKind::Add, v11, v12); // sum
    b.binop(v12, BinOpKind::Add, v2, v4); // e1 + e2
    b.binop(v13, BinOpKind::Shl, v5, v12); // p3 << (e1+e2)
    b.binop(v13, BinOpKind::Eq, v11, v13);
    b.guard_reject(v13);
    // `dyadic_add_le(p1,e1,p2,e2,pb,eb)`: `p1*2^(e2+eb) + p2*2^(e1+eb) <= pb*2^(e1+e2)`
    b.binop(v11, BinOpKind::Add, v4, v10);
    b.binop(v11, BinOpKind::Shl, v1, v11);
    b.binop(v12, BinOpKind::Add, v2, v10);
    b.binop(v12, BinOpKind::Shl, v3, v12);
    b.binop(v11, BinOpKind::Add, v11, v12);
    b.binop(v12, BinOpKind::Add, v2, v4);
    b.binop(v13, BinOpKind::Shl, v7, v12);
    emit_guard_le(&mut b, v11, v13, v12);
    // `dyadic_le(p3,e3,pb,eb)`: `p3*2^eb <= pb*2^e3`
    b.binop(v11, BinOpKind::Shl, v5, v10);
    b.binop(v12, BinOpKind::Shl, v7, v6);
    emit_guard_le(&mut b, v11, v12, v13);

    // --- Clause 6 (`0x301a0086`): Zero governance-tamper flags ---
    for off in [776u64, 784, 792] {
        // 0x70, 0x71, 0x72 == 0
        emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, off);
        b.binop(v2, BinOpKind::Eq, v1, 0u64);
        b.guard_reject(v2);
    }
    // `0x4b == 0 \/ 0x4b == 1` and `0x4b == 1 ==> 0x73 == 1`
    b.binop(v2, BinOpKind::LtU, v8, 2u64);
    b.guard_reject(v2);
    {
        let mut ov_b = IrBuilder::new();
        emit_load_field(&mut ov_b, v0, v1, SCRATCH_S_NEW, 800); // 0x73 == 1
        ov_b.binop(v2, BinOpKind::Eq, v1, 1u64);
        ov_b.guard_reject(v2);
        b.if_zero(v8, IrBuilder::new().build(), ov_b.build());
    }

    // --- Clause 7 (`0x301a0087`): Deductive `RefThm` isolation ---
    emit_load_field(&mut b, v0, v1, SCRATCH_S_NEW, 808); // 0x74 == 0
    b.binop(v2, BinOpKind::Eq, v1, 0u64);
    b.guard_reject(v2);
    {
        // `0x4a == 0 ==> (0x6c == 0 /\ 0x6a(new) == 0x6a(cur) /\ 0x6b(new) == 0x6b(cur))`
        let mut iso_b = IrBuilder::new();
        emit_load_field(&mut iso_b, v0, v1, SCRATCH_S_NEW, 744); // 0x6c == 0
        iso_b.binop(v2, BinOpKind::Eq, v1, 0u64);
        iso_b.guard_reject(v2);
        emit_load_field(&mut iso_b, v0, v1, SCRATCH_S_NEW, 728);
        emit_load_field(&mut iso_b, v0, v2, SCRATCH_S_CUR, 728);
        iso_b.binop(v3, BinOpKind::Eq, v1, v2);
        iso_b.guard_reject(v3);
        emit_load_field(&mut iso_b, v0, v1, SCRATCH_S_NEW, 736);
        emit_load_field(&mut iso_b, v0, v2, SCRATCH_S_CUR, 736);
        iso_b.binop(v3, BinOpKind::Eq, v1, v2);
        iso_b.guard_reject(v3);
        b.if_zero(v9, iso_b.build(), IrBuilder::new().build());
    }

    // Accept exit (`HALT 1`) — reachable ONLY after ALL 7 clauses pass!
    b.ret(ReturnCode::Accept);

    let compiled = lower_check_ir(&b.build()).map_err(|e| format!("lower K_policy: {e}"))?;
    let pc_accept = compiled
        .accept_pcs
        .first()
        .copied()
        .ok_or_else(|| "K_policy missing HALT 1".to_string())? as usize;

    Ok(KPolicyCompiled {
        compiled,
        sig_ctx_specs,
        sig_ctx_len,
        pc_after_header,
        pc_after_sig_ctx,
        pc_after_claim_parse,
        pc_accept,
    })
}

/// Encodes `ActivateAuthorized(h_pol_128B, h_con_128B, s_cur_816B, s_new_816B)` into its exact
/// §4.3 canonical claim bytes (matching `specs/policy/launcher.c` byte for byte).
pub fn encode_policy_claim_canon_bytes(
    h_pol: &[u8; POLICY_HASH_LEN],
    h_con: &[u8; POLICY_HASH_LEN],
    s_cur: &[u8; POLICY_STATE_LEN],
    s_new: &[u8; POLICY_STATE_LEN],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(POLICY_CLAIM_CANON_LEN);
    out.extend_from_slice(&POLICY_CLAIM_HEAD_11);
    for arg in [h_pol.as_slice(), h_con.as_slice(), s_cur.as_slice(), s_new.as_slice()] {
        for &b in arg {
            out.extend_from_slice(&[0x13, 0x13, 0x12, 0x01, 0x00, 0x12, 0x30, 0x00, 0x00]);
            out.extend_from_slice(&[0x13, 0x13, 0x12, 0x02, 0x00, 0x12, 0x30, 0x00, 0x00]);
            out.extend_from_slice(&[0x12, 0x20 + (b & 0x0F), 0x00, 0x11, 0x30, 0x00, 0x00]);
            out.extend_from_slice(&[0x12, 0x20 + ((b >> 4) & 0x0F), 0x00, 0x11, 0x30, 0x00, 0x00]);
        }
        out.extend_from_slice(&[0x12, 0x00, 0x00, 0x12, 0x30, 0x00, 0x00]);
    }
    out
}

// ============================================================================
// 5. Genuine `0x07` `ctx` Theorems Derived from Real `specs/policy/policy_laws.hol`
// ============================================================================

/// Genuine, non-vacuous, compact `0x07` (`hyps = 0`) context theorem bundle for
/// `K_policy`, factored through `0x301F_xxxx` polymorphic/`Nat` combinators so
/// `sig ++ ctx <= 4,000` bytes while preserving 100% equivalence to the REAL
/// `specs/policy/policy_laws.hol` (`0x301A_0000..=0x301A_0100`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KPolicyCtx {
    /// Ordered list of admitted `0x07` theorem hashes passed as `ctx` in `.chk`.
    pub ctx_hashes: Vec<Hash>,
    /// Exact byte-invariant `sig ++ ctx` prefix (stripped of the 60,455-byte claim).
    pub sig_ctx_bytes: Vec<u8>,
    /// Mandatory `0x07` non-vacuity disproof for `C_KP_SPEC_OK` on `bad_s_new`.
    pub spec_ok_non_vacuity: Hash,
    /// `⊢ C_KP_B2NS a = C_KP_B2NS b ==> a = b` (meta-level injectivity lemma).
    pub b2ns_inj: Hash,
    /// Individual named handles into `ctx_hashes`.
    pub spec_ok_eq_activate: Hash,
    pub b2ns_nil: Hash,
    pub b2ns_cons_b8: Hash,
    pub nib_tab_ok: Hash,
    pub drop_zero: Hash,
    pub drop_suc: Hash,
    pub take_zero: Hash,
    pub take_suc: Hash,
    pub le64_nil: Hash,
    pub le64_cons: Hash,
}

pub const C_KP_B2NS: u32 = 0x301F_0010;
pub const C_KP_SPEC_OK: u32 = 0x301F_0011;
pub const C_KP_LIFT4_OK: u32 = 0x301F_0012;
pub const C_KP_NCN: u32 = 0x301F_0015;
pub const C_KP_NIB_TAB_OK: u32 = 0x301F_0016;
pub const C_KP_DROP: u32 = 0x301F_0017;
pub const C_KP_TAKE: u32 = 0x301F_0018;
pub const C_KP_LE64: u32 = 0x301F_0019;
pub const C_KP_F64: u32 = 0x301F_001A;

/// Registers the compact `0x301F_0010..=0x301F_0019` combinator signatures.
pub fn register_k_policy_compact_sigs(a: &mut TheoryArena) {
    register_policy_laws_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let bytes = ty_bytes_v2(a);
    let lnat = ty_list(a, nat);
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let ltv0 = ty_list(a, tv0);

    let b2ns_ty = a.ty_fun(bytes, lnat);
    let spec_ok_ty = {
        let t1 = a.ty_fun(lnat, b);
        let t2 = a.ty_fun(lnat, t1);
        let t3 = a.ty_fun(lnat, t2);
        a.ty_fun(lnat, t3)
    };
    let lift4_ok_ty = {
        let f_ty = a.ty_fun(tv0, tv1);
        let p1 = a.ty_fun(tv1, b);
        let p2 = a.ty_fun(tv1, p1);
        let p3 = a.ty_fun(tv1, p2);
        let p_ty = a.ty_fun(tv1, p3);
        let q1 = a.ty_fun(tv0, b);
        let q2 = a.ty_fun(tv0, q1);
        let q3 = a.ty_fun(tv0, q2);
        let q_ty = a.ty_fun(tv0, q3);
        let t1 = a.ty_fun(q_ty, b);
        let t2 = a.ty_fun(p_ty, t1);
        a.ty_fun(f_ty, t2)
    };
    let ncn_ty = {
        let t1 = a.ty_fun(lnat, lnat);
        a.ty_fun(nat, t1)
    };
    let nib_tab_ty = a.ty_fun(lnat, b);
    let drop_take_ty = {
        let t1 = a.ty_fun(nat, ltv0);
        a.ty_fun(ltv0, t1)
    };
    let le64_ty = a.ty_fun(lnat, nat);
    let f64_ty = {
        let t1 = a.ty_fun(nat, nat);
        a.ty_fun(lnat, t1)
    };

    a.consts.entry(C_KP_B2NS).or_insert(ConstSig { ty_arity: 0, ty: b2ns_ty });
    a.consts.entry(C_KP_SPEC_OK).or_insert(ConstSig { ty_arity: 0, ty: spec_ok_ty });
    a.consts.entry(C_KP_LIFT4_OK).or_insert(ConstSig { ty_arity: 2, ty: lift4_ok_ty });
    a.consts.entry(C_KP_NCN).or_insert(ConstSig { ty_arity: 0, ty: ncn_ty });
    a.consts.entry(C_KP_NIB_TAB_OK).or_insert(ConstSig { ty_arity: 0, ty: nib_tab_ty });
    a.consts.entry(C_KP_DROP).or_insert(ConstSig { ty_arity: 1, ty: drop_take_ty });
    a.consts.entry(C_KP_TAKE).or_insert(ConstSig { ty_arity: 1, ty: drop_take_ty });
    a.consts.entry(C_KP_LE64).or_insert(ConstSig { ty_arity: 0, ty: le64_ty });
    a.consts.entry(C_KP_F64).or_insert(ConstSig { ty_arity: 0, ty: f64_ty });
}

/// Admits the compact, genuine, non-vacuous `0x07` `KPolicyCtx` bundle
/// and computes the exact byte-invariant `sig ++ ctx` prefix via `encode_pkg`.
pub fn admit_k_policy_ctx(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
) -> Result<KPolicyCtx, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. Admit compact `0x301F_0010..=0x301F_0019` conservative `DefConst`s
    let _ = admit_def(core, C_KP_B2NS, 0, register_k_policy_compact_sigs, |a| {
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let lnat = ty_list(a, nat);
        let vbs = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, byte);
        let vrec = a.mk_fvar(2, lnat);
        let nil_n = mk_nil(a, nat);
        let bn = mk_byte_to_nat(a, vb);
        let c_t = mk_cons(a, nat, bn, vrec);
        let step = mk_lam_many(a, &[(1, byte), (2, lnat)], c_t);
        let body = mk_list_fold(a, byte, lnat, nil_n, step, vbs);
        mk_lam(a, 0, bytes, body)
    })?;
    let _ = admit_def(core, C_KP_SPEC_OK, 0, register_k_policy_compact_sigs, |a| {
        let nat = ty_nat(a);
        let bytes = ty_bytes_v2(a);
        let lnat = ty_list(a, nat);
        let vnp = a.mk_fvar(0, lnat);
        let vnc = a.mk_fvar(1, lnat);
        let vncur = a.mk_fvar(2, lnat);
        let vnnew = a.mk_fvar(3, lnat);
        let vhp = a.mk_fvar(4, bytes);
        let vhc = a.mk_fvar(5, bytes);
        let vsc = a.mk_fvar(6, bytes);
        let vsn = a.mk_fvar(7, bytes);
        let b2ns = a.mk_const0(C_KP_B2NS);
        let e1 = {
            let lhs = a.mk_app(b2ns, vhp);
            a.mk_eq_typed(lnat, lhs, vnp)
        };
        let e2 = {
            let lhs = a.mk_app(b2ns, vhc);
            a.mk_eq_typed(lnat, lhs, vnc)
        };
        let e3 = {
            let lhs = a.mk_app(b2ns, vsc);
            a.mk_eq_typed(lnat, lhs, vncur)
        };
        let e4 = {
            let lhs = a.mk_app(b2ns, vsn);
            a.mk_eq_typed(lnat, lhs, vnnew)
        };
        let act = {
            let c = a.mk_const0(C_ACTIVATE_AUTHORIZED);
            let t1 = a.mk_app(c, vhp);
            let t2 = a.mk_app(t1, vhc);
            let t3 = a.mk_app(t2, vsc);
            a.mk_app(t3, vsn)
        };
        let i4 = mk_c_imp(a, e4, act);
        let i3 = mk_c_imp(a, e3, i4);
        let i2 = mk_c_imp(a, e2, i3);
        let i1 = mk_c_imp(a, e1, i2);
        let fa4 = mk_c_forall(a, 7, bytes, i1);
        let fa3 = mk_c_forall(a, 6, bytes, fa4);
        let fa2 = mk_c_forall(a, 5, bytes, fa3);
        let fa1 = mk_c_forall(a, 4, bytes, fa2);
        mk_lam_many(a, &[(0, lnat), (1, lnat), (2, lnat), (3, lnat)], fa1)
    })?;
    let _ = admit_def(core, C_KP_LIFT4_OK, 2, register_k_policy_compact_sigs, |a| {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let f_ty = a.ty_fun(tv0, tv1);
        let p1 = a.ty_fun(tv1, b);
        let p2 = a.ty_fun(tv1, p1);
        let p3 = a.ty_fun(tv1, p2);
        let p_ty = a.ty_fun(tv1, p3);
        let q1 = a.ty_fun(tv0, b);
        let q2 = a.ty_fun(tv0, q1);
        let q3 = a.ty_fun(tv0, q2);
        let q_ty = a.ty_fun(tv0, q3);
        let vf = a.mk_fvar(0, f_ty);
        let vp = a.mk_fvar(1, p_ty);
        let vq = a.mk_fvar(2, q_ty);
        let va = a.mk_fvar(3, tv0);
        let vb = a.mk_fvar(4, tv0);
        let vc = a.mk_fvar(5, tv0);
        let vd = a.mk_fvar(6, tv0);
        let fa = a.mk_app(vf, va);
        let fb = a.mk_app(vf, vb);
        let fc = a.mk_app(vf, vc);
        let fd = a.mk_app(vf, vd);
        let p_app = {
            let t1 = a.mk_app(vp, fa);
            let t2 = a.mk_app(t1, fb);
            let t3 = a.mk_app(t2, fc);
            a.mk_app(t3, fd)
        };
        let q_app = {
            let t1 = a.mk_app(vq, va);
            let t2 = a.mk_app(t1, vb);
            let t3 = a.mk_app(t2, vc);
            a.mk_app(t3, vd)
        };
        let imp = mk_c_imp(a, p_app, q_app);
        let fa4 = mk_c_forall(a, 6, tv0, imp);
        let fa3 = mk_c_forall(a, 5, tv0, fa4);
        let fa2 = mk_c_forall(a, 4, tv0, fa3);
        let fa1 = mk_c_forall(a, 3, tv0, fa2);
        mk_lam_many(a, &[(0, f_ty), (1, p_ty), (2, q_ty)], fa1)
    })?;
    let _ = admit_def(core, C_KP_NCN, 0, register_k_policy_compact_sigs, |a| {
        let nat = ty_nat(a);
        let lnat = ty_list(a, nat);
        let vx = a.mk_fvar(0, nat);
        let vxs = a.mk_fvar(1, lnat);
        let body = mk_cons(a, nat, vx, vxs);
        mk_lam_many(a, &[(0, nat), (1, lnat)], body)
    })?;
    let _ = admit_def(core, C_KP_NIB_TAB_OK, 0, register_k_policy_compact_sigs, |a| {
        let nat = ty_nat(a);
        let lnat = ty_list(a, nat);
        let vxs = a.mk_fvar(0, lnat);
        let mut target = mk_nil(a, nat);
        for k in (0..16u32).rev() {
            let kn = mk_nat_lit(a, k);
            target = mk_cons(a, nat, kn, target);
        }
        let eq = a.mk_eq_typed(lnat, vxs, target);
        mk_lam(a, 0, lnat, eq)
    })?;
    let _ = admit_def(core, C_KP_DROP, 1, register_k_policy_compact_sigs, |a| {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(a, tv0);
        let nl_ty = a.ty_fun(nat, ltv0);
        let vxs = a.mk_fvar(0, ltv0);
        let vn = a.mk_fvar(1, nat);
        let vh = a.mk_fvar(2, tv0);
        let vrec = a.mk_fvar(3, nl_ty);
        let vn2 = a.mk_fvar(4, nat);
        let vk = a.mk_fvar(5, nat);
        let vunused = a.mk_fvar(6, ltv0);
        let nil0 = mk_nil(a, tv0);
        let base_fn = mk_lam(a, 4, nat, nil0);
        let nz = mk_nat_zero(a);
        let rec0 = a.mk_app(vrec, nz);
        let ch = mk_cons(a, tv0, vh, rec0);
        let rec_k = a.mk_app(vrec, vk);
        let s_fn = mk_lam_many(a, &[(5, nat), (6, ltv0)], rec_k);
        let _ = vunused;
        let step_body = mk_nat_rec(a, ltv0, ch, s_fn, vn2);
        let step_fn = mk_lam_many(a, &[(2, tv0), (3, nl_ty), (4, nat)], step_body);
        let fold = mk_list_fold(a, tv0, nl_ty, base_fn, step_fn, vxs);
        let body = a.mk_app(fold, vn);
        mk_lam_many(a, &[(0, ltv0), (1, nat)], body)
    })?;
    let _ = admit_def(core, C_KP_TAKE, 1, register_k_policy_compact_sigs, |a| {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(a, tv0);
        let nl_ty = a.ty_fun(nat, ltv0);
        let vxs = a.mk_fvar(0, ltv0);
        let vn = a.mk_fvar(1, nat);
        let vh = a.mk_fvar(2, tv0);
        let vrec = a.mk_fvar(3, nl_ty);
        let vn2 = a.mk_fvar(4, nat);
        let vk = a.mk_fvar(5, nat);
        let vunused = a.mk_fvar(6, ltv0);
        let nil0 = mk_nil(a, tv0);
        let base_fn = mk_lam(a, 4, nat, nil0);
        let rec_k = a.mk_app(vrec, vk);
        let ch_k = mk_cons(a, tv0, vh, rec_k);
        let s_fn = mk_lam_many(a, &[(5, nat), (6, ltv0)], ch_k);
        let _ = vunused;
        let step_body = mk_nat_rec(a, ltv0, nil0, s_fn, vn2);
        let step_fn = mk_lam_many(a, &[(2, tv0), (3, nl_ty), (4, nat)], step_body);
        let fold = mk_list_fold(a, tv0, nl_ty, base_fn, step_fn, vxs);
        let body = a.mk_app(fold, vn);
        mk_lam_many(a, &[(0, ltv0), (1, nat)], body)
    })?;
    let _ = admit_def(core, C_KP_LE64, 0, register_k_policy_compact_sigs, |a| {
        let nat = ty_nat(a);
        let lnat = ty_list(a, nat);
        let vxs = a.mk_fvar(0, lnat);
        let vb = a.mk_fvar(1, nat);
        let vrec = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(a);
        let n256 = a.mk_const0(C_POW2_8);
        let m256 = mk_nat_mul(a, n256, vrec);
        let add_b = mk_nat_add(a, vb, m256);
        let step = mk_lam_many(a, &[(1, nat), (2, nat)], add_b);
        let body = mk_list_fold(a, nat, nat, nz, step, vxs);
        mk_lam(a, 0, lnat, body)
    })?;
    let _ = admit_def(core, C_KP_F64, 0, register_k_policy_compact_sigs, |a| {
        let nat = ty_nat(a);
        let lnat = ty_list(a, nat);
        let vxs = a.mk_fvar(0, lnat);
        let voff = a.mk_fvar(1, nat);
        let n8 = mk_nat_lit(a, 8);
        let c_dr = a.mk_const(C_KP_DROP, vec![nat]);
        let c_tk = a.mk_const(C_KP_TAKE, vec![nat]);
        let c_l64 = a.mk_const0(C_KP_LE64);
        let dr = mk_app2(a, c_dr, vxs, voff);
        let tk = mk_app2(a, c_tk, dr, n8);
        let body = a.mk_app(c_l64, tk);
        mk_lam_many(a, &[(0, lnat), (1, nat)], body)
    })?;

    // 2. Prove `b2ns_inj`: `⊢ C_KP_B2NS a = C_KP_B2NS b ==> a = b` (using `bundle.hoare.byte_to_nat_inj`!)
    let b2ns_inj = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let va = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, bytes);
        let c_b2ns = a.mk_const0(C_KP_B2NS);
        let body_a = {
            let lhs = a.mk_app(c_b2ns, va);
            let rhs = a.mk_app(c_b2ns, vb);
            let h = a.mk_eq_typed(lnat, lhs, rhs);
            let c = a.mk_eq_typed(bytes, va, vb);
            let imp = mk_c_imp(&mut a, h, c);
            mk_c_forall(&mut a, 1, bytes, imp)
        };
        let pred_a = mk_lam(&mut a, 0, bytes, body_a);
        let mut tp = TheoryProof::new(&mut a);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let nil_n = mk_nil(tp.arena_mut(), nat);
        let fnil = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, byte), (1, lnat)])
        };
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, byte), (1, lnat)])
        };
        let cneq = {
            let r = ref_core(core, &mut tp, nl.list_cons_neq_nil)?;
            tp.inst_type(r, vec![(0, nat)])
        };
        let b2n_inj = ref_core(core, &mut tp, bundle.hoare.byte_to_nat_inj)?;
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(lnat, lnat);
            tp.arena_mut().ty_fun(byte, t1)
        };
        let eval_b2ns_nil = |tp: &mut TheoryProof<'_>| -> Result<Step, String> {
            let u = unfold_const_app(core, tp, C_KP_B2NS, &[], &[nil_b])?;
            let (_, _, ur) = dest_eq_res(tp, u.concl, "b2n nil")?;
            let (r1, _) = dest_app_res(tp, ur, "b2n1")?;
            let (r2, s_fn) = dest_app_res(tp, r1, "b2n2")?;
            let (_, z_tm) = dest_app_res(tp, r2, "b2n3")?;
            let fi = tp.inst_term(fnil, vec![(0, lnat, z_tm), (1, s_ty, s_fn)]);
            Ok(tp.trans(u, fi))
        };
        let eval_b2ns_cons = |tp: &mut TheoryProof<'_>, x: TermId, xs: TermId| -> Result<Step, String> {
            let c_xxs = mk_cons(tp.arena_mut(), byte, x, xs);
            let u1 = unfold_const_app(core, tp, C_KP_B2NS, &[], &[c_xxs])?;
            let u2 = unfold_const_app(core, tp, C_KP_B2NS, &[], &[xs])?;
            let (_, _, ur) = dest_eq_res(tp, u1.concl, "b2n cons")?;
            let (r1, _) = dest_app_res(tp, ur, "b2c1")?;
            let (r2, s_fn) = dest_app_res(tp, r1, "b2c2")?;
            let (_, z_tm) = dest_app_res(tp, r2, "b2c3")?;
            let fi = tp.inst_term(fcons, vec![(0, lnat, z_tm), (1, s_ty, s_fn), (2, byte, x), (3, bytes, xs)]);
            let fold_t = mk_list_fold(tp.arena_mut(), byte, lnat, z_tm, s_fn, xs);
            let bt = tp.beta_n(s_fn, &[x, fold_t]);
            let (_, _, br) = dest_eq_res(tp, bt.concl, "b2c bt")?;
            let (app_f, _) = dest_app_res(tp, br, "b2c af")?;
            let u2_s = tp.sym(u2);
            let rw = tp.app_eq(app_f, u2_s);
            Ok(tp.trans_chain(&[u1, fi, bt, rw]))
        };

        let eq_nil = eval_b2ns_nil(&mut tp)?;
        let eq_nil_s = tp.sym(eq_nil);

        // Base `a = NIL`
        let p_nil = {
            let pred_b = {
                let lhs = tp.arena_mut().mk_app(c_b2ns, nil_b);
                let rhs = tp.arena_mut().mk_app(c_b2ns, vb);
                let h = tp.arena_mut().mk_eq_typed(lnat, lhs, rhs);
                let c = tp.arena_mut().mk_eq_typed(bytes, nil_b, vb);
                let imp = mk_c_imp(tp.arena_mut(), h, c);
                mk_lam(tp.arena_mut(), 1, bytes, imp)
            };
            let pb_nil = {
                let lhs = tp.arena_mut().mk_app(c_b2ns, nil_b);
                let h = tp.arena_mut().mk_eq_typed(lnat, lhs, lhs);
                let r = tp.refl(nil_b);
                let d = tp.disch(l, h, r);
                let bt = tp.beta(pred_b, nil_b);
                tp.eq_mp_rev(bt, d)
            };
            let pb_cons = {
                let vbh = tp.arena_mut().mk_fvar(20, byte);
                let vbt = tp.arena_mut().mk_fvar(21, bytes);
                let cb = mk_cons(tp.arena_mut(), byte, vbh, vbt);
                let lhs = tp.arena_mut().mk_app(c_b2ns, nil_b);
                let rhs = tp.arena_mut().mk_app(c_b2ns, cb);
                let h = tp.arena_mut().mk_eq_typed(lnat, lhs, rhs);
                let c = tp.arena_mut().mk_eq_typed(bytes, nil_b, cb);
                let a_h = tp.assume(h);
                let eb = eval_b2ns_cons(&mut tp, vbh, vbt)?;
                let n_eq_c = tp.trans_chain(&[eq_nil_s, a_h, eb]);
                let c_eq_n = tp.sym(n_eq_c);
                let b2n_h = mk_byte_to_nat(tp.arena_mut(), vbh);
                let b2ns_t = tp.arena_mut().mk_app(c_b2ns, vbt);
                let neq_i = tp.inst_term(cneq, vec![(0, nat, b2n_h), (1, lnat, b2ns_t)]);
                let fls = tp.not_elim(l, neq_i, c_eq_n);
                let res = tp.false_elim(l, fls, c);
                let d = tp.disch(l, h, res);
                let bt = tp.beta(pred_b, cb);
                let res_b = tp.eq_mp_rev(bt, d);
                let ih_b = tp.arena_mut().mk_app(pred_b, vbt);
                let d_ih = tp.disch(l, ih_b, res_b);
                let fa2 = tp.forall_intro(l, 21, bytes, d_ih);
                tp.forall_intro(l, 20, byte, fa2)
            };
            let all_b = list_induction_step(&mut tp, nl, byte, pred_b, pb_nil, pb_cons);
            let bt_a = tp.beta(pred_a, nil_b);
            tp.eq_mp_rev(bt_a, all_b)
        };

        // Step `a = CONS ah at`
        let p_cons = {
            let vah = tp.arena_mut().mk_fvar(10, byte);
            let vat = tp.arena_mut().mk_fvar(11, bytes);
            let ca = mk_cons(tp.arena_mut(), byte, vah, vat);
            let ih_app = tp.arena_mut().mk_app(pred_a, vat);
            let a_ih = tp.assume(ih_app);
            let bt_at = tp.beta(pred_a, vat);
            let ih = tp.eq_mp(bt_at, a_ih);
            let ea = eval_b2ns_cons(&mut tp, vah, vat)?;
            let ea_s = tp.sym(ea);

            let pred_b = {
                let lhs = tp.arena_mut().mk_app(c_b2ns, ca);
                let rhs = tp.arena_mut().mk_app(c_b2ns, vb);
                let h = tp.arena_mut().mk_eq_typed(lnat, lhs, rhs);
                let c = tp.arena_mut().mk_eq_typed(bytes, ca, vb);
                let imp = mk_c_imp(tp.arena_mut(), h, c);
                mk_lam(tp.arena_mut(), 1, bytes, imp)
            };
            let pb_nil = {
                let lhs = tp.arena_mut().mk_app(c_b2ns, ca);
                let rhs = tp.arena_mut().mk_app(c_b2ns, nil_b);
                let h = tp.arena_mut().mk_eq_typed(lnat, lhs, rhs);
                let c = tp.arena_mut().mk_eq_typed(bytes, ca, nil_b);
                let a_h = tp.assume(h);
                let c_eq_n = tp.trans_chain(&[ea_s, a_h, eq_nil]);
                let b2n_h = mk_byte_to_nat(tp.arena_mut(), vah);
                let b2ns_t = tp.arena_mut().mk_app(c_b2ns, vat);
                let neq_i = tp.inst_term(cneq, vec![(0, nat, b2n_h), (1, lnat, b2ns_t)]);
                let fls = tp.not_elim(l, neq_i, c_eq_n);
                let res = tp.false_elim(l, fls, c);
                let d = tp.disch(l, h, res);
                let bt = tp.beta(pred_b, nil_b);
                tp.eq_mp_rev(bt, d)
            };
            let pb_cons = {
                let vbh = tp.arena_mut().mk_fvar(20, byte);
                let vbt = tp.arena_mut().mk_fvar(21, bytes);
                let cb = mk_cons(tp.arena_mut(), byte, vbh, vbt);
                let lhs = tp.arena_mut().mk_app(c_b2ns, ca);
                let rhs = tp.arena_mut().mk_app(c_b2ns, cb);
                let h = tp.arena_mut().mk_eq_typed(lnat, lhs, rhs);
                let a_h = tp.assume(h);
                let eb = eval_b2ns_cons(&mut tp, vbh, vbt)?;
                let c_eq = tp.trans_chain(&[ea_s, a_h, eb]);
                let cj_inj = list_cons_inj_step(&mut tp, nl, nat, c_eq);
                let eq_hd = tp.conj_l(l, cj_inj);
                let eq_tl = tp.conj_r(l, cj_inj);
                let inj_i = tp.inst_term(b2n_inj, vec![(0, byte, vah), (1, byte, vbh)]);
                let ah_eq_bh = tp.mp(l, inj_i, eq_hd);
                let ih_bt = tp.forall_elim(l, ih, vbt);
                let at_eq_bt = tp.mp(l, ih_bt, eq_tl);
                let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);
                let res = tp.app2_eq(cons_c, ah_eq_bh, at_eq_bt);
                let d = tp.disch(l, h, res);
                let bt = tp.beta(pred_b, cb);
                let res_b = tp.eq_mp_rev(bt, d);
                let ih_b = tp.arena_mut().mk_app(pred_b, vbt);
                let d_ih = tp.disch(l, ih_b, res_b);
                let fa2 = tp.forall_intro(l, 21, bytes, d_ih);
                tp.forall_intro(l, 20, byte, fa2)
            };
            let all_b = list_induction_step(&mut tp, nl, byte, pred_b, pb_nil, pb_cons);
            let bt_a = tp.beta(pred_a, ca);
            let res_a = tp.eq_mp_rev(bt_a, all_b);
            let d_ih = tp.disch(l, ih_app, res_a);
            let fa2 = tp.forall_intro(l, 11, bytes, d_ih);
            tp.forall_intro(l, 10, byte, fa2)
        };
        let _ = nil_n;
        let all_a = list_induction_step(&mut tp, nl, byte, pred_a, p_nil, p_cons);
        let fa_b = tp.forall_elim(l, all_a, va);
        let _ = tp.forall_elim(l, fa_b, vb);
        admit_tp(core, &tp, "kp_b2ns_inj")?
    };

    // ctx[0]: `⊢ C_KP_SPEC_OK (C_KP_B2NS hp) (C_KP_B2NS hc) (C_KP_B2NS sc) (C_KP_B2NS sn) = C_ACTIVATE_AUTHORIZED hp hc sc sn`
    let spec_ok_eq_activate = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vhp = a.mk_fvar(0, bytes);
        let vhc = a.mk_fvar(1, bytes);
        let vsc = a.mk_fvar(2, bytes);
        let vsn = a.mk_fvar(3, bytes);
        let c_b2ns = a.mk_const0(C_KP_B2NS);
        let c_act = a.mk_const0(C_ACTIVATE_AUTHORIZED);
        let np = a.mk_app(c_b2ns, vhp);
        let nc = a.mk_app(c_b2ns, vhc);
        let ncur = a.mk_app(c_b2ns, vsc);
        let nnew = a.mk_app(c_b2ns, vsn);
        let mut tp = TheoryProof::new(&mut a);
        let u_spec = unfold_const_app(core, &mut tp, C_KP_SPEC_OK, &[], &[np, nc, ncur, nnew])?;
        let (_, spec_lhs, _) = dest_eq_res(&tp, u_spec.concl, "spec lhs")?;
        let act_tm = {
            let t1 = tp.arena_mut().mk_app(c_act, vhp);
            let t2 = tp.arena_mut().mk_app(t1, vhc);
            let t3 = tp.arena_mut().mk_app(t2, vsc);
            tp.arena_mut().mk_app(t3, vsn)
        };
        // Forward: `spec_lhs ==> act_tm`
        let fwd = {
            let a_s = tp.assume(spec_lhs);
            let fa = tp.eq_mp(u_spec, a_s);
            let e1 = tp.forall_elim(l, fa, vhp);
            let e2 = tp.forall_elim(l, e1, vhc);
            let e3 = tp.forall_elim(l, e2, vsc);
            let e4 = tp.forall_elim(l, e3, vsn);
            let r1 = tp.refl(np);
            let r2 = tp.refl(nc);
            let r3 = tp.refl(ncur);
            let r4 = tp.refl(nnew);
            tp.mp_many(l, e4, &[r1, r2, r3, r4])
        };
        // Backward: `act_tm ==> spec_lhs` (via `b2ns_inj`!)
        let bwd = {
            let a_act = tp.assume(act_tm);
            let inj = ref_core(core, &mut tp, b2ns_inj)?;
            let nat_ty = ty_nat(tp.arena_mut());
            let lnat = ty_list(tp.arena_mut(), nat_ty);
            let vhp2 = tp.arena_mut().mk_fvar(10, bytes);
            let vhc2 = tp.arena_mut().mk_fvar(11, bytes);
            let vsc2 = tp.arena_mut().mk_fvar(12, bytes);
            let vsn2 = tp.arena_mut().mk_fvar(13, bytes);
            let np2 = tp.arena_mut().mk_app(c_b2ns, vhp2);
            let nc2 = tp.arena_mut().mk_app(c_b2ns, vhc2);
            let ncur2 = tp.arena_mut().mk_app(c_b2ns, vsc2);
            let nnew2 = tp.arena_mut().mk_app(c_b2ns, vsn2);
            let h1 = tp.arena_mut().mk_eq_typed(lnat, np2, np);
            let h2 = tp.arena_mut().mk_eq_typed(lnat, nc2, nc);
            let h3 = tp.arena_mut().mk_eq_typed(lnat, ncur2, ncur);
            let h4 = tp.arena_mut().mk_eq_typed(lnat, nnew2, nnew);
            let a1 = tp.assume(h1);
            let a2 = tp.assume(h2);
            let a3 = tp.assume(h3);
            let a4 = tp.assume(h4);
            let i1 = tp.inst_term(inj, vec![(0, bytes, vhp2), (1, bytes, vhp)]);
            let i2 = tp.inst_term(inj, vec![(0, bytes, vhc2), (1, bytes, vhc)]);
            let i3 = tp.inst_term(inj, vec![(0, bytes, vsc2), (1, bytes, vsc)]);
            let i4 = tp.inst_term(inj, vec![(0, bytes, vsn2), (1, bytes, vsn)]);
            let eq1 = tp.mp(l, i1, a1);
            let eq2 = tp.mp(l, i2, a2);
            let eq3 = tp.mp(l, i3, a3);
            let eq4 = tp.mp(l, i4, a4);
            let rw = tp.app_many_eq(c_act, &[eq1, eq2, eq3, eq4]);
            let act2 = tp.eq_mp_rev(rw, a_act);
            let d = tp.disch_many(l, &[h1, h2, h3, h4], act2);
            let fa = tp.forall_intro_many(l, &[(10, bytes), (11, bytes), (12, bytes), (13, bytes)], d);
            tp.eq_mp_rev(u_spec, fa)
        };
        let _ = tp.deduct(bwd, fwd);
        admit_tp(core, &tp, "kp_spec_ok_eq_activate")?
    };

    // Mandatory `0x07` non-vacuity disproof for `C_KP_SPEC_OK` on `bad_s_new`!
    let spec_ok_non_vacuity = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let dis = ref_core(core, &mut tp, lemmas.non_vacuity_disproof)?;
        let (not_c, act_bad) = dest_app_res(&tp, dis.concl, "dis act_bad")?;
        let (a3, bad_sn) = dest_app_res(&tp, act_bad, "bad_sn")?;
        let (a2, sc_lit) = dest_app_res(&tp, a3, "sc_lit")?;
        let (a1, hc_lit) = dest_app_res(&tp, a2, "hc_lit")?;
        let (_, hp_lit) = dest_app_res(&tp, a1, "hp_lit")?;
        let br = ref_core(core, &mut tp, spec_ok_eq_activate)?;
        let br_i = tp.inst_term(
            br,
            vec![(0, bytes, hp_lit), (1, bytes, hc_lit), (2, bytes, sc_lit), (3, bytes, bad_sn)],
        );
        let rw = tp.app_eq(not_c, br_i);
        let _ = tp.eq_mp_rev(rw, dis);
        admit_tp(core, &tp, "kp_spec_ok_non_vacuity")?
    };

    // ctx[3]: `⊢ C_KP_B2NS C_BNIL = NIL` (~50B)
    let b2ns_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let lnat = ty_list(&mut a, nat);
        let c_b2ns = a.mk_const0(C_KP_B2NS);
        let mut tp = TheoryProof::new(&mut a);
        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let rw_bn = tp.app_eq(c_b2ns, u_bnil);
        let u_b2 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[nil_b])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u_b2.concl, "b2n rhs")?;
        let (r1, _) = dest_app_res(&tp, u_rhs, "b2n1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "b2n2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "b2n3")?;
        let fnil = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, byte), (1, lnat)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(lnat, lnat);
            tp.arena_mut().ty_fun(byte, t1)
        };
        let fi = tp.inst_term(fnil, vec![(0, lnat, z_tm), (1, s_ty, s_fn)]);
        let _ = tp.trans_chain(&[rw_bn, u_b2, fi]);
        admit_tp(core, &tp, "kp_b2ns_nil")?
    };

    // ctx[4]: `⊢ C_KP_B2NS (C_BCONS (C_B8 lo hi) bs) = CONS (C_NIB_TO_NAT lo + C_N16 * C_NIB_TO_NAT hi) (C_KP_B2NS bs)`
    let b2ns_cons_b8 = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let nib = ty_nib(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let vlo = a.mk_fvar(0, nib);
        let vhi = a.mk_fvar(1, nib);
        let vbs = a.mk_fvar(2, bytes);
        let c_b8 = a.mk_const0(C_B8);
        let c_b2ns = a.mk_const0(C_KP_B2NS);
        let c_b2n = a.mk_const0(C_BYTE_TO_NAT);
        let c_n2n = a.mk_const0(C_NIB_TO_NAT);
        let b8_lh = mk_app2(&mut a, c_b8, vlo, vhi);
        let mut tp = TheoryProof::new(&mut a);

        let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[b8_lh, vbs])?;
        let c_xxs = mk_cons(tp.arena_mut(), byte, b8_lh, vbs);
        let rw_bc = tp.app_eq(c_b2ns, u_bc);
        let u1 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[c_xxs])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[vbs])?;
        let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "b2c rhs")?;
        let (r1, _) = dest_app_res(&tp, u1_rhs, "b2c1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "b2c2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "b2c3")?;
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, byte), (1, lnat)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(lnat, lnat);
            tp.arena_mut().ty_fun(byte, t1)
        };
        let fi = tp.inst_term(
            fcons,
            vec![(0, lnat, z_tm), (1, s_ty, s_fn), (2, byte, b8_lh), (3, bytes, vbs)],
        );
        let fold_t = mk_list_fold(tp.arena_mut(), byte, lnat, z_tm, s_fn, vbs);
        let bt = tp.beta_n(s_fn, &[b8_lh, fold_t]);

        // Unfold `C_BYTE_TO_NAT (C_B8 lo hi) = C_NIB_TO_NAT lo + C_N16 * C_NIB_TO_NAT hi`
        let u_b8 = unfold_const_app(core, &mut tp, C_B8, &[], &[vlo, vhi])?;
        let rw_b8 = tp.app_eq(c_b2n, u_b8);
        let pair_lh = archive_theories::logic::mk_pair(tp.arena_mut(), nib, nib, vlo, vhi);
        let u_b2n = unfold_const_app(core, &mut tp, C_BYTE_TO_NAT, &[], &[pair_lh])?;
        let fp_r = ref_core(core, &mut tp, l.fst_pair)?;
        let sp_r = ref_core(core, &mut tp, l.snd_pair)?;
        let fp_t = tp.inst_type(fp_r, vec![(0, nib), (1, nib)]);
        let sp_t = tp.inst_type(sp_r, vec![(0, nib), (1, nib)]);
        let fst_eq = tp.inst_term(fp_t, vec![(0, nib, vlo), (1, nib, vhi)]);
        let snd_eq = tp.inst_term(sp_t, vec![(0, nib, vlo), (1, nib, vhi)]);
        let n_lo_eq = tp.app_eq(c_n2n, fst_eq);
        let n_hi_eq = tp.app_eq(c_n2n, snd_eq);
        let n16 = tp.arena_mut().mk_const0(C_N16);
        let r_n16 = tp.refl(n16);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let rw_mul = tp.app2_eq(mul_c, r_n16, n_hi_eq);
        let rw_add = tp.app2_eq(add_c, n_lo_eq, rw_mul);
        let b2n_eq = tp.trans_chain(&[rw_b8, u_b2n, rw_add]);

        let cons_c = tp.arena_mut().mk_const(C_CONS, vec![nat]);
        let u2_s = tp.sym(u2);
        let rw_cons = tp.app2_eq(cons_c, b2n_eq, u2_s);
        let _ = tp.trans_chain(&[rw_bc, u1, fi, bt, rw_cons]);
        admit_tp(core, &tp, "kp_b2ns_cons_b8")?
    };

    // ctx[8]: `⊢ C_KP_NIB_TAB_OK (NCN (C_NIB_TO_NAT C_NIB_0) (... NIL))`
    let nib_tab_ok = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let c_ncn = a.mk_const0(C_KP_NCN);
        let mut xs_tm = mk_nil(&mut a, nat);
        for k in (0..16u8).rev() {
            let nk = mk_nib_const(&mut a, k);
            let n2n_k = mk_nib_to_nat(&mut a, nk);
            xs_tm = mk_app2(&mut a, c_ncn, n2n_k, xs_tm);
        }
        let mut tp = TheoryProof::new(&mut a);
        let u_ok = unfold_const_app(core, &mut tp, C_KP_NIB_TAB_OK, &[], &[xs_tm])?;
        // Prove `xs_tm = [0, 1, ..., 15]` bottom-up using `C_KP_NCN` + `C_NIB_TO_NAT C_NIB_k = k`!
        let c_cons_n = tp.arena_mut().mk_const(C_CONS, vec![nat]);
        let nil_n = mk_nil(tp.arena_mut(), nat);
        let mut cur_eq = tp.refl(nil_n);
        let mut cur_xs = nil_n;
        let b_ty = tp.arena().ty_bool();
        let bb_ty = ty_pair(tp.arena_mut(), b_ty, b_ty);
        let c_n2n = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
        let c_add = tp.arena_mut().mk_const0(C_NAT_ADD);
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let asuc = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let eval_add = |tp: &mut TheoryProof<'_>, x_val: u32, y_val: u32| -> Step {
            let mut acc = {
                let y_tm = mk_nat_lit(tp.arena_mut(), y_val);
                tp.inst_term(az, vec![(0, nat, y_tm)])
            };
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            for j in 0..x_val {
                let j_tm = mk_nat_lit(tp.arena_mut(), j);
                let y_tm = mk_nat_lit(tp.arena_mut(), y_val);
                let st = tp.inst_term(asuc, vec![(0, nat, j_tm), (1, nat, y_tm)]);
                let s_acc = tp.app_eq(suc_c, acc);
                acc = tp.trans(st, s_acc);
            }
            acc
        };
        let eval_mul = |tp: &mut TheoryProof<'_>, x_val: u32, y_val: u32| -> Step {
            let y_tm = mk_nat_lit(tp.arena_mut(), y_val);
            let mut acc = tp.inst_term(mz, vec![(0, nat, y_tm)]);
            for j in 0..x_val {
                let j_tm = mk_nat_lit(tp.arena_mut(), j);
                let st = tp.inst_term(ms, vec![(0, nat, j_tm), (1, nat, y_tm)]);
                let r_y = tp.refl(y_tm);
                let rw_m = tp.app2_eq(c_add, r_y, acc);
                let add_e = eval_add(tp, y_val, j * y_val);
                acc = tp.trans_chain(&[st, rw_m, add_e]);
            }
            acc
        };
        for k in (0..16u8).rev() {
            let nk = mk_nib_const(tp.arena_mut(), k);
            let n2n_k = mk_nib_to_nat(tp.arena_mut(), nk);
            let u_ncn = unfold_const_app(core, &mut tp, C_KP_NCN, &[], &[n2n_k, cur_xs])?;
            // Prove `C_NIB_TO_NAT C_NIB_k = mk_nat_lit(k)`
            let u_nk = unfold_const_app(core, &mut tp, C_NIB_BASE + u32::from(k), &[], &[])?;
            let (_, _, nk_rhs) = dest_eq_res(&tp, u_nk.concl, "nk rhs")?;
            let rw_nk = tp.app_eq(c_n2n, u_nk);
            let u_n2n = unfold_const_app(core, &mut tp, C_NIB_TO_NAT, &[], &[nk_rhs])?;
            // Evaluate `FST`/`SND` and `COND` on the 4 bits of `k`
            let b0_v = (k & 1) != 0;
            let b1_v = (k & 2) != 0;
            let b2_v = (k & 4) != 0;
            let b3_v = (k & 8) != 0;
            let mk_b = |ar: &mut HolArena, v: bool| {
                if v {
                    ar.mk_const0(C_TRUE)
                } else {
                    ar.mk_const0(C_FALSE)
                }
            };
            let b0 = mk_b(tp.arena_mut(), b0_v);
            let b1 = mk_b(tp.arena_mut(), b1_v);
            let b2 = mk_b(tp.arena_mut(), b2_v);
            let b3 = mk_b(tp.arena_mut(), b3_v);
            let p01 = archive_theories::logic::mk_pair(tp.arena_mut(), b_ty, b_ty, b0, b1);
            let p23 = archive_theories::logic::mk_pair(tp.arena_mut(), b_ty, b_ty, b2, b3);
            let fp_r = ref_core(core, &mut tp, l.fst_pair)?;
            let sp_r = ref_core(core, &mut tp, l.snd_pair)?;
            let fp_bb = tp.inst_type(fp_r, vec![(0, bb_ty), (1, bb_ty)]);
            let sp_bb = tp.inst_type(sp_r, vec![(0, bb_ty), (1, bb_ty)]);
            let fp_b = tp.inst_type(fp_r, vec![(0, b_ty), (1, b_ty)]);
            let sp_b = tp.inst_type(sp_r, vec![(0, b_ty), (1, b_ty)]);
            let fst_n = tp.inst_term(fp_bb, vec![(0, bb_ty, p01), (1, bb_ty, p23)]);
            let snd_n = tp.inst_term(sp_bb, vec![(0, bb_ty, p01), (1, bb_ty, p23)]);
            let fst_c_b = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![b_ty, b_ty]);
            let snd_c_b = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![b_ty, b_ty]);
            let e_b0 = {
                let s1 = tp.app_eq(fst_c_b, fst_n);
                let s2 = tp.inst_term(fp_b, vec![(0, b_ty, b0), (1, b_ty, b1)]);
                tp.trans(s1, s2)
            };
            let e_b1 = {
                let s1 = tp.app_eq(snd_c_b, fst_n);
                let s2 = tp.inst_term(sp_b, vec![(0, b_ty, b0), (1, b_ty, b1)]);
                tp.trans(s1, s2)
            };
            let e_b2 = {
                let s1 = tp.app_eq(fst_c_b, snd_n);
                let s2 = tp.inst_term(fp_b, vec![(0, b_ty, b2), (1, b_ty, b3)]);
                tp.trans(s1, s2)
            };
            let e_b3 = {
                let s1 = tp.app_eq(snd_c_b, snd_n);
                let s2 = tp.inst_term(sp_b, vec![(0, b_ty, b2), (1, b_ty, b3)]);
                tp.trans(s1, s2)
            };
            let cond_bit = |tp: &mut TheoryProof<'_>, eb: Step, bv: bool, wt: TermId, w_eq_lit: Step| -> Step {
                let cond_c = tp.arena_mut().mk_const(C_COND, vec![nat]);
                let zt = mk_nat_zero(tp.arena_mut());
                let r_w = tp.refl(wt);
                let r_z = tp.refl(zt);
                let rw = tp.app_many_eq(cond_c, &[eb, r_w, r_z]);
                let ev = if bv {
                    let tr_tm = tp.arena_mut().mk_const0(C_TRUE);
                    let tr = tp.truth(l);
                    let c_t = crate::proof_helpers::cond_if_true(tp, l, nat, tr_tm, wt, zt, tr);
                    tp.trans(c_t, w_eq_lit)
                } else {
                    let f_tm = tp.arena_mut().mk_const0(C_FALSE);
                    let af = tp.assume(f_tm);
                    let nf = tp.not_intro(l, f_tm, af);
                    crate::proof_helpers::cond_if_false(tp, l, nat, f_tm, wt, zt, nf)
                };
                tp.trans(rw, ev)
            };
            let n1_t = mk_nat_lit(tp.arena_mut(), 1);
            let n2_t = tp.arena_mut().mk_const0(C_N2);
            let n4_t = tp.arena_mut().mk_const0(C_N4);
            let n8_t = tp.arena_mut().mk_const0(C_N8);
            let r_n1 = tp.refl(n1_t);
            let u_n2 = unfold_const_app(core, &mut tp, C_N2, &[], &[])?;
            let u_n4 = {
                let u = unfold_const_app(core, &mut tp, C_N4, &[], &[])?;
                let (_, _, ur) = dest_eq_res(&tp, u.concl, "n4")?;
                if ur == mk_nat_lit(tp.arena_mut(), 4) {
                    u
                } else {
                    let rw = tp.app2_eq(c_add, u_n2, u_n2);
                    let ev = eval_add(&mut tp, 2, 2);
                    tp.trans_chain(&[u, rw, ev])
                }
            };
            let u_n8 = {
                let u = unfold_const_app(core, &mut tp, C_N8, &[], &[])?;
                let (_, _, ur) = dest_eq_res(&tp, u.concl, "n8")?;
                if ur == mk_nat_lit(tp.arena_mut(), 8) {
                    u
                } else {
                    let rw = tp.app2_eq(c_add, u_n4, u_n4);
                    let ev = eval_add(&mut tp, 4, 4);
                    tp.trans_chain(&[u, rw, ev])
                }
            };
            let c0 = cond_bit(&mut tp, e_b0, b0_v, n1_t, r_n1);
            let c1 = cond_bit(&mut tp, e_b1, b1_v, n2_t, u_n2);
            let c2 = cond_bit(&mut tp, e_b2, b2_v, n4_t, u_n4);
            let c3 = cond_bit(&mut tp, e_b3, b3_v, n8_t, u_n8);
            // `u_n2n` RHS is `(c0 + c1) + (c2 + c3)`!
            let (_, _, u_n2n_rhs) = dest_eq_res(&tp, u_n2n.concl, "n2n rhs")?;
            let (_, l0, _) = dest_eq_res(&tp, c0.concl, "c0")?;
            let (_, l1, _) = dest_eq_res(&tp, c1.concl, "c1")?;
            let (_, l2, _) = dest_eq_res(&tp, c2.concl, "c2")?;
            let (_, l3, _) = dest_eq_res(&tp, c3.concl, "c3")?;
            let rw_bits = crate::proof_helpers::rewrite_subterms(
                &mut tp,
                u_n2n_rhs,
                &[(l0, c0), (l1, c1), (l2, c2), (l3, c3)],
            )?;
            let v0 = u32::from(b0_v);
            let v1 = if b1_v { 2 } else { 0 };
            let v2 = if b2_v { 4 } else { 0 };
            let v3 = if b3_v { 8 } else { 0 };
            let a01 = eval_add(&mut tp, v0, v1);
            let a23 = eval_add(&mut tp, v2, v3);
            let a_both = {
                let rw = tp.app2_eq(c_add, a01, a23);
                let ev = eval_add(&mut tp, v0 + v1, v2 + v3);
                tp.trans(rw, ev)
            };
            let _ = eval_mul;
            let eq_k = tp.trans_chain(&[rw_nk, u_n2n, rw_bits, a_both]);
            let cons_eq = tp.app2_eq(c_cons_n, eq_k, cur_eq);
            cur_eq = tp.trans(u_ncn, cons_eq);
            cur_xs = mk_app2(tp.arena_mut(), c_ncn, n2n_k, cur_xs);
        }
        let _ = tp.eq_mp_rev(u_ok, cur_eq);
        admit_tp(core, &tp, "kp_nib_tab_ok")?
    };

    // ctx[9]: `⊢ C_KP_DROP ['0] xs 0 = xs`
    let drop_zero = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(&mut a, tv0);
        let nl_ty = a.ty_fun(nat, ltv0);
        let vxs = a.mk_fvar(0, ltv0);
        let nz = mk_nat_zero(&mut a);
        let pred = {
            let c_dr = a.mk_const(C_KP_DROP, vec![tv0]);
            let dr = mk_app2(&mut a, c_dr, vxs, nz);
            let eq = a.mk_eq_typed(ltv0, dr, vxs);
            mk_lam(&mut a, 0, ltv0, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let fnil = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, tv0), (1, nl_ty)])
        };
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, tv0), (1, nl_ty)])
        };
        let rz = {
            let r = ref_core(core, &mut tp, prov.nat_rec_zero)?;
            tp.inst_type(r, vec![(0, ltv0)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(nl_ty, nl_ty);
            tp.arena_mut().ty_fun(tv0, t1)
        };
        let r_s_ty = {
            let t1 = tp.arena_mut().ty_fun(ltv0, ltv0);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let p_nil = {
            let u = unfold_const_app(core, &mut tp, C_KP_DROP, &[(0, tv0)], &[nil0, nz])?;
            let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "dz nil")?;
            let (fold_tm, _) = dest_app_res(&tp, u_rhs, "dz fold")?;
            let (r1, _) = dest_app_res(&tp, fold_tm, "dz1")?;
            let (r2, s_fn) = dest_app_res(&tp, r1, "dz2")?;
            let (_, z_fn) = dest_app_res(&tp, r2, "dz3")?;
            let fi = tp.inst_term(fnil, vec![(0, nl_ty, z_fn), (1, s_ty, s_fn)]);
            let r_nz = tp.refl(nz);
            let ap = tp.mk_comb(fi, r_nz);
            let bt = tp.beta(z_fn, nz);
            let eq = tp.trans_chain(&[u, ap, bt]);
            let bt_p = tp.beta(pred, nil0);
            tp.eq_mp_rev(bt_p, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, tv0);
            let vt = tp.arena_mut().mk_fvar(11, ltv0);
            let c_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);
            let u1 = unfold_const_app(core, &mut tp, C_KP_DROP, &[(0, tv0)], &[c_ht, nz])?;
            let u2 = unfold_const_app(core, &mut tp, C_KP_DROP, &[(0, tv0)], &[vt, nz])?;
            let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "dz c")?;
            let (fold_tm, _) = dest_app_res(&tp, u1_rhs, "dz cf")?;
            let (r1, _) = dest_app_res(&tp, fold_tm, "dz c1")?;
            let (r2, s_fn) = dest_app_res(&tp, r1, "dz c2")?;
            let (_, z_fn) = dest_app_res(&tp, r2, "dz c3")?;
            let fi = tp.inst_term(
                fcons,
                vec![(0, nl_ty, z_fn), (1, s_ty, s_fn), (2, tv0, vh), (3, ltv0, vt)],
            );
            let r_nz = tp.refl(nz);
            let ap = tp.mk_comb(fi, r_nz);
            let fold_t = mk_list_fold(tp.arena_mut(), tv0, nl_ty, z_fn, s_fn, vt);
            let bt = tp.beta_n(s_fn, &[vh, fold_t, nz]);
            let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "dz cbt")?;
            let (nr1, _) = dest_app_res(&tp, bt_rhs, "dz nr1")?;
            let (nr2, nr_s) = dest_app_res(&tp, nr1, "dz nr2")?;
            let (_, nr_z) = dest_app_res(&tp, nr2, "dz nr3")?;
            let rzi = tp.inst_term(rz, vec![(0, ltv0, nr_z), (1, r_s_ty, nr_s)]);
            let cons_c = tp.arena_mut().mk_const(C_CONS, vec![tv0]);
            let r_h = tp.refl(vh);
            let u2_s = tp.sym(u2);
            let tail_eq = tp.trans(u2_s, ih);
            let rw_t = tp.app2_eq(cons_c, r_h, tail_eq);
            let eq = tp.trans_chain(&[u1, ap, bt, rzi, rw_t]);
            let bt_p = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_p, eq);
            let d = tp.disch(l, ih_app, res);
            let fa2 = tp.forall_intro(l, 11, ltv0, d);
            tp.forall_intro(l, 10, tv0, fa2)
        };
        let all = list_induction_step(&mut tp, nl, tv0, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, vxs);
        admit_tp(core, &tp, "kp_drop_zero")?
    };

    // ctx[10]: `⊢ C_KP_DROP ['0] (CONS h t) (S n) = C_KP_DROP ['0] t n`
    let drop_suc = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(&mut a, tv0);
        let nl_ty = a.ty_fun(nat, ltv0);
        let vh = a.mk_fvar(0, tv0);
        let vt = a.mk_fvar(1, ltv0);
        let vn = a.mk_fvar(2, nat);
        let c_ht = mk_cons(&mut a, tv0, vh, vt);
        let sn = mk_nat_suc(&mut a, vn);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_KP_DROP, &[(0, tv0)], &[c_ht, sn])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_DROP, &[(0, tv0)], &[vt, vn])?;
        let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "ds")?;
        let (fold_tm, _) = dest_app_res(&tp, u1_rhs, "ds f")?;
        let (r1, _) = dest_app_res(&tp, fold_tm, "ds1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "ds2")?;
        let (_, z_fn) = dest_app_res(&tp, r2, "ds3")?;
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, tv0), (1, nl_ty)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(nl_ty, nl_ty);
            tp.arena_mut().ty_fun(tv0, t1)
        };
        let fi = tp.inst_term(
            fcons,
            vec![(0, nl_ty, z_fn), (1, s_ty, s_fn), (2, tv0, vh), (3, ltv0, vt)],
        );
        let r_sn = tp.refl(sn);
        let ap = tp.mk_comb(fi, r_sn);
        let fold_t = mk_list_fold(tp.arena_mut(), tv0, nl_ty, z_fn, s_fn, vt);
        let bt = tp.beta_n(s_fn, &[vh, fold_t, sn]);
        let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "ds bt")?;
        let (nr1, _) = dest_app_res(&tp, bt_rhs, "ds nr1")?;
        let (nr2, nr_s) = dest_app_res(&tp, nr1, "ds nr2")?;
        let (_, nr_z) = dest_app_res(&tp, nr2, "ds nr3")?;
        let rs = {
            let r = ref_core(core, &mut tp, prov.nat_rec_suc)?;
            tp.inst_type(r, vec![(0, ltv0)])
        };
        let r_s_ty = {
            let t1 = tp.arena_mut().ty_fun(ltv0, ltv0);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let rsi = tp.inst_term(rs, vec![(0, ltv0, nr_z), (1, r_s_ty, nr_s), (2, nat, vn)]);
        let rec_n = mk_nat_rec(tp.arena_mut(), ltv0, nr_z, nr_s, vn);
        let bt2 = tp.beta_n(nr_s, &[vn, rec_n]);
        let u2_s = tp.sym(u2);
        let _ = tp.trans_chain(&[u1, ap, bt, rsi, bt2, u2_s]);
        admit_tp(core, &tp, "kp_drop_suc")?
    };

    // ctx[11]: `⊢ C_KP_TAKE ['0] xs 0 = NIL`
    let take_zero = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(&mut a, tv0);
        let nl_ty = a.ty_fun(nat, ltv0);
        let vxs = a.mk_fvar(0, ltv0);
        let nz = mk_nat_zero(&mut a);
        let nil0 = mk_nil(&mut a, tv0);
        let pred = {
            let c_tk = a.mk_const(C_KP_TAKE, vec![tv0]);
            let tk = mk_app2(&mut a, c_tk, vxs, nz);
            let eq = a.mk_eq_typed(ltv0, tk, nil0);
            mk_lam(&mut a, 0, ltv0, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let fnil = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, tv0), (1, nl_ty)])
        };
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, tv0), (1, nl_ty)])
        };
        let rz = {
            let r = ref_core(core, &mut tp, prov.nat_rec_zero)?;
            tp.inst_type(r, vec![(0, ltv0)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(nl_ty, nl_ty);
            tp.arena_mut().ty_fun(tv0, t1)
        };
        let r_s_ty = {
            let t1 = tp.arena_mut().ty_fun(ltv0, ltv0);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let p_nil = {
            let u = unfold_const_app(core, &mut tp, C_KP_TAKE, &[(0, tv0)], &[nil0, nz])?;
            let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "tz nil")?;
            let (fold_tm, _) = dest_app_res(&tp, u_rhs, "tz fold")?;
            let (r1, _) = dest_app_res(&tp, fold_tm, "tz1")?;
            let (r2, s_fn) = dest_app_res(&tp, r1, "tz2")?;
            let (_, z_fn) = dest_app_res(&tp, r2, "tz3")?;
            let fi = tp.inst_term(fnil, vec![(0, nl_ty, z_fn), (1, s_ty, s_fn)]);
            let r_nz = tp.refl(nz);
            let ap = tp.mk_comb(fi, r_nz);
            let bt = tp.beta(z_fn, nz);
            let eq = tp.trans_chain(&[u, ap, bt]);
            let bt_p = tp.beta(pred, nil0);
            tp.eq_mp_rev(bt_p, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, tv0);
            let vt = tp.arena_mut().mk_fvar(11, ltv0);
            let c_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let u1 = unfold_const_app(core, &mut tp, C_KP_TAKE, &[(0, tv0)], &[c_ht, nz])?;
            let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "tz c")?;
            let (fold_tm, _) = dest_app_res(&tp, u1_rhs, "tz cf")?;
            let (r1, _) = dest_app_res(&tp, fold_tm, "tz c1")?;
            let (r2, s_fn) = dest_app_res(&tp, r1, "tz c2")?;
            let (_, z_fn) = dest_app_res(&tp, r2, "tz c3")?;
            let fi = tp.inst_term(
                fcons,
                vec![(0, nl_ty, z_fn), (1, s_ty, s_fn), (2, tv0, vh), (3, ltv0, vt)],
            );
            let r_nz = tp.refl(nz);
            let ap = tp.mk_comb(fi, r_nz);
            let fold_t = mk_list_fold(tp.arena_mut(), tv0, nl_ty, z_fn, s_fn, vt);
            let bt = tp.beta_n(s_fn, &[vh, fold_t, nz]);
            let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "tz cbt")?;
            let (nr1, _) = dest_app_res(&tp, bt_rhs, "tz nr1")?;
            let (nr2, nr_s) = dest_app_res(&tp, nr1, "tz nr2")?;
            let (_, nr_z) = dest_app_res(&tp, nr2, "tz nr3")?;
            let rzi = tp.inst_term(rz, vec![(0, ltv0, nr_z), (1, r_s_ty, nr_s)]);
            let eq = tp.trans_chain(&[u1, ap, bt, rzi]);
            let bt_p = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_p, eq);
            let d = tp.disch(l, ih_app, res);
            let fa2 = tp.forall_intro(l, 11, ltv0, d);
            tp.forall_intro(l, 10, tv0, fa2)
        };
        let all = list_induction_step(&mut tp, nl, tv0, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, vxs);
        admit_tp(core, &tp, "kp_take_zero")?
    };

    // ctx[12]: `⊢ C_KP_TAKE ['0] (CONS h t) (S n) = CONS h (C_KP_TAKE ['0] t n)`
    let take_suc = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(&mut a, tv0);
        let nl_ty = a.ty_fun(nat, ltv0);
        let vh = a.mk_fvar(0, tv0);
        let vt = a.mk_fvar(1, ltv0);
        let vn = a.mk_fvar(2, nat);
        let c_ht = mk_cons(&mut a, tv0, vh, vt);
        let sn = mk_nat_suc(&mut a, vn);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_KP_TAKE, &[(0, tv0)], &[c_ht, sn])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_TAKE, &[(0, tv0)], &[vt, vn])?;
        let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "ts")?;
        let (fold_tm, _) = dest_app_res(&tp, u1_rhs, "ts f")?;
        let (r1, _) = dest_app_res(&tp, fold_tm, "ts1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "ts2")?;
        let (_, z_fn) = dest_app_res(&tp, r2, "ts3")?;
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, tv0), (1, nl_ty)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(nl_ty, nl_ty);
            tp.arena_mut().ty_fun(tv0, t1)
        };
        let fi = tp.inst_term(
            fcons,
            vec![(0, nl_ty, z_fn), (1, s_ty, s_fn), (2, tv0, vh), (3, ltv0, vt)],
        );
        let r_sn = tp.refl(sn);
        let ap = tp.mk_comb(fi, r_sn);
        let fold_t = mk_list_fold(tp.arena_mut(), tv0, nl_ty, z_fn, s_fn, vt);
        let bt = tp.beta_n(s_fn, &[vh, fold_t, sn]);
        let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "ts bt")?;
        let (nr1, _) = dest_app_res(&tp, bt_rhs, "ts nr1")?;
        let (nr2, nr_s) = dest_app_res(&tp, nr1, "ts nr2")?;
        let (_, nr_z) = dest_app_res(&tp, nr2, "ts nr3")?;
        let rs = {
            let r = ref_core(core, &mut tp, prov.nat_rec_suc)?;
            tp.inst_type(r, vec![(0, ltv0)])
        };
        let r_s_ty = {
            let t1 = tp.arena_mut().ty_fun(ltv0, ltv0);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let rsi = tp.inst_term(rs, vec![(0, ltv0, nr_z), (1, r_s_ty, nr_s), (2, nat, vn)]);
        let rec_n = mk_nat_rec(tp.arena_mut(), ltv0, nr_z, nr_s, vn);
        let bt2 = tp.beta_n(nr_s, &[vn, rec_n]);
        let cons_c = tp.arena_mut().mk_const(C_CONS, vec![tv0]);
        let r_h = tp.refl(vh);
        let u2_s = tp.sym(u2);
        let rw = tp.app2_eq(cons_c, r_h, u2_s);
        let _ = tp.trans_chain(&[u1, ap, bt, rsi, bt2, rw]);
        admit_tp(core, &tp, "kp_take_suc")?
    };

    // ctx[13]: `⊢ C_KP_LE64 NIL = 0`
    let le64_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let nil_n = mk_nil(&mut a, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_KP_LE64, &[], &[nil_n])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "l64n")?;
        let (r1, _) = dest_app_res(&tp, u_rhs, "l64n1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "l64n2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "l64n3")?;
        let fnil = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, nat), (1, nat)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(nat, nat);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let fi = tp.inst_term(fnil, vec![(0, nat, z_tm), (1, s_ty, s_fn)]);
        let _ = tp.trans(u, fi);
        admit_tp(core, &tp, "kp_le64_nil")?
    };

    // ctx[14]: `⊢ C_KP_LE64 (CONS b bs) = b + C_KP_N256 * C_KP_LE64 bs`
    let le64_cons = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let lnat = ty_list(&mut a, nat);
        let vb = a.mk_fvar(0, nat);
        let vbs = a.mk_fvar(1, lnat);
        let c_b = mk_cons(&mut a, nat, vb, vbs);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_KP_LE64, &[], &[c_b])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_LE64, &[], &[vbs])?;
        let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "l64c")?;
        let (r1, _) = dest_app_res(&tp, u1_rhs, "l64c1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "l64c2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "l64c3")?;
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, nat), (1, nat)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(nat, nat);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let fi = tp.inst_term(
            fcons,
            vec![(0, nat, z_tm), (1, s_ty, s_fn), (2, nat, vb), (3, lnat, vbs)],
        );
        let fold_t = mk_list_fold(tp.arena_mut(), nat, nat, z_tm, s_fn, vbs);
        let bt = tp.beta_n(s_fn, &[vb, fold_t]);
        let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "l64c bt")?;
        let u2_s = tp.sym(u2);
        let rw = crate::proof_helpers::rewrite_subterms(&mut tp, bt_rhs, &[(fold_t, u2_s)])?;
        let _ = tp.trans_chain(&[u1, fi, bt, rw]);
        admit_tp(core, &tp, "kp_le64_cons")?
    };

    // Compact Bool-valued polymorphic `ctx` replacement for `spec_ok_eq_activate` (1006B -> ~340B):
    let spec_ok_lift4 = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let c_b2ns = a.mk_const0(C_KP_B2NS);
        let c_spec = a.mk_const0(C_KP_SPEC_OK);
        let c_act = a.mk_const0(C_ACTIVATE_AUTHORIZED);
        let mut tp = TheoryProof::new(&mut a);
        let eq_act = ref_core(core, &mut tp, spec_ok_eq_activate)?;
        let (_, lhs, _) = dest_eq_res(&tp, eq_act.concl, "spec_ok_lift4")?;
        let a_lhs = tp.assume(lhs);
        let act_s = tp.eq_mp(eq_act, a_lhs);
        let imp = tp.disch(l, lhs, act_s);
        let fa = tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes), (3, bytes)], imp);
        let u_l4 = unfold_const_app(
            core,
            &mut tp,
            C_KP_LIFT4_OK,
            &[(0, bytes), (1, lnat)],
            &[c_b2ns, c_spec, c_act],
        )?;
        let _ = tp.eq_mp_rev(u_l4, fa);
        admit_tp(core, &tp, "kp_spec_ok_lift4_ok")?
    };

    let lift4_elim = {
        let mut a = TheoryArena::new();
        register_k_policy_compact_sigs(&mut a);
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let f_ty = a.ty_fun(tv0, tv1);
        let p1 = a.ty_fun(tv1, b);
        let p2 = a.ty_fun(tv1, p1);
        let p3 = a.ty_fun(tv1, p2);
        let p_ty = a.ty_fun(tv1, p3);
        let q1 = a.ty_fun(tv0, b);
        let q2 = a.ty_fun(tv0, q1);
        let q3 = a.ty_fun(tv0, q2);
        let q_ty = a.ty_fun(tv0, q3);
        let vf = a.mk_fvar(0, f_ty);
        let vp = a.mk_fvar(1, p_ty);
        let vq = a.mk_fvar(2, q_ty);
        let va = a.mk_fvar(3, tv0);
        let vb = a.mk_fvar(4, tv0);
        let vc = a.mk_fvar(5, tv0);
        let vd = a.mk_fvar(6, tv0);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(
            core,
            &mut tp,
            C_KP_LIFT4_OK,
            &[(0, tv0), (1, tv1)],
            &[vf, vp, vq],
        )?;
        let (_, hyp, _) = dest_eq_res(&tp, u.concl, "lift4_elim")?;
        let a_h = tp.assume(hyp);
        let fa = tp.eq_mp(u, a_h);
        let e1 = tp.forall_elim(l, fa, va);
        let e2 = tp.forall_elim(l, e1, vb);
        let e3 = tp.forall_elim(l, e2, vc);
        let e4 = tp.forall_elim(l, e3, vd);
        let _ = tp.disch(l, hyp, e4);
        admit_tp(core, &tp, "kp_lift4_elim")?
    };

    let ctx_hashes = vec![
        spec_ok_lift4,
        lift4_elim,
        b2ns_nil,
        b2ns_cons_b8,
        nib_tab_ok,
        drop_zero,
        drop_suc,
        take_zero,
        take_suc,
        le64_nil,
        le64_cons,
        prov.nat_add_zero,
        prov.nat_add_suc,
        prov.nat_mul_zero,
        prov.nat_mul_suc,
        prov.nat_pow2_zero,
        prov.nat_pow2_suc,
        prov.nat_le_zero,
    ];

    // Compute exact byte-invariant `sig ++ ctx` prefix matching `core/seed/ledger.c::encode_pkg_mem`
    let mut v2_ctx = Vec::with_capacity(ctx_hashes.len());
    for &h in &ctx_hashes {
        let thm = core
            .kernel()
            .get_thm(&h)
            .ok_or_else(|| format!("missing ctx thm {h:?}"))?;
        let v2_t = legacy_term_to_v2(core.kernel().arena(), thm.concl)
            .map_err(|e| format!("legacy_term_to_v2 ctx: {e}"))?;
        v2_ctx.push(v2_t);
    }
    let h_pol = [0xA1u8; POLICY_HASH_LEN];
    let h_con = [0xB2u8; POLICY_HASH_LEN];
    let (s0, s1, s2) = PolicyStateV2::sample_chain(&h_pol, &h_con);
    let mut scratch = HolArena::new();
    let mk_claim = |ar: &mut HolArena, sc: &PolicyStateV2, sn: &PolicyStateV2| -> TermId {
        let hp_t = mk_policy_bytes_lit(ar, &h_pol);
        let hc_t = mk_policy_bytes_lit(ar, &h_con);
        let sc_t = mk_policy_bytes_lit(ar, &sc.encode());
        let sn_t = mk_policy_bytes_lit(ar, &sn.encode());
        let c = ar.mk_const0(C_ACTIVATE_AUTHORIZED);
        let t1 = ar.mk_app(c, hp_t);
        let t2 = ar.mk_app(t1, hc_t);
        let t3 = ar.mk_app(t2, sc_t);
        ar.mk_app(t3, sn_t)
    };
    let cl1_tm = mk_claim(&mut scratch, &s0, &s1);
    let v2_cl1 = legacy_term_to_v2(&scratch, cl1_tm).map_err(|e| format!("v2_cl1: {e}"))?;
    let cl2_tm = mk_claim(&mut scratch, &s1, &s2);
    let v2_cl2 = legacy_term_to_v2(&scratch, cl2_tm).map_err(|e| format!("v2_cl2: {e}"))?;

    fn collect_ty(ty: &V2Type, ctors: &mut std::collections::BTreeSet<u32>) {
        if let V2Type::App(cid, args) = ty {
            if *cid >= 3 {
                ctors.insert(*cid);
            }
            for a in args {
                collect_ty(a, ctors);
            }
        }
    }
    fn collect_tm(
        tm: &V2Term,
        ctors: &mut std::collections::BTreeSet<u32>,
        consts: &mut std::collections::BTreeSet<u32>,
    ) {
        match tm {
            V2Term::BVar(_, ty) | V2Term::FVar(_, ty) => collect_ty(ty, ctors),
            V2Term::Const(cid, targs) => {
                if *cid >= 2 {
                    consts.insert(*cid);
                }
                for t in targs {
                    collect_ty(t, ctors);
                }
            }
            V2Term::App(f, x) => {
                collect_tm(f, ctors, consts);
                collect_tm(x, ctors, consts);
            }
            V2Term::Abs(ty, body) => {
                collect_ty(ty, ctors);
                collect_tm(body, ctors, consts);
            }
        }
    }
    let encode_with_sig = |v2_cl: &V2Term| -> Result<Vec<u8>, String> {
        let mut ctors = std::collections::BTreeSet::new();
        let mut consts = std::collections::BTreeSet::new();
        for c in &v2_ctx {
            collect_tm(c, &mut ctors, &mut consts);
        }
        collect_tm(v2_cl, &mut ctors, &mut consts);
        let kar = core.kernel().arena();
        let mut sig_consts = Vec::with_capacity(consts.len());
        for &cid in &consts {
            let sig = kar
                .const_sig(cid)
                .ok_or_else(|| format!("unknown const 0x{cid:08x} in kernel"))?;
            let v2_ty = legacy_type_to_v2(kar, sig.ty)
                .map_err(|e| format!("legacy_type_to_v2 0x{cid:08x}: {e}"))?;
            collect_ty(&v2_ty, &mut ctors);
            sig_consts.push((cid, sig.ty_arity, v2_ty));
        }
        let mut sig_tycs = Vec::with_capacity(ctors.len());
        for &tid in &ctors {
            let arity = kar
                .type_arity(tid)
                .ok_or_else(|| format!("unknown type ctor 0x{tid:08x} in kernel"))?;
            sig_tycs.push((tid, arity));
        }
        encode_pkg(&sig_tycs, &sig_consts, &v2_ctx, v2_cl)
            .map_err(|e| format!("encode_pkg: {e}"))
    };
    let pkg1 = encode_with_sig(&v2_cl1)?;
    let pkg2 = encode_with_sig(&v2_cl2)?;
    if pkg1.len() <= POLICY_CLAIM_CANON_LEN || pkg2.len() != pkg1.len() {
        return Err(format!(
            "unexpected pkg len: pkg1={} pkg2={}",
            pkg1.len(),
            pkg2.len()
        ));
    }
    let sig_ctx_len = pkg1.len() - POLICY_CLAIM_CANON_LEN;
    if pkg1[..sig_ctx_len] != pkg2[..sig_ctx_len] {
        return Err("sig ++ ctx prefix is NOT invariant across cold_install vs ProvedUpgrade!".into());
    }
    let sig_ctx_bytes = pkg1[..sig_ctx_len].to_vec();

    Ok(KPolicyCtx {
        ctx_hashes,
        sig_ctx_bytes,
        spec_ok_non_vacuity,
        b2ns_inj,
        spec_ok_eq_activate,
        b2ns_nil,
        b2ns_cons_b8,
        nib_tab_ok,
        drop_zero,
        drop_suc,
        take_zero,
        take_suc,
        le64_nil,
        le64_cons,
    })
}

// ============================================================================
// 6. `0x301F_xxxx` Reflected AST & `MEM_SLICE` Definitions + Induction Lemmas
// ============================================================================

pub const C_KP_MEM_SLICE: u32 = 0x301F_0001;
pub const C_KP_HTM_OF_NIB: u32 = 0x301F_0002;
pub const C_KP_HTM_OF_BYTE: u32 = 0x301F_0003;
pub const C_KP_HTM_OF_BYTES: u32 = 0x301F_0004;
pub const C_KP_HTM_OF_NAT: u32 = 0x301F_0005;
pub const C_KP_ENC_BYTES_LIT: u32 = 0x301F_0006;

/// Registers `0x301F_0001..=0x301F_001B` alongside `policy_laws.hol` and `cf_vm` signatures.
pub fn register_k_policy_all_sigs(a: &mut TheoryArena) {
    register_k_policy_compact_sigs(a);
    let nat = ty_nat(a);
    let byte = ty_byte(a);
    let bytes = ty_bytes_v2(a);
    let htm = ty_htm(a);
    let mem_ty = a.ty_fun(nat, byte);
    let ms_ty = {
        let nb = a.ty_fun(nat, bytes);
        let nnb = a.ty_fun(nat, nb);
        a.ty_fun(mem_ty, nnb)
    };
    let nh = a.ty_fun(nat, htm);
    let bh = a.ty_fun(byte, htm);
    let bsh = a.ty_fun(bytes, htm);
    let bb = a.ty_fun(bytes, bytes);
    a.consts.entry(C_KP_MEM_SLICE).or_insert(ConstSig { ty_arity: 0, ty: ms_ty });
    a.consts.entry(C_KP_HTM_OF_NIB).or_insert(ConstSig { ty_arity: 0, ty: nh });
    a.consts.entry(C_KP_HTM_OF_BYTE).or_insert(ConstSig { ty_arity: 0, ty: bh });
    a.consts.entry(C_KP_HTM_OF_BYTES).or_insert(ConstSig { ty_arity: 0, ty: bsh });
    a.consts.entry(C_KP_HTM_OF_NAT).or_insert(ConstSig { ty_arity: 0, ty: nh });
    a.consts.entry(C_KP_ENC_BYTES_LIT).or_insert(ConstSig { ty_arity: 0, ty: bb });
}

pub fn mk_kp_mem_slice(a: &mut HolArena, mem: TermId, addr: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_KP_MEM_SLICE);
    mk_app3(a, c, mem, addr, n)
}

pub fn mk_kp_htm_of_bytes(a: &mut HolArena, bs: TermId) -> TermId {
    let c = a.mk_const0(C_KP_HTM_OF_BYTES);
    a.mk_app(c, bs)
}

pub fn mk_kp_htm_of_nat(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_KP_HTM_OF_NAT);
    a.mk_app(c, n)
}

pub fn mk_kp_enc_bytes_lit(a: &mut HolArena, bs: TermId) -> TermId {
    let c = a.mk_const0(C_KP_ENC_BYTES_LIT);
    a.mk_app(c, bs)
}

/// Admitted `0x07` reflected definitions and structural induction lemmas (`0x301F_0001..=0x301F_0006`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KPolicyReflectDefs {
    pub mem_slice_zero: Hash,
    pub mem_slice_suc: Hash,
    pub mem_slice_len: Hash,
    pub mem_slice_split: Hash,
    pub htm_of_nat_zero: Hash,
    pub htm_of_nat_suc: Hash,
    pub htm_of_bytes_nil: Hash,
    pub htm_of_bytes_cons: Hash,
    pub enc_bytes_lit_nil: Hash,
    pub enc_bytes_lit_cons: Hash,
}

/// Helper: builds `C_HTM_CONST (cf_num cid) NIL` (compact `CfNum` ID encoding? No: `prov_holw_v2`
/// uses `Nat` unary/cf_num interchangeably since `cf_num` is definitionally equal to `Nat`!).
fn mk_htm_const_cf(a: &mut HolArena, cid: u32) -> TermId {
    let hty = ty_hty(a);
    let nil_ty = mk_nil(a, hty);
    let id_tm = crate::num_lemmas::mk_cf_num(a, u64::from(cid));
    mk_htm_const(a, id_tm, nil_ty)
}

/// Admits the 6 conservative `0x301F_xxxx` `DefConst`s and their structural induction lemmas in `0x07`.
pub fn admit_k_policy_reflect_defs(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<KPolicyReflectDefs, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `C_KP_MEM_SLICE`: `\mem addr n. NAT_REC (Nat -> Bytes) (\a. NIL) (\k rec a. CONS (mem a) (rec (S a))) n addr`
    let _ = admit_def(core, C_KP_MEM_SLICE, 0, register_k_policy_all_sigs, |a| {
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let mem_ty = a.ty_fun(nat, byte);
        let nb = a.ty_fun(nat, bytes);
        let vmem = a.mk_fvar(0, mem_ty);
        let vaddr = a.mk_fvar(1, nat);
        let vn = a.mk_fvar(2, nat);
        let va0 = a.mk_fvar(3, nat);
        let nil_b = mk_nil(a, byte);
        let z_fn = mk_lam(a, 3, nat, nil_b);
        let vk = a.mk_fvar(4, nat);
        let vrec = a.mk_fvar(5, nb);
        let va = a.mk_fvar(6, nat);
        let mem_a = a.mk_app(vmem, va);
        let sa = mk_nat_suc(a, va);
        let rec_sa = a.mk_app(vrec, sa);
        let cons_t = mk_cons(a, byte, mem_a, rec_sa);
        let s_fn = mk_lam_many(a, &[(4, nat), (5, nb), (6, nat)], cons_t);
        let _ = (va0, vk);
        let rec_n = mk_nat_rec(a, nb, z_fn, s_fn, vn);
        let body = a.mk_app(rec_n, vaddr);
        mk_lam_many(a, &[(0, mem_ty), (1, nat), (2, nat)], body)
    })?;

    // 2. `C_KP_HTM_OF_NIB`: `\n. COND (n=0) (HTM_CONST 0x30110020 NIL) ...`
    let _ = admit_def(core, C_KP_HTM_OF_NIB, 0, register_k_policy_all_sigs, |a| {
        let nat = ty_nat(a);
        let htm = ty_htm(a);
        let vn = a.mk_fvar(0, nat);
        let mut acc = mk_htm_const_cf(a, C_NIB_BASE + 15);
        for k in (0..15u32).rev() {
            let kn = mk_nat_lit(a, k);
            let eq = a.mk_eq_typed(nat, vn, kn);
            let ck = mk_htm_const_cf(a, C_NIB_BASE + k);
            acc = mk_c_cond(a, htm, eq, ck, acc);
        }
        mk_lam(a, 0, nat, acc)
    })?;

    // 3. `C_KP_HTM_OF_BYTE`: `\b. HTM_APP (HTM_APP (HTM_CONST C_B8 NIL) (HTM_OF_NIB (BYTE_TO_NAT b % 16))) (HTM_OF_NIB (BYTE_TO_NAT b / 16))`
    let _ = admit_def(core, C_KP_HTM_OF_BYTE, 0, register_k_policy_all_sigs, |a| {
        let byte = ty_byte(a);
        let vb = a.mk_fvar(0, byte);
        let bn = mk_byte_to_nat(a, vb);
        let n16 = crate::num_lemmas::mk_cf_num(a, 16);
        let lo = mk_nat_mod(a, bn, n16);
        let hi = mk_nat_div(a, bn, n16);
        let hon = a.mk_const0(C_KP_HTM_OF_NIB);
        let h_lo = a.mk_app(hon, lo);
        let h_hi = a.mk_app(hon, hi);
        let c_b8 = mk_htm_const_cf(a, 0x3012_0002);
        let a1 = mk_htm_app(a, c_b8, h_lo);
        let body = mk_htm_app(a, a1, h_hi);
        mk_lam(a, 0, byte, body)
    })?;

    // 4. `C_KP_HTM_OF_BYTES`: `\bs. LIST_FOLD Byte HTm (HTM_CONST C_BNIL NIL) (\b rec. HTM_APP (HTM_APP (HTM_CONST C_BCONS NIL) (HTM_OF_BYTE b)) rec) bs`
    let _ = admit_def(core, C_KP_HTM_OF_BYTES, 0, register_k_policy_all_sigs, |a| {
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let htm = ty_htm(a);
        let vbs = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, byte);
        let vrec = a.mk_fvar(2, htm);
        let base = mk_htm_const_cf(a, C_BNIL);
        let c_bc = mk_htm_const_cf(a, C_BCONS);
        let hob = a.mk_const0(C_KP_HTM_OF_BYTE);
        let hb = a.mk_app(hob, vb);
        let a1 = mk_htm_app(a, c_bc, hb);
        let a2 = mk_htm_app(a, a1, vrec);
        let step = mk_lam_many(a, &[(1, byte), (2, htm)], a2);
        let body = mk_list_fold(a, byte, htm, base, step, vbs);
        mk_lam(a, 0, bytes, body)
    })?;

    // 5. `C_KP_HTM_OF_NAT`: `\n. NAT_REC HTm (HTM_CONST 0x30000107 NIL) (\k rec. HTM_APP (HTM_CONST 0x30000108 NIL) rec) n`
    let _ = admit_def(core, C_KP_HTM_OF_NAT, 0, register_k_policy_all_sigs, |a| {
        let nat = ty_nat(a);
        let htm = ty_htm(a);
        let vn = a.mk_fvar(0, nat);
        let vrec = a.mk_fvar(2, htm);
        let base = mk_htm_const_cf(a, 0x3000_0107);
        let c_suc = mk_htm_const_cf(a, 0x3000_0108);
        let app_s = mk_htm_app(a, c_suc, vrec);
        let step = mk_lam_many(a, &[(1, nat), (2, htm)], app_s);
        let body = mk_nat_rec(a, htm, base, step, vn);
        mk_lam(a, 0, nat, body)
    })?;

    // 6. `C_KP_ENC_BYTES_LIT`: `\bs. LIST_FOLD Byte Bytes bnil_7 (\b rec. APPEND (enc_byte_32 b) rec) bs`
    let _ = admit_def(core, C_KP_ENC_BYTES_LIT, 0, register_k_policy_all_sigs, |a| {
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let vbs = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, byte);
        let vrec = a.mk_fvar(2, bytes);
        let bnil_7 = crate::hoare::mk_bytes_lit(a, &[0x12, 0x00, 0x00, 0x12, 0x30, 0x00, 0x00]);
        let bn = mk_byte_to_nat(a, vb);
        let n16 = crate::num_lemmas::mk_cf_num(a, 16);
        let n32 = crate::num_lemmas::mk_cf_num(a, 0x20);
        let lo_mod = mk_nat_mod(a, bn, n16);
        let lo_add = mk_nat_add(a, n32, lo_mod);
        let lo_b = mk_nat_to_byte(a, lo_add);
        let hi_div = mk_nat_div(a, bn, n16);
        let hi_add = mk_nat_add(a, n32, hi_div);
        let hi_b = mk_nat_to_byte(a, hi_add);
        // 32 bytes: [18B prefix, 0x12, lo_b, 0x00, 0x11, 0x30, 0x00, 0x00, 0x12, hi_b, 0x00, 0x11, 0x30, 0x00, 0x00]
        let mut tail = vrec;
        for &bv in [0x00u8, 0x11, 0x30, 0x00, 0x00].iter().rev() {
            let bl = mk_byte_lit(a, bv);
            tail = mk_cons(a, byte, bl, tail);
        }
        tail = mk_cons(a, byte, hi_b, tail);
        let b12 = mk_byte_lit(a, 0x12);
        tail = mk_cons(a, byte, b12, tail);
        for &bv in [0x00u8, 0x11, 0x30, 0x00, 0x00].iter().rev() {
            let bl = mk_byte_lit(a, bv);
            tail = mk_cons(a, byte, bl, tail);
        }
        tail = mk_cons(a, byte, lo_b, tail);
        for &bv in [
            0x13u8, 0x13, 0x12, 0x01, 0x00, 0x12, 0x30, 0x00, 0x00, 0x13, 0x13, 0x12, 0x02, 0x00,
            0x12, 0x30, 0x00, 0x00, 0x12,
        ]
        .iter()
        .rev()
        {
            let bl = mk_byte_lit(a, bv);
            tail = mk_cons(a, byte, bl, tail);
        }
        let step = mk_lam_many(a, &[(1, byte), (2, bytes)], tail);
        let body = mk_list_fold(a, byte, bytes, bnil_7, step, vbs);
        mk_lam(a, 0, bytes, body)
    })?;

    // Lemmas:
    // `mem_slice_zero`: `⊢ C_KP_MEM_SLICE mem addr 0 = NIL`
    let mem_slice_zero = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let nb = a.ty_fun(nat, bytes);
        let vmem = a.mk_fvar(0, mem_ty);
        let vaddr = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_KP_MEM_SLICE, &[], &[vmem, vaddr, nz])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "msz rhs")?;
        let (rec_tm, _) = dest_app_res(&tp, u_rhs, "msz app")?;
        let (r1, _) = dest_app_res(&tp, rec_tm, "msz r1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "msz r2")?;
        let (_, z_fn) = dest_app_res(&tp, r2, "msz r3")?;
        let rz_r = ref_core(core, &mut tp, prov.nat_rec_zero)?;
        let rz_t = tp.inst_type(rz_r, vec![(0, nb)]);
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(nb, nb);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let rz_i = tp.inst_term(rz_t, vec![(0, nb, z_fn), (1, s_ty, s_fn)]);
        let r_addr = tp.refl(vaddr);
        let ap = tp.mk_comb(rz_i, r_addr);
        let bt = tp.beta(z_fn, vaddr);
        let _ = tp.trans_chain(&[u, ap, bt]);
        admit_tp(core, &tp, "kp_mem_slice_zero")?
    };

    // `mem_slice_suc`: `⊢ C_KP_MEM_SLICE mem addr (S n) = CONS (mem addr) (C_KP_MEM_SLICE mem (S addr) n)`
    let mem_slice_suc = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let nb = a.ty_fun(nat, bytes);
        let vmem = a.mk_fvar(0, mem_ty);
        let vaddr = a.mk_fvar(1, nat);
        let vn = a.mk_fvar(2, nat);
        let sn = mk_nat_suc(&mut a, vn);
        let saddr = mk_nat_suc(&mut a, vaddr);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_KP_MEM_SLICE, &[], &[vmem, vaddr, sn])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_MEM_SLICE, &[], &[vmem, saddr, vn])?;
        let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "mss rhs")?;
        let (rec_tm, _) = dest_app_res(&tp, u1_rhs, "mss app")?;
        let (r1, _) = dest_app_res(&tp, rec_tm, "mss r1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "mss r2")?;
        let (_, z_fn) = dest_app_res(&tp, r2, "mss r3")?;
        let rs_r = ref_core(core, &mut tp, prov.nat_rec_suc)?;
        let rs_t = tp.inst_type(rs_r, vec![(0, nb)]);
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(nb, nb);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let rs_i = tp.inst_term(rs_t, vec![(0, nb, z_fn), (1, s_ty, s_fn), (2, nat, vn)]);
        let r_addr = tp.refl(vaddr);
        let ap = tp.mk_comb(rs_i, r_addr);
        let rec_n = mk_nat_rec(tp.arena_mut(), nb, z_fn, s_fn, vn);
        let bt = tp.beta_n(s_fn, &[vn, rec_n, vaddr]);
        let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);
        let mem_a = tp.arena_mut().mk_app(vmem, vaddr);
        let r_ma = tp.refl(mem_a);
        let u2_s = tp.sym(u2);
        let rw_tail = tp.app2_eq(cons_c, r_ma, u2_s);
        let _ = tp.trans_chain(&[u1, ap, bt, rw_tail]);
        admit_tp(core, &tp, "kp_mem_slice_suc")?
    };

    // `mem_slice_len`: `⊢ LIST_LEN (C_KP_MEM_SLICE mem addr n) = n`
    let mem_slice_len = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vaddr = a.mk_fvar(1, nat);
        let vn = a.mk_fvar(2, nat);
        let body_a = {
            let ms = mk_kp_mem_slice(&mut a, vmem, vaddr, vn);
            let len = mk_list_len(&mut a, byte, ms);
            let eq = a.mk_eq_typed(nat, len, vn);
            mk_c_forall(&mut a, 1, nat, eq)
        };
        let pred = mk_lam(&mut a, 2, nat, body_a);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let msz = ref_core(core, &mut tp, mem_slice_zero)?;
        let mss = ref_core(core, &mut tp, mem_slice_suc)?;
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        let p0 = {
            let e1 = tp.inst_term(msz, vec![(0, mem_ty, vmem), (1, nat, vaddr)]);
            let e2 = tp.app_eq(len_c, e1);
            let e = tp.trans(e2, ln_nil);
            let fa = tp.forall_intro(l, 1, nat, e);
            let bt = tp.beta(pred, nz);
            tp.eq_mp_rev(bt, fa)
        };
        let ps = {
            let vk = tp.arena_mut().mk_fvar(10, nat);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let ih_app = tp.arena_mut().mk_app(pred, vk);
            let a_ih = tp.assume(ih_app);
            let bt_k = tp.beta(pred, vk);
            let ih = tp.eq_mp(bt_k, a_ih);
            let saddr = mk_nat_suc(tp.arena_mut(), vaddr);
            let ih_sa = tp.forall_elim(l, ih, saddr);
            let e1 = tp.inst_term(mss, vec![(0, mem_ty, vmem), (1, nat, vaddr), (2, nat, vk)]);
            let e2 = tp.app_eq(len_c, e1);
            let mem_a = tp.arena_mut().mk_app(vmem, vaddr);
            let tail = mk_kp_mem_slice(tp.arena_mut(), vmem, saddr, vk);
            let bytes = ty_bytes_v2(tp.arena_mut());
            let lc = tp.inst_term(ln_cons, vec![(0, byte, mem_a), (1, bytes, tail)]);
            let s_ih = tp.app_eq(suc_c, ih_sa);
            let e = tp.trans_chain(&[e2, lc, s_ih]);
            let fa = tp.forall_intro(l, 1, nat, e);
            let bt_s = tp.beta(pred, sk);
            let res = tp.eq_mp_rev(bt_s, fa);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 10, nat, d)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let fa_a = tp.forall_elim(l, all_n, vn);
        let _ = tp.forall_elim(l, fa_a, vaddr);
        admit_tp(core, &tp, "kp_mem_slice_len")?
    };

    // `mem_slice_split`: `⊢ C_KP_MEM_SLICE mem addr (a + b) = APPEND (C_KP_MEM_SLICE mem addr a) (C_KP_MEM_SLICE mem (addr + a) b)`
    let mem_slice_split = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vaddr = a.mk_fvar(1, nat);
        let va = a.mk_fvar(2, nat);
        let vb = a.mk_fvar(3, nat);
        let body_a = {
            let ab = mk_nat_add(&mut a, va, vb);
            let lhs = mk_kp_mem_slice(&mut a, vmem, vaddr, ab);
            let p1 = mk_kp_mem_slice(&mut a, vmem, vaddr, va);
            let addr_a = mk_nat_add(&mut a, vaddr, va);
            let p2 = mk_kp_mem_slice(&mut a, vmem, addr_a, vb);
            let rhs = mk_append(&mut a, byte, p1, p2);
            let bytes_ty = ty_bytes_v2(&mut a);
            let eq = a.mk_eq_typed(bytes_ty, lhs, rhs);
            mk_c_forall(&mut a, 1, nat, eq)
        };
        let pred = mk_lam(&mut a, 2, nat, body_a);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let msz = ref_core(core, &mut tp, mem_slice_zero)?;
        let mss = ref_core(core, &mut tp, mem_slice_suc)?;
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let asuc = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let ms_c = tp.arena_mut().mk_const0(C_KP_MEM_SLICE);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);

        let p0 = {
            let az_b = tp.inst_term(az, vec![(0, nat, vb)]);
            let r_m = tp.refl(vmem);
            let r_a = tp.refl(vaddr);
            let e_lhs = tp.app_many_eq(ms_c, &[r_m, r_a, az_b]);
            let ms_a0 = tp.inst_term(msz, vec![(0, mem_ty, vmem), (1, nat, vaddr)]);
            let ac_a0 = tp.inst_term(ac, vec![(0, nat, vaddr), (1, nat, nz)]);
            let az_a = tp.inst_term(az, vec![(0, nat, vaddr)]);
            let eq_a0 = tp.trans(ac_a0, az_a);
            let r_b = tp.refl(vb);
            let e_p2 = tp.app_many_eq(ms_c, &[r_m, eq_a0, r_b]);
            let e_rhs1 = tp.app2_eq(app_c, ms_a0, e_p2);
            let ms_ab = mk_kp_mem_slice(tp.arena_mut(), vmem, vaddr, vb);
            let anil = append_nil_step(&mut tp, nl, byte, ms_ab);
            let e_rhs = tp.trans(e_rhs1, anil);
            let e_rhs_s = tp.sym(e_rhs);
            let e = tp.trans(e_lhs, e_rhs_s);
            let fa = tp.forall_intro(l, 1, nat, e);
            let bt = tp.beta(pred, nz);
            tp.eq_mp_rev(bt, fa)
        };
        let ps = {
            let vk = tp.arena_mut().mk_fvar(10, nat);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let ih_app = tp.arena_mut().mk_app(pred, vk);
            let a_ih = tp.assume(ih_app);
            let bt_k = tp.beta(pred, vk);
            let ih = tp.eq_mp(bt_k, a_ih);
            let saddr = mk_nat_suc(tp.arena_mut(), vaddr);
            let ih_sa = tp.forall_elim(l, ih, saddr);

            let as_kb = tp.inst_term(asuc, vec![(0, nat, vk), (1, nat, vb)]);
            let r_m = tp.refl(vmem);
            let r_a = tp.refl(vaddr);
            let e1 = tp.app_many_eq(ms_c, &[r_m, r_a, as_kb]);
            let kb = mk_nat_add(tp.arena_mut(), vk, vb);
            let e2 = tp.inst_term(mss, vec![(0, mem_ty, vmem), (1, nat, vaddr), (2, nat, kb)]);
            let mem_a = tp.arena_mut().mk_app(vmem, vaddr);
            let r_ma = tp.refl(mem_a);
            let e3 = tp.app2_eq(cons_c, r_ma, ih_sa);

            // `S addr + k = addr + S k`
            let as_ak = tp.inst_term(asuc, vec![(0, nat, vaddr), (1, nat, vk)]);
            let ac1 = tp.inst_term(ac, vec![(0, nat, vaddr), (1, nat, sk)]);
            let as_ka = tp.inst_term(asuc, vec![(0, nat, vk), (1, nat, vaddr)]);
            let ac2 = tp.inst_term(ac, vec![(0, nat, vk), (1, nat, vaddr)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let s_ac2 = tp.app_eq(suc_c, ac2);
            let eq_ask = tp.trans_chain(&[ac1, as_ka, s_ac2]);
            let eq_ask_s = tp.sym(eq_ask);
            let eq_shift = tp.trans(as_ak, eq_ask_s);

            let r_b = tp.refl(vb);
            let e_p2 = tp.app_many_eq(ms_c, &[r_m, eq_shift, r_b]);
            let p1_sa = mk_kp_mem_slice(tp.arena_mut(), vmem, saddr, vk);
            let r_p1sa = tp.refl(p1_sa);
            let e_app = tp.app2_eq(app_c, r_p1sa, e_p2);
            let e4 = tp.app2_eq(cons_c, r_ma, e_app);

            let addr_sk = mk_nat_add(tp.arena_mut(), vaddr, sk);
            let p2_end = mk_kp_mem_slice(tp.arena_mut(), vmem, addr_sk, vb);
            let acons = append_cons_step(&mut tp, nl, byte, mem_a, p1_sa, p2_end);
            let acons_s = tp.sym(acons);
            let ms_ask = tp.inst_term(mss, vec![(0, mem_ty, vmem), (1, nat, vaddr), (2, nat, vk)]);
            let ms_ask_s = tp.sym(ms_ask);
            let r_p2end = tp.refl(p2_end);
            let e5 = tp.app2_eq(app_c, ms_ask_s, r_p2end);
            let e = tp.trans_chain(&[e1, e2, e3, e4, acons_s, e5]);
            let fa = tp.forall_intro(l, 1, nat, e);
            let bt_s = tp.beta(pred, sk);
            let res = tp.eq_mp_rev(bt_s, fa);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 10, nat, d)
        };
        let all_a = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let fa_a = tp.forall_elim(l, all_a, va);
        let _ = tp.forall_elim(l, fa_a, vaddr);
        admit_tp(core, &tp, "kp_mem_slice_split")?
    };

    // `htm_of_nat_zero` & `htm_of_nat_suc`
    let htm_of_nat_zero = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let htm = ty_htm(&mut a);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_KP_HTM_OF_NAT, &[], &[nz])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "honz")?;
        let (r1, _) = dest_app_res(&tp, u_rhs, "honz1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "honz2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "honz3")?;
        let rz_r = ref_core(core, &mut tp, prov.nat_rec_zero)?;
        let rz_t = tp.inst_type(rz_r, vec![(0, htm)]);
        let s_ty = {
            let hh = tp.arena_mut().ty_fun(htm, htm);
            tp.arena_mut().ty_fun(nat, hh)
        };
        let rz_i = tp.inst_term(rz_t, vec![(0, htm, z_tm), (1, s_ty, s_fn)]);
        let _ = tp.trans(u, rz_i);
        admit_tp(core, &tp, "kp_htm_of_nat_zero")?
    };

    let htm_of_nat_suc = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let htm = ty_htm(&mut a);
        let vn = a.mk_fvar(0, nat);
        let sn = mk_nat_suc(&mut a, vn);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_KP_HTM_OF_NAT, &[], &[sn])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_HTM_OF_NAT, &[], &[vn])?;
        let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "hons")?;
        let (r1, _) = dest_app_res(&tp, u1_rhs, "hons1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "hons2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "hons3")?;
        let rs_r = ref_core(core, &mut tp, prov.nat_rec_suc)?;
        let rs_t = tp.inst_type(rs_r, vec![(0, htm)]);
        let s_ty = {
            let hh = tp.arena_mut().ty_fun(htm, htm);
            tp.arena_mut().ty_fun(nat, hh)
        };
        let rs_i = tp.inst_term(rs_t, vec![(0, htm, z_tm), (1, s_ty, s_fn), (2, nat, vn)]);
        let rec_n = mk_nat_rec(tp.arena_mut(), htm, z_tm, s_fn, vn);
        let bt = tp.beta_n(s_fn, &[vn, rec_n]);
        let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "hons bt")?;
        let (app_f, _) = dest_app_res(&tp, bt_rhs, "hons appf")?;
        let u2_s = tp.sym(u2);
        let rw = tp.app_eq(app_f, u2_s);
        let _ = tp.trans_chain(&[u1, rs_i, bt, rw]);
        admit_tp(core, &tp, "kp_htm_of_nat_suc")?
    };

    // `htm_of_bytes_nil` & `htm_of_bytes_cons`
    let htm_of_bytes_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let htm = ty_htm(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_KP_HTM_OF_BYTES, &[], &[nil_b])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "hobn")?;
        let (r1, _) = dest_app_res(&tp, u_rhs, "hobn1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "hobn2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "hobn3")?;
        let fnil = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, byte), (1, htm)])
        };
        let s_ty = {
            let hh = tp.arena_mut().ty_fun(htm, htm);
            tp.arena_mut().ty_fun(byte, hh)
        };
        let fi = tp.inst_term(fnil, vec![(0, htm, z_tm), (1, s_ty, s_fn)]);
        let _ = tp.trans(u, fi);
        admit_tp(core, &tp, "kp_htm_of_bytes_nil")?
    };

    let htm_of_bytes_cons = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let htm = ty_htm(&mut a);
        let vb = a.mk_fvar(0, byte);
        let vt = a.mk_fvar(1, bytes);
        let c_bt = mk_cons(&mut a, byte, vb, vt);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_KP_HTM_OF_BYTES, &[], &[c_bt])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_HTM_OF_BYTES, &[], &[vt])?;
        let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "hobc")?;
        let (r1, _) = dest_app_res(&tp, u1_rhs, "hobc1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "hobc2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "hobc3")?;
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, byte), (1, htm)])
        };
        let s_ty = {
            let hh = tp.arena_mut().ty_fun(htm, htm);
            tp.arena_mut().ty_fun(byte, hh)
        };
        let fi = tp.inst_term(fcons, vec![(0, htm, z_tm), (1, s_ty, s_fn), (2, byte, vb), (3, bytes, vt)]);
        let fold_t = mk_list_fold(tp.arena_mut(), byte, htm, z_tm, s_fn, vt);
        let bt = tp.beta_n(s_fn, &[vb, fold_t]);
        let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "hobc bt")?;
        let (app_f, _) = dest_app_res(&tp, bt_rhs, "hobc appf")?;
        let u2_s = tp.sym(u2);
        let rw = tp.app_eq(app_f, u2_s);
        let _ = tp.trans_chain(&[u1, fi, bt, rw]);
        admit_tp(core, &tp, "kp_htm_of_bytes_cons")?
    };

    // `enc_bytes_lit_nil` & `enc_bytes_lit_cons`
    let enc_bytes_lit_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_KP_ENC_BYTES_LIT, &[], &[nil_b])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "ebln")?;
        let (r1, _) = dest_app_res(&tp, u_rhs, "ebln1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "ebln2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "ebln3")?;
        let fnil = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, byte), (1, bytes)])
        };
        let s_ty = {
            let bb = tp.arena_mut().ty_fun(bytes, bytes);
            tp.arena_mut().ty_fun(byte, bb)
        };
        let fi = tp.inst_term(fnil, vec![(0, bytes, z_tm), (1, s_ty, s_fn)]);
        let _ = tp.trans(u, fi);
        admit_tp(core, &tp, "kp_enc_bytes_lit_nil")?
    };

    let enc_bytes_lit_cons = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vb = a.mk_fvar(0, byte);
        let vt = a.mk_fvar(1, bytes);
        let c_bt = mk_cons(&mut a, byte, vb, vt);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_KP_ENC_BYTES_LIT, &[], &[c_bt])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_ENC_BYTES_LIT, &[], &[vt])?;
        let (_, _, u1_rhs) = dest_eq_res(&tp, u1.concl, "eblc")?;
        let (r1, _) = dest_app_res(&tp, u1_rhs, "eblc1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "eblc2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "eblc3")?;
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, byte), (1, bytes)])
        };
        let s_ty = {
            let bb = tp.arena_mut().ty_fun(bytes, bytes);
            tp.arena_mut().ty_fun(byte, bb)
        };
        let fi = tp.inst_term(fcons, vec![(0, bytes, z_tm), (1, s_ty, s_fn), (2, byte, vb), (3, bytes, vt)]);
        let fold_t = mk_list_fold(tp.arena_mut(), byte, bytes, z_tm, s_fn, vt);
        let bt = tp.beta_n(s_fn, &[vb, fold_t]);
        let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "eblc bt")?;
        let u2_s = tp.sym(u2);
        let rw = crate::proof_helpers::rewrite_subterms(&mut tp, bt_rhs, &[(fold_t, u2_s)])?;
        let _ = tp.trans_chain(&[u1, fi, bt, rw]);
        admit_tp(core, &tp, "kp_enc_bytes_lit_cons")?
    };

    Ok(KPolicyReflectDefs {
        mem_slice_zero,
        mem_slice_suc,
        mem_slice_len,
        mem_slice_split,
        htm_of_nat_zero,
        htm_of_nat_suc,
        htm_of_bytes_nil,
        htm_of_bytes_cons,
        enc_bytes_lit_nil,
        enc_bytes_lit_cons,
    })
}

// ============================================================================
// 7. `0x07` Bridge Lemmas: `C_KP_B2NS` <-> `C_POL_BLEN` / `C_POL_BAPP` / `C_KP_DROP` / `C_KP_TAKE`
// ============================================================================

/// Admitted `0x07` bridge lemmas connecting `C_KP_B2NS`/`C_KP_DROP`/`C_KP_TAKE`
/// to the real `specs/policy/policy_laws.hol` byte-list primitives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KPolicyBridgeLemmas {
    /// `⊢ C_LIST_LEN (C_KP_B2NS bs) = C_POL_BLEN bs`
    pub b2ns_len: Hash,
    /// `⊢ C_KP_B2NS (C_POL_BAPP a b) = C_APPEND (C_KP_B2NS a) (C_KP_B2NS b)`
    pub b2ns_append: Hash,
    /// `⊢ C_KP_DROP ['0] (C_APPEND a b) (C_LIST_LEN a) = b`
    pub drop_append_exact: Hash,
    /// `⊢ C_KP_TAKE ['0] (C_APPEND a b) (C_LIST_LEN a) = a`
    pub take_append_exact: Hash,
}

/// Admits the `0x07` bridge lemmas in `core`.
pub fn admit_k_policy_bridge_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
    kctx: &KPolicyCtx,
) -> Result<KPolicyBridgeLemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // Helper: `⊢ C_KP_B2NS (CONS b bs) = CONS (C_BYTE_TO_NAT b) (C_KP_B2NS bs)`
    let b2ns_cons_raw = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let vb = a.mk_fvar(0, byte);
        let vbs = a.mk_fvar(1, bytes);
        let c_b = mk_cons(&mut a, byte, vb, vbs);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[c_b])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[vbs])?;
        let (_, _, ur) = dest_eq_res(&tp, u1.concl, "b2cr")?;
        let (r1, _) = dest_app_res(&tp, ur, "b2cr1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "b2cr2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "b2cr3")?;
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, byte), (1, lnat)])
        };
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(lnat, lnat);
            tp.arena_mut().ty_fun(byte, t1)
        };
        let fi = tp.inst_term(fcons, vec![(0, lnat, z_tm), (1, s_ty, s_fn), (2, byte, vb), (3, bytes, vbs)]);
        let fold_t = mk_list_fold(tp.arena_mut(), byte, lnat, z_tm, s_fn, vbs);
        let bt = tp.beta_n(s_fn, &[vb, fold_t]);
        let (_, _, br) = dest_eq_res(&tp, bt.concl, "b2cr bt")?;
        let (af, _) = dest_app_res(&tp, br, "b2cr af")?;
        let u2_s = tp.sym(u2);
        let rw = tp.app_eq(af, u2_s);
        let _ = tp.trans_chain(&[u1, fi, bt, rw]);
        admit_tp(core, &tp, "kp_b2ns_cons_raw")?
    };

    // Helper: `⊢ C_KP_B2NS NIL = NIL`
    let b2ns_nil_raw = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let bn = ref_core(core, &mut tp, kctx.b2ns_nil)?;
        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
        let c_b2ns = tp.arena_mut().mk_const0(C_KP_B2NS);
        let rw = tp.app_eq(c_b2ns, u_bnil);
        let rw_s = tp.sym(rw);
        let _ = tp.trans(rw_s, bn);
        let _ = byte;
        admit_tp(core, &tp, "kp_b2ns_nil_raw")?
    };

    // 1. `b2ns_len`: `⊢ C_LIST_LEN (C_KP_B2NS bs) = C_POL_BLEN bs`
    let b2ns_len = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let vbs = a.mk_fvar(0, bytes);
        let c_b2ns = a.mk_const0(C_KP_B2NS);
        let c_blen = a.mk_const0(C_POL_BLEN);
        let pred = {
            let ns = a.mk_app(c_b2ns, vbs);
            let lhs = mk_list_len(&mut a, nat, ns);
            let rhs = a.mk_app(c_blen, vbs);
            let eq = a.mk_eq_typed(nat, lhs, rhs);
            mk_lam(&mut a, 0, bytes, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let b2n_nil = ref_core(core, &mut tp, b2ns_nil_raw)?;
        let b2n_cons = ref_core(core, &mut tp, b2ns_cons_raw)?;
        let len_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, nat)])
        };
        let len_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, nat)])
        };
        let pbl_nil = ref_core(core, &mut tp, lemmas.pol_blen_nil)?;
        let pbl_cons = ref_core(core, &mut tp, lemmas.pol_blen_cons)?;
        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
        let pbl_nil_raw = {
            let rw = tp.app_eq(c_blen, u_bnil);
            let rw_s = tp.sym(rw);
            tp.trans(rw_s, pbl_nil)
        };
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![nat]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        let p_nil = {
            let e1 = tp.app_eq(len_c, b2n_nil);
            let pbl_s = tp.sym(pbl_nil_raw);
            let eq = tp.trans_chain(&[e1, len_nil, pbl_s]);
            let bt = tp.beta(pred, nil_b);
            tp.eq_mp_rev(bt, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);
            let bc = tp.inst_term(b2n_cons, vec![(0, byte, vh), (1, bytes, vt)]);
            let e1 = tp.app_eq(len_c, bc);
            let bn_h = mk_byte_to_nat(tp.arena_mut(), vh);
            let b2_t = tp.arena_mut().mk_app(c_b2ns, vt);
            let lc = tp.inst_term(len_cons, vec![(0, nat, bn_h), (1, lnat, b2_t)]);
            let s_ih = tp.app_eq(suc_c, ih);
            let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let pbc_i = tp.inst_term(pbl_cons, vec![(2, byte, vh), (0, bytes, vt)]);
            let rw_bc = tp.app_eq(c_blen, u_bc);
            let rw_bc_s = tp.sym(rw_bc);
            let pbc_raw = tp.trans(rw_bc_s, pbc_i);
            let pbc_s = tp.sym(pbc_raw);
            let eq = tp.trans_chain(&[e1, lc, s_ih, pbc_s]);
            let bt_c = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_c, eq);
            let d = tp.disch(l, ih_app, res);
            let fa2 = tp.forall_intro(l, 11, bytes, d);
            tp.forall_intro(l, 10, byte, fa2)
        };
        let all = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, vbs);
        admit_tp(core, &tp, "kp_b2ns_len")?
    };

    // 2. `b2ns_append`: `⊢ C_KP_B2NS (C_POL_BAPP a b) = C_APPEND (C_KP_B2NS a) (C_KP_B2NS b)`
    let b2ns_append = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let va = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, bytes);
        let c_b2ns = a.mk_const0(C_KP_B2NS);
        let c_bapp = a.mk_const0(C_POL_BAPP);
        let pred = {
            let ab = mk_app2(&mut a, c_bapp, va, vb);
            let lhs = a.mk_app(c_b2ns, ab);
            let na = a.mk_app(c_b2ns, va);
            let nb = a.mk_app(c_b2ns, vb);
            let rhs = mk_append(&mut a, nat, na, nb);
            let lnat = ty_list(&mut a, nat);
            let eq = a.mk_eq_typed(lnat, lhs, rhs);
            mk_lam(&mut a, 0, bytes, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let b2n_nil = ref_core(core, &mut tp, b2ns_nil_raw)?;
        let b2n_cons = ref_core(core, &mut tp, b2ns_cons_raw)?;
        let pba_nil = ref_core(core, &mut tp, lemmas.pol_bapp_nil)?;
        let pba_cons = ref_core(core, &mut tp, lemmas.pol_bapp_cons)?;
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![nat]);
        let cons_n = tp.arena_mut().mk_const(C_CONS, vec![nat]);

        let p_nil = {
            let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
            let r_b = tp.refl(vb);
            let rw_bn = tp.app2_eq(c_bapp, u_bnil, r_b);
            let rw_bn_s = tp.sym(rw_bn);
            let pba_i = tp.inst_term(pba_nil, vec![(1, bytes, vb)]);
            let bapp_eq = tp.trans(rw_bn_s, pba_i);
            let e_lhs = tp.app_eq(c_b2ns, bapp_eq);
            let nb = tp.arena_mut().mk_app(c_b2ns, vb);
            let r_nb = tp.refl(nb);
            let e_rhs1 = tp.app2_eq(app_c, b2n_nil, r_nb);
            let anil = append_nil_step(&mut tp, nl, nat, nb);
            let e_rhs = tp.trans(e_rhs1, anil);
            let e_rhs_s = tp.sym(e_rhs);
            let eq = tp.trans(e_lhs, e_rhs_s);
            let bt = tp.beta(pred, nil_b);
            tp.eq_mp_rev(bt, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);

            let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let r_b = tp.refl(vb);
            let rw_bc = tp.app2_eq(c_bapp, u_bc, r_b);
            let rw_bc_s = tp.sym(rw_bc);
            let pba_i = tp.inst_term(pba_cons, vec![(2, byte, vh), (0, bytes, vt), (1, bytes, vb)]);
            let bt_b = mk_app2(tp.arena_mut(), c_bapp, vt, vb);
            let u_bc2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, bt_b])?;
            let bapp_eq = tp.trans_chain(&[rw_bc_s, pba_i, u_bc2]);
            let e1 = tp.app_eq(c_b2ns, bapp_eq);
            let e2 = tp.inst_term(b2n_cons, vec![(0, byte, vh), (1, bytes, bt_b)]);
            let bn_h = mk_byte_to_nat(tp.arena_mut(), vh);
            let r_bnh = tp.refl(bn_h);
            let e3 = tp.app2_eq(cons_n, r_bnh, ih);
            let nt = tp.arena_mut().mk_app(c_b2ns, vt);
            let nb = tp.arena_mut().mk_app(c_b2ns, vb);
            let acons = append_cons_step(&mut tp, nl, nat, bn_h, nt, nb);
            let acons_s = tp.sym(acons);
            let b2c = tp.inst_term(b2n_cons, vec![(0, byte, vh), (1, bytes, vt)]);
            let b2c_s = tp.sym(b2c);
            let r_nb = tp.refl(nb);
            let e4 = tp.app2_eq(app_c, b2c_s, r_nb);
            let eq = tp.trans_chain(&[e1, e2, e3, acons_s, e4]);
            let bt_c = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_c, eq);
            let d = tp.disch(l, ih_app, res);
            let fa2 = tp.forall_intro(l, 11, bytes, d);
            tp.forall_intro(l, 10, byte, fa2)
        };
        let all = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, va);
        admit_tp(core, &tp, "kp_b2ns_append")?
    };

    // 3. `drop_append_exact`: `⊢ C_KP_DROP ['0] (C_APPEND a b) (C_LIST_LEN a) = b`
    let drop_append_exact = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(&mut a, tv0);
        let va = a.mk_fvar(0, ltv0);
        let vb = a.mk_fvar(1, ltv0);
        let c_dr = a.mk_const(C_KP_DROP, vec![tv0]);
        let pred = {
            let ab = mk_append(&mut a, tv0, va, vb);
            let la = mk_list_len(&mut a, tv0, va);
            let lhs = mk_app2(&mut a, c_dr, ab, la);
            let eq = a.mk_eq_typed(ltv0, lhs, vb);
            mk_lam(&mut a, 0, ltv0, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let dz = ref_core(core, &mut tp, kctx.drop_zero)?;
        let ds = ref_core(core, &mut tp, kctx.drop_suc)?;
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let p_nil = {
            let anil = append_nil_step(&mut tp, nl, tv0, vb);
            let e1 = tp.app2_eq(c_dr, anil, ln_nil);
            let dz_b = tp.inst_term(dz, vec![(0, ltv0, vb)]);
            let eq = tp.trans(e1, dz_b);
            let bt = tp.beta(pred, nil0);
            tp.eq_mp_rev(bt, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, tv0);
            let vt = tp.arena_mut().mk_fvar(11, ltv0);
            let c_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);
            let acons = append_cons_step(&mut tp, nl, tv0, vh, vt, vb);
            let lc = tp.inst_term(ln_cons, vec![(0, tv0, vh), (1, ltv0, vt)]);
            let e1 = tp.app2_eq(c_dr, acons, lc);
            let tb = mk_append(tp.arena_mut(), tv0, vt, vb);
            let lt = mk_list_len(tp.arena_mut(), tv0, vt);
            let nat = ty_nat(tp.arena_mut());
            let ds_i = tp.inst_term(ds, vec![(0, tv0, vh), (1, ltv0, tb), (2, nat, lt)]);
            let eq = tp.trans_chain(&[e1, ds_i, ih]);
            let bt_c = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_c, eq);
            let d = tp.disch(l, ih_app, res);
            let fa2 = tp.forall_intro(l, 11, ltv0, d);
            tp.forall_intro(l, 10, tv0, fa2)
        };
        let all = list_induction_step(&mut tp, nl, tv0, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, va);
        admit_tp(core, &tp, "kp_drop_append_exact")?
    };

    // 4. `take_append_exact`: `⊢ C_KP_TAKE ['0] (C_APPEND a b) (C_LIST_LEN a) = a`
    let take_append_exact = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(&mut a, tv0);
        let va = a.mk_fvar(0, ltv0);
        let vb = a.mk_fvar(1, ltv0);
        let c_tk = a.mk_const(C_KP_TAKE, vec![tv0]);
        let pred = {
            let ab = mk_append(&mut a, tv0, va, vb);
            let la = mk_list_len(&mut a, tv0, va);
            let lhs = mk_app2(&mut a, c_tk, ab, la);
            let eq = a.mk_eq_typed(ltv0, lhs, va);
            mk_lam(&mut a, 0, ltv0, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let tz = ref_core(core, &mut tp, kctx.take_zero)?;
        let ts = ref_core(core, &mut tp, kctx.take_suc)?;
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let cons_c = tp.arena_mut().mk_const(C_CONS, vec![tv0]);
        let p_nil = {
            let anil = append_nil_step(&mut tp, nl, tv0, vb);
            let e1 = tp.app2_eq(c_tk, anil, ln_nil);
            let tz_b = tp.inst_term(tz, vec![(0, ltv0, vb)]);
            let eq = tp.trans(e1, tz_b);
            let bt = tp.beta(pred, nil0);
            tp.eq_mp_rev(bt, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, tv0);
            let vt = tp.arena_mut().mk_fvar(11, ltv0);
            let c_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);
            let acons = append_cons_step(&mut tp, nl, tv0, vh, vt, vb);
            let lc = tp.inst_term(ln_cons, vec![(0, tv0, vh), (1, ltv0, vt)]);
            let e1 = tp.app2_eq(c_tk, acons, lc);
            let tb = mk_append(tp.arena_mut(), tv0, vt, vb);
            let lt = mk_list_len(tp.arena_mut(), tv0, vt);
            let nat = ty_nat(tp.arena_mut());
            let ts_i = tp.inst_term(ts, vec![(0, tv0, vh), (1, ltv0, tb), (2, nat, lt)]);
            let r_h = tp.refl(vh);
            let e2 = tp.app2_eq(cons_c, r_h, ih);
            let eq = tp.trans_chain(&[e1, ts_i, e2]);
            let bt_c = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_c, eq);
            let d = tp.disch(l, ih_app, res);
            let fa2 = tp.forall_intro(l, 11, ltv0, d);
            tp.forall_intro(l, 10, tv0, fa2)
        };
        let all = list_induction_step(&mut tp, nl, tv0, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, va);
        admit_tp(core, &tp, "kp_take_append_exact")?
    };

    Ok(KPolicyBridgeLemmas {
        b2ns_len,
        b2ns_append,
        drop_append_exact,
        take_append_exact,
    })
}

/// Exact `0x07` equalities bridging `specs/policy/policy_laws.hol` arithmetic
/// (`0x301A_0010..=0x301A_0015`) to canonical `archive_theories::prov_holw_v2` `Nat` ops.
#[derive(Debug, Clone)]
pub struct PolicyNatArith {
    pub pol_le_eq: Hash,
    pub pol_lt_eq: Hash,
    pub pol_add_eq: Hash,
    pub pol_mul_eq: Hash,
    pub pol_pow2_eq: Hash,
    pub pol_sub_eq: Hash,
}

pub fn admit_policy_nat_arith(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
) -> Result<PolicyNatArith, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `pol_le_eq`: `⊢ C_POL_LE x y = C_NAT_LE x y`
    let pol_le_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let p_ty = a.ty_fun(nat, b);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let vp = a.mk_fvar(2, p_ty);
        let vk = a.mk_fvar(3, nat);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, lemmas.pol_forall_eq)?;
        let pf_p = tp.inst_type(pf_raw, vec![(0, p_ty)]);
        let pf_n = tp.inst_type(pf_raw, vec![(0, nat)]);

        let u_ple = unfold_const_app(core, &mut tp, C_POL_LE, &[], &[vx, vy])?;
        let (_, ple_tm, u_rhs) = dest_eq_res(&tp, u_ple.concl, "ple")?;
        let (_, abs_p) = dest_app_res(&tp, u_rhs, "ple abs")?;
        let r_abs_p = tp.refl(abs_p);
        let rw_p = tp.mk_comb(pf_p, r_abs_p);
        let u_ple_fa = tp.trans(u_ple, rw_p);
        let nle_tm = mk_nat_le(tp.arena_mut(), vx, vy);

        // Helper: rewrite `C_POL_IMP (C_POL_AND (vp vx) (C_POL_FORALL (\k. C_POL_IMP (vp k) (vp (S k))))) (vp vy)`
        let rewrite_body = |tp: &mut TheoryProof<'_>, p_arg: TermId| -> Result<Step, String> {
            let bt = tp.beta(abs_p, p_arg);
            let (_, _, br) = dest_eq_res(tp, bt.concl, "ple bt")?;
            let (imp_app, p_y) = dest_app_res(tp, br, "ple imp")?;
            let (_, conj_tm) = dest_app_res(tp, imp_app, "ple conj")?;
            let (and_app, fa_k_raw) = dest_app_res(tp, conj_tm, "ple and")?;
            let (_, p_x) = dest_app_res(tp, and_app, "ple px")?;
            let (_, abs_k) = dest_app_res(tp, fa_k_raw, "ple abs_k")?;
            let bt_k = tp.beta(abs_k, vk);
            let (_, _, bkr) = dest_eq_res(tp, bt_k.concl, "ple btk")?;
            let (imp_k_app, p_sk) = dest_app_res(tp, bkr, "ple impk")?;
            let (_, p_k) = dest_app_res(tp, imp_k_app, "ple pk")?;
            let r_pk = tp.refl(p_k);
            let r_psk = tp.refl(p_sk);
            let rw_ik = mk_comb2(tp, pi, r_pk, r_psk);
            let eq_k = tp.trans(bt_k, rw_ik);
            let r_absk = tp.refl(abs_k);
            let pf_n_abs = tp.mk_comb(pf_n, r_absk);
            let c_fa = tp.arena_mut().mk_const(C_FORALL, vec![nat]);
            let eq_abs = abs_eq_ext(core, tp, l, nat, b, 3, eq_k)?;
            let app_fa = tp.app_eq(c_fa, eq_abs);
            let rw_fa = tp.trans(pf_n_abs, app_fa);
            let r_px = tp.refl(p_x);
            let rw_and = mk_comb2(tp, pa, r_px, rw_fa);
            let r_py = tp.refl(p_y);
            let rw_imp = mk_comb2(tp, pi, rw_and, r_py);
            Ok(rw_imp)
        };

        // Forward: `C_POL_LE vx vy ==> C_NAT_LE vx vy`
        let fwd = {
            let a_ple = tp.assume(ple_tm);
            let fa_p = tp.eq_mp(u_ple_fa, a_ple);
            let p_le = {
                let body = mk_nat_le(tp.arena_mut(), vx, vk);
                mk_lam(tp.arena_mut(), 3, nat, body)
            };
            let inst_p = tp.forall_elim(l, fa_p, p_le);
            let rw = rewrite_body(&mut tp, p_le)?;
            let imp_s = tp.eq_mp(rw, inst_p);
            let refl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let p_base = {
                let s = tp.inst_term(refl_r, vec![(0, nat, vx)]);
                let bt = tp.beta(p_le, vx);
                tp.eq_mp_rev(bt, s)
            };
            let p_step = {
                let suc_r = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
                let pk_app = tp.arena_mut().mk_app(p_le, vk);
                let a_pk = tp.assume(pk_app);
                let bt1 = tp.beta(p_le, vk);
                let le_xk = tp.eq_mp(bt1, a_pk);
                let sr = tp.inst_term(suc_r, vec![(0, nat, vx), (1, nat, vk)]);
                let le_xsk = tp.mp(l, sr, le_xk);
                let sk = mk_nat_suc(tp.arena_mut(), vk);
                let bt2 = tp.beta(p_le, sk);
                let psk = tp.eq_mp_rev(bt2, le_xsk);
                let d = tp.disch(l, pk_app, psk);
                tp.forall_intro(l, 3, nat, d)
            };
            let cj = tp.conj(l, p_base, p_step);
            let py = tp.mp(l, imp_s, cj);
            let bt_y = tp.beta(p_le, vy);
            tp.eq_mp(bt_y, py)
        };

        // Backward: `C_NAT_LE vx vy ==> C_POL_LE vx vy`
        let bwd = {
            let a_nle = tp.assume(nle_tm);
            let u_nle = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[vx, vy])?;
            let ex_k = tp.eq_mp(u_nle, a_nle);
            // Prove `∀d. (vp vx /\ ∀k. vp k ==> vp (S k)) ==> vp (vx + d)` by Nat induction on `d`
            let vd = tp.arena_mut().mk_fvar(4, nat);
            let p_vx = tp.arena_mut().mk_app(vp, vx);
            let step_fa = {
                let pk = tp.arena_mut().mk_app(vp, vk);
                let sk = mk_nat_suc(tp.arena_mut(), vk);
                let psk = tp.arena_mut().mk_app(vp, sk);
                let imp = mk_c_imp(tp.arena_mut(), pk, psk);
                mk_c_forall(tp.arena_mut(), 3, nat, imp)
            };
            let hyp_p = mk_c_and(tp.arena_mut(), p_vx, step_fa);
            let pred_d = {
                let xd = mk_nat_add(tp.arena_mut(), vx, vd);
                let p_xd = tp.arena_mut().mk_app(vp, xd);
                let imp = mk_c_imp(tp.arena_mut(), hyp_p, p_xd);
                mk_lam(tp.arena_mut(), 4, nat, imp)
            };
            let nz = mk_nat_zero(tp.arena_mut());
            let d_zero = {
                let a_h = tp.assume(hyp_p);
                let px = tp.conj_l(l, a_h);
                let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
                let e = tp.inst_term(azr, vec![(0, nat, vx)]);
                let rw = tp.app_eq(vp, e);
                let px0 = tp.eq_mp_rev(rw, px);
                let d = tp.disch(l, hyp_p, px0);
                let bt = tp.beta(pred_d, nz);
                tp.eq_mp_rev(bt, d)
            };
            let d_suc = {
                let vn = tp.arena_mut().mk_fvar(5, nat);
                let ih_app = tp.arena_mut().mk_app(pred_d, vn);
                let a_ih = tp.assume(ih_app);
                let bt_n = tp.beta(pred_d, vn);
                let ih = tp.eq_mp(bt_n, a_ih);
                let a_h = tp.assume(hyp_p);
                let p_xn = tp.mp(l, ih, a_h);
                let st_fa = tp.conj_r(l, a_h);
                let xn = mk_nat_add(tp.arena_mut(), vx, vn);
                let st_xn = tp.forall_elim(l, st_fa, xn);
                let p_sxn = tp.mp(l, st_xn, p_xn);
                let asr = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
                let e = tp.inst_term(asr, vec![(0, nat, vx), (1, nat, vn)]);
                let rw = tp.app_eq(vp, e);
                let p_xsn = tp.eq_mp_rev(rw, p_sxn);
                let d1 = tp.disch(l, hyp_p, p_xsn);
                let sn = mk_nat_suc(tp.arena_mut(), vn);
                let bt_sn = tp.beta(pred_d, sn);
                let res = tp.eq_mp_rev(bt_sn, d1);
                let d2 = tp.disch(l, ih_app, res);
                tp.forall_intro(l, 5, nat, d2)
            };
            let all_d = nat_induction_step(&mut tp, nl, pred_d, d_zero, d_suc);
            let k_eq_tm = {
                let xk = mk_nat_add(tp.arena_mut(), vx, vk);
                tp.arena_mut().mk_eq_typed(nat, xk, vy)
            };
            let a_keq = tp.assume(k_eq_tm);
            let imp_k = tp.forall_elim(l, all_d, vk);
            let a_h = tp.assume(hyp_p);
            let p_xk = tp.mp(l, imp_k, a_h);
            let rw_xy = tp.app_eq(vp, a_keq);
            let p_vy = tp.eq_mp(rw_xy, p_xk);
            let imp_y = tp.disch(l, hyp_p, p_vy);
            let rw_p = rewrite_body(&mut tp, vp)?;
            let raw_p = tp.eq_mp_rev(rw_p, imp_y);
            let fa_p = tp.forall_intro(l, 2, p_ty, raw_p);
            let ple_s = tp.eq_mp_rev(u_ple_fa, fa_p);
            let d_k = tp.disch(l, k_eq_tm, ple_s);
            let _ = d_k;
            tp.exists_elim(l, ex_k, 3, nat, ple_s)
        };
        let _ = tp.deduct(bwd, fwd);
        admit_tp(core, &tp, "pol_le_eq_nat_le")?
    };

    // 2. `pol_lt_eq`: `⊢ C_POL_LT x y = C_NAT_LT x y`
    let pol_lt_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let sx = mk_nat_suc(&mut a, vx);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app(core, &mut tp, C_POL_LT, &[], &[vx, vy])?;
        let u2 = unfold_const_app(core, &mut tp, C_NAT_LT, &[], &[vx, vy])?;
        let ple = ref_core(core, &mut tp, pol_le_eq)?;
        let ple_i = tp.inst_term(ple, vec![(0, nat, sx), (1, nat, vy)]);
        let u2_s = tp.sym(u2);
        let _ = tp.trans_chain(&[u1, ple_i, u2_s]);
        admit_tp(core, &tp, "pol_lt_eq_nat_lt")?
    };

    // 3. `nat_mul_comm` helper + `pol_mul_eq`: `⊢ C_POL_MUL x y = C_NAT_MUL x y`
    let nat_mul_zero_r = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let pred = {
            let lhs = mk_nat_mul(&mut a, vx, nz);
            let eq = a.mk_eq_typed(nat, lhs, nz);
            mk_lam(&mut a, 0, nat, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let p0 = {
            let e = tp.inst_term(mz, vec![(0, nat, nz)]);
            let bt = tp.beta(pred, nz);
            tp.eq_mp_rev(bt, e)
        };
        let ps = {
            let vn = tp.arena_mut().mk_fvar(1, nat);
            let ih_app = tp.arena_mut().mk_app(pred, vn);
            let a_ih = tp.assume(ih_app);
            let bt_n = tp.beta(pred, vn);
            let ih = tp.eq_mp(bt_n, a_ih);
            let e1 = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, nz)]);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_nz = tp.refl(nz);
            let e2 = tp.app2_eq(add_c, r_nz, ih);
            let e3 = tp.inst_term(az, vec![(0, nat, nz)]);
            let eq = tp.trans_chain(&[e1, e2, e3]);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let bt_s = tp.beta(pred, sn);
            let res = tp.eq_mp_rev(bt_s, eq);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 1, nat, d)
        };
        let all = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all, vx);
        admit_tp(core, &tp, "kp_nat_mul_zero_r")?
    };

    let nat_mul_suc_r = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let pred = {
            let sy = mk_nat_suc(&mut a, vy);
            let lhs = mk_nat_mul(&mut a, vx, sy);
            let xy = mk_nat_mul(&mut a, vx, vy);
            let rhs = mk_nat_add(&mut a, vx, xy);
            let eq = a.mk_eq_typed(nat, lhs, rhs);
            mk_lam(&mut a, 0, nat, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let asuc = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let aassoc = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let acomm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let nz = mk_nat_zero(tp.arena_mut());
        let sy = mk_nat_suc(tp.arena_mut(), vy);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let p0 = {
            let e1 = tp.inst_term(mz, vec![(0, nat, sy)]);
            let e2 = tp.inst_term(mz, vec![(0, nat, vy)]);
            let e3 = tp.inst_term(az, vec![(0, nat, nz)]);
            let r_nz = tp.refl(nz);
            let e2_s = tp.sym(e2);
            let rw = tp.app2_eq(add_c, r_nz, e2_s);
            let e3_s = tp.sym(e3);
            let eq = tp.trans_chain(&[e1, e3_s, rw]);
            let bt = tp.beta(pred, nz);
            tp.eq_mp_rev(bt, eq)
        };
        let ps = {
            let vn = tp.arena_mut().mk_fvar(2, nat);
            let ih_app = tp.arena_mut().mk_app(pred, vn);
            let a_ih = tp.assume(ih_app);
            let bt_n = tp.beta(pred, vn);
            let ih = tp.eq_mp(bt_n, a_ih);
            // `(S n) * (S y) = (S y) + n * (S y) = S (y + (n + n*y)) = S ((y + n) + n*y) = S ((n + y) + n*y) = S (n + (y + n*y)) = (S n) + (S n)*y`
            let ny = mk_nat_mul(tp.arena_mut(), vn, vy);
            let n_ny = mk_nat_add(tp.arena_mut(), vn, ny);
            let y_ny = mk_nat_add(tp.arena_mut(), vy, ny);
            let e1 = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, sy)]);
            let r_sy = tp.refl(sy);
            let e2 = tp.app2_eq(add_c, r_sy, ih);
            let e3 = tp.inst_term(asuc, vec![(0, nat, vy), (1, nat, n_ny)]);
            let a1 = tp.inst_term(aassoc, vec![(0, nat, vy), (1, nat, vn), (2, nat, ny)]);
            let c1 = tp.inst_term(acomm, vec![(0, nat, vy), (1, nat, vn)]);
            let r_ny = tp.refl(ny);
            let c1_rw = tp.app2_eq(add_c, c1, r_ny);
            let a2 = tp.inst_term(aassoc, vec![(0, nat, vn), (1, nat, vy), (2, nat, ny)]);
            let a1_s = tp.sym(a1);
            let mid = tp.trans_chain(&[a1_s, c1_rw, a2]);
            let e4 = tp.app_eq(suc_c, mid);
            let as_vn = tp.inst_term(asuc, vec![(0, nat, vn), (1, nat, y_ny)]);
            let e5 = tp.sym(as_vn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let r_sn = tp.refl(sn);
            let ms_v = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, vy)]);
            let ms_vs = tp.sym(ms_v);
            let e6 = tp.app2_eq(add_c, r_sn, ms_vs);
            let eq = tp.trans_chain(&[e1, e2, e3, e4, e5, e6]);
            let bt_s = tp.beta(pred, sn);
            let res = tp.eq_mp_rev(bt_s, eq);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 2, nat, d)
        };
        let all = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all, vx);
        admit_tp(core, &tp, "kp_nat_mul_suc_r")?
    };

    let nat_mul_comm = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let pred = {
            let lhs = mk_nat_mul(&mut a, vx, vy);
            let rhs = mk_nat_mul(&mut a, vy, vx);
            let eq = a.mk_eq_typed(nat, lhs, rhs);
            mk_lam(&mut a, 0, nat, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let mzr = ref_core(core, &mut tp, nat_mul_zero_r)?;
        let msr = ref_core(core, &mut tp, nat_mul_suc_r)?;
        let nz = mk_nat_zero(tp.arena_mut());
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let p0 = {
            let e1 = tp.inst_term(mz, vec![(0, nat, vy)]);
            let e2 = tp.inst_term(mzr, vec![(0, nat, vy)]);
            let e2_s = tp.sym(e2);
            let eq = tp.trans(e1, e2_s);
            let bt = tp.beta(pred, nz);
            tp.eq_mp_rev(bt, eq)
        };
        let ps = {
            let vn = tp.arena_mut().mk_fvar(2, nat);
            let ih_app = tp.arena_mut().mk_app(pred, vn);
            let a_ih = tp.assume(ih_app);
            let bt_n = tp.beta(pred, vn);
            let ih = tp.eq_mp(bt_n, a_ih);
            let e1 = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, vy)]);
            let r_vy = tp.refl(vy);
            let e2 = tp.app2_eq(add_c, r_vy, ih);
            let msr_i = tp.inst_term(msr, vec![(0, nat, vy), (1, nat, vn)]);
            let e3 = tp.sym(msr_i);
            let eq = tp.trans_chain(&[e1, e2, e3]);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let bt_s = tp.beta(pred, sn);
            let res = tp.eq_mp_rev(bt_s, eq);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 2, nat, d)
        };
        let all = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all, vx);
        admit_tp(core, &tp, "kp_nat_mul_comm")?
    };

    let pol_mul_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let rel_ty = {
            let nb = a.ty_fun(nat, b);
            a.ty_fun(nat, nb)
        };
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let va = a.mk_fvar(2, nat);
        let vr = a.mk_fvar(3, nat);
        let vrel = a.mk_fvar(4, rel_ty);
        let vr_o = a.mk_fvar(5, nat);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, lemmas.pol_forall_eq)?;
        let pf_rel = tp.inst_type(pf_raw, vec![(0, rel_ty)]);
        let pf_nat = tp.inst_type(pf_raw, vec![(0, nat)]);
        let u_mul = unfold_const_app(core, &mut tp, C_POL_MUL, &[], &[vx, vy])?;
        let (_, _, ch_tm) = dest_eq_res(&tp, u_mul.concl, "mul ch")?;
        let (_, pred_raw) = dest_app_res(&tp, ch_tm, "mul pred")?;

        let nz = mk_nat_zero(tp.arena_mut());
        let r_0_0 = mk_app2(tp.arena_mut(), vrel, nz, nz);
        let r_a_r = mk_app2(tp.arena_mut(), vrel, va, vr);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let c_padd = tp.arena_mut().mk_const0(C_POL_ADD);
        let padd_rx = mk_app2(tp.arena_mut(), c_padd, vr, vx);
        let r_sa_sr = mk_app2(tp.arena_mut(), vrel, sa, padd_rx);
        let imp_ar = mk_c_imp(tp.arena_mut(), r_a_r, r_sa_sr);
        let fa_r = mk_c_forall(tp.arena_mut(), 3, nat, imp_ar);
        let fa_ar = mk_c_forall(tp.arena_mut(), 2, nat, fa_r);
        let hyp_r = mk_c_and(tp.arena_mut(), r_0_0, fa_ar);
        let r_y_ro = mk_app2(tp.arena_mut(), vrel, vy, vr_o);
        let body_ro = mk_c_imp(tp.arena_mut(), hyp_r, r_y_ro);
        let clean_ro = mk_c_forall(tp.arena_mut(), 4, rel_ty, body_ro);
        let pr_ro_tm = tp.arena_mut().mk_app(pred_raw, vr_o);

        let eq_pred_ro = {
            let bt = tp.beta(pred_raw, vr_o);
            let (_, _, raw_fa) = dest_eq_res(&tp, bt.concl, "mul bt")?;
            let (_, abs_rel) = dest_app_res(&tp, raw_fa, "mul abs_rel")?;
            let r_abs_rel = tp.refl(abs_rel);
            let pf_rel_rw = tp.mk_comb(pf_rel, r_abs_rel);
            let bt_rel = tp.beta(abs_rel, vrel);
            let (_, _, r1) = dest_eq_res(&tp, bt_rel.concl, "mul r1")?;
            let (imp1_app, _) = dest_app_res(&tp, r1, "mul imp1")?;
            let (_, conj1) = dest_app_res(&tp, imp1_app, "mul conj1")?;
            let (_, fa_a_raw) = dest_app_res(&tp, conj1, "mul fa_a")?;
            let (_, abs_a) = dest_app_res(&tp, fa_a_raw, "mul abs_a")?;
            let bt_a = tp.beta(abs_a, va);
            let (_, _, fa_r_raw) = dest_eq_res(&tp, bt_a.concl, "mul bt_a")?;
            let (_, abs_r) = dest_app_res(&tp, fa_r_raw, "mul abs_r")?;
            let bt_r = tp.beta(abs_r, vr);
            let r_rar = tp.refl(r_a_r);
            let r_rsasr = tp.refl(r_sa_sr);
            let rw_imp_r = mk_comb2(&mut tp, pi, r_rar, r_rsasr);
            let eq_r = tp.trans(bt_r, rw_imp_r);
            let abs_r_eq = abs_eq_ext(core, &mut tp, l, nat, b, 3, eq_r)?;
            let c_fa_n = tp.arena_mut().mk_const(C_FORALL, vec![nat]);
            let r_abs_r = tp.refl(abs_r);
            let pfn_r = tp.mk_comb(pf_nat, r_abs_r);
            let fa_r_eq = tp.app_eq(c_fa_n, abs_r_eq);
            let rw_fa_r = tp.trans(pfn_r, fa_r_eq);
            let eq_a = tp.trans(bt_a, rw_fa_r);
            let abs_a_eq = abs_eq_ext(core, &mut tp, l, nat, b, 2, eq_a)?;
            let r_abs_a = tp.refl(abs_a);
            let pfn_a = tp.mk_comb(pf_nat, r_abs_a);
            let fa_a_eq = tp.app_eq(c_fa_n, abs_a_eq);
            let rw_fa_a = tp.trans(pfn_a, fa_a_eq);
            let r_00 = tp.refl(r_0_0);
            let rw_conj = mk_comb2(&mut tp, pa, r_00, rw_fa_a);
            let r_yro = tp.refl(r_y_ro);
            let rw_imp = mk_comb2(&mut tp, pi, rw_conj, r_yro);
            let eq_rel = tp.trans(bt_rel, rw_imp);
            let abs_rel_eq = abs_eq_ext(core, &mut tp, l, rel_ty, b, 4, eq_rel)?;
            let c_fa_rel = tp.arena_mut().mk_const(C_FORALL, vec![rel_ty]);
            let fa_rel_eq = tp.app_eq(c_fa_rel, abs_rel_eq);
            tp.trans_chain(&[bt, pf_rel_rw, fa_rel_eq])
        };

        let mul_yx = mk_nat_mul(tp.arena_mut(), vy, vx);
        let p_clean_mul = {
            let a_h = tp.assume(hyp_r);
            let h0 = tp.conj_l(l, a_h);
            let hs = tp.conj_r(l, a_h);
            let pred_n = {
                let vn = tp.arena_mut().mk_fvar(6, nat);
                let nx = mk_nat_mul(tp.arena_mut(), vn, vx);
                let body = mk_app2(tp.arena_mut(), vrel, vn, nx);
                mk_lam(tp.arena_mut(), 6, nat, body)
            };
            let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
            let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
            let pa_eq = ref_core(core, &mut tp, lemmas.pol_add_eq)?;
            let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
            let p0 = {
                let e = tp.inst_term(mz, vec![(0, nat, vx)]);
                let r_nz = tp.refl(nz);
                let rw = tp.app2_eq(vrel, r_nz, e);
                let r0 = tp.eq_mp_rev(rw, h0);
                let bt = tp.beta(pred_n, nz);
                tp.eq_mp_rev(bt, r0)
            };
            let ps = {
                let vn = tp.arena_mut().mk_fvar(6, nat);
                let ih_app = tp.arena_mut().mk_app(pred_n, vn);
                let a_ih = tp.assume(ih_app);
                let bt_n = tp.beta(pred_n, vn);
                let ih = tp.eq_mp(bt_n, a_ih);
                let nx = mk_nat_mul(tp.arena_mut(), vn, vx);
                let hs1 = tp.forall_elim(l, hs, vn);
                let hs2 = tp.forall_elim(l, hs1, nx);
                let r_step = tp.mp(l, hs2, ih);
                let e_pa = tp.inst_term(pa_eq, vec![(0, nat, nx), (1, nat, vx)]);
                let e_ac = tp.inst_term(ac, vec![(0, nat, nx), (1, nat, vx)]);
                let ms_i = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, vx)]);
                let e_ms = tp.sym(ms_i);
                let eq_rhs = tp.trans_chain(&[e_pa, e_ac, e_ms]);
                let sn = mk_nat_suc(tp.arena_mut(), vn);
                let r_sn = tp.refl(sn);
                let rw = tp.app2_eq(vrel, r_sn, eq_rhs);
                let r_sn = tp.eq_mp(rw, r_step);
                let bt_s = tp.beta(pred_n, sn);
                let res = tp.eq_mp_rev(bt_s, r_sn);
                let d = tp.disch(l, ih_app, res);
                tp.forall_intro(l, 6, nat, d)
            };
            let all_n = nat_induction_step(&mut tp, nl, pred_n, p0, ps);
            let r_mul = tp.forall_elim(l, all_n, vy);
            let d = tp.disch(l, hyp_r, r_mul);
            tp.forall_intro(l, 4, rel_ty, d)
        };
        let eq_pred_mul = tp.inst_term(eq_pred_ro, vec![(5, nat, mul_yx)]);
        let p_raw_mul = tp.eq_mp_rev(eq_pred_mul, p_clean_mul);

        // Uniqueness: instantiate `vrel = \a r. r = a * vx`
        let graph_rel = {
            let ax = mk_nat_mul(tp.arena_mut(), va, vx);
            let eq = tp.arena_mut().mk_eq_typed(nat, vr, ax);
            mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], eq)
        };
        let a_pr_ro = tp.assume(pr_ro_tm);
        let p_clean_ro = tp.eq_mp(eq_pred_ro, a_pr_ro);
        let inst_g = tp.forall_elim(l, p_clean_ro, graph_rel);
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let pa_eq = ref_core(core, &mut tp, lemmas.pol_add_eq)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let g0 = {
            let mz_x = tp.inst_term(mz, vec![(0, nat, vx)]);
            let e = tp.sym(mz_x);
            let bt = tp.beta_n(graph_rel, &[nz, nz]);
            tp.eq_mp_rev(bt, e)
        };
        let gs = {
            let g_ar = mk_app2(tp.arena_mut(), graph_rel, va, vr);
            let a_gar = tp.assume(g_ar);
            let bt1 = tp.beta_n(graph_rel, &[va, vr]);
            let r_eq_ax = tp.eq_mp(bt1, a_gar);
            let ax = mk_nat_mul(tp.arena_mut(), va, vx);
            let e_pa = tp.inst_term(pa_eq, vec![(0, nat, vr), (1, nat, vx)]);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_vx = tp.refl(vx);
            let e_r = tp.app2_eq(add_c, r_eq_ax, r_vx);
            let e_ac = tp.inst_term(ac, vec![(0, nat, ax), (1, nat, vx)]);
            let ms_i = tp.inst_term(ms, vec![(0, nat, va), (1, nat, vx)]);
            let e_ms = tp.sym(ms_i);
            let eq = tp.trans_chain(&[e_pa, e_r, e_ac, e_ms]);
            let bt2 = tp.beta_n(graph_rel, &[sa, padd_rx]);
            let res = tp.eq_mp_rev(bt2, eq);
            let d = tp.disch(l, g_ar, res);
            let f1 = tp.forall_intro(l, 3, nat, d);
            tp.forall_intro(l, 2, nat, f1)
        };
        let cj_g = tp.conj(l, g0, gs);
        let r_ro = tp.mp(l, inst_g, cj_g);
        let bt_ro = tp.beta_n(graph_rel, &[vy, vr_o]);
        let ro_eq = tp.eq_mp(bt_ro, r_ro);
        let ch_inst = tp.choice_inst(l, nat, pred_raw, mul_yx);
        let p_ch = tp.mp(l, ch_inst, p_raw_mul);
        let d_ro = tp.disch(l, pr_ro_tm, ro_eq);
        let uniq_ch = tp.inst_term(d_ro, vec![(5, nat, ch_tm)]);
        let ch_eq = tp.mp(l, uniq_ch, p_ch);
        let comm_r = ref_core(core, &mut tp, nat_mul_comm)?;
        let comm_i = tp.inst_term(comm_r, vec![(0, nat, vy), (1, nat, vx)]);
        let _ = tp.trans_chain(&[u_mul, ch_eq, comm_i]);
        let _ = clean_ro;
        admit_tp(core, &tp, "pol_mul_eq_nat_mul")?
    };

    // 4. `pol_pow2_eq`: `⊢ C_POL_POW2 e = C_NAT_POW2 e`
    let pol_pow2_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let rel_ty = {
            let nb = a.ty_fun(nat, b);
            a.ty_fun(nat, nb)
        };
        let ve = a.mk_fvar(0, nat);
        let va = a.mk_fvar(2, nat);
        let vr = a.mk_fvar(3, nat);
        let vrel = a.mk_fvar(4, rel_ty);
        let vr_o = a.mk_fvar(5, nat);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, lemmas.pol_forall_eq)?;
        let pf_rel = tp.inst_type(pf_raw, vec![(0, rel_ty)]);
        let pf_nat = tp.inst_type(pf_raw, vec![(0, nat)]);
        let u_p2 = unfold_const_app(core, &mut tp, C_POL_POW2, &[], &[ve])?;
        let (_, _, ch_tm) = dest_eq_res(&tp, u_p2.concl, "p2 ch")?;
        let (_, pred_raw) = dest_app_res(&tp, ch_tm, "p2 pred")?;

        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_suc(tp.arena_mut(), nz);
        let r_0_1 = mk_app2(tp.arena_mut(), vrel, nz, n1);
        let r_a_r = mk_app2(tp.arena_mut(), vrel, va, vr);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let c_padd = tp.arena_mut().mk_const0(C_POL_ADD);
        let padd_rr = mk_app2(tp.arena_mut(), c_padd, vr, vr);
        let r_sa_rr = mk_app2(tp.arena_mut(), vrel, sa, padd_rr);
        let imp_ar = mk_c_imp(tp.arena_mut(), r_a_r, r_sa_rr);
        let fa_r = mk_c_forall(tp.arena_mut(), 3, nat, imp_ar);
        let fa_ar = mk_c_forall(tp.arena_mut(), 2, nat, fa_r);
        let hyp_r = mk_c_and(tp.arena_mut(), r_0_1, fa_ar);
        let r_e_ro = mk_app2(tp.arena_mut(), vrel, ve, vr_o);
        let pr_ro_tm = tp.arena_mut().mk_app(pred_raw, vr_o);

        let eq_pred_ro = {
            let bt = tp.beta(pred_raw, vr_o);
            let (_, _, raw_fa) = dest_eq_res(&tp, bt.concl, "p2 bt")?;
            let (_, abs_rel) = dest_app_res(&tp, raw_fa, "p2 abs_rel")?;
            let r_abs_rel = tp.refl(abs_rel);
            let pf_rel_rw = tp.mk_comb(pf_rel, r_abs_rel);
            let bt_rel = tp.beta(abs_rel, vrel);
            let (_, _, r1) = dest_eq_res(&tp, bt_rel.concl, "p2 r1")?;
            let (imp1_app, _) = dest_app_res(&tp, r1, "p2 imp1")?;
            let (_, conj1) = dest_app_res(&tp, imp1_app, "p2 conj1")?;
            let (_, fa_a_raw) = dest_app_res(&tp, conj1, "p2 fa_a")?;
            let (_, abs_a) = dest_app_res(&tp, fa_a_raw, "p2 abs_a")?;
            let bt_a = tp.beta(abs_a, va);
            let (_, _, fa_r_raw) = dest_eq_res(&tp, bt_a.concl, "p2 bt_a")?;
            let (_, abs_r) = dest_app_res(&tp, fa_r_raw, "p2 abs_r")?;
            let bt_r = tp.beta(abs_r, vr);
            let r_rar = tp.refl(r_a_r);
            let r_rsarr = tp.refl(r_sa_rr);
            let rw_imp_r = mk_comb2(&mut tp, pi, r_rar, r_rsarr);
            let eq_r = tp.trans(bt_r, rw_imp_r);
            let abs_r_eq = abs_eq_ext(core, &mut tp, l, nat, b, 3, eq_r)?;
            let c_fa_n = tp.arena_mut().mk_const(C_FORALL, vec![nat]);
            let r_abs_r = tp.refl(abs_r);
            let pfn_r = tp.mk_comb(pf_nat, r_abs_r);
            let fa_r_eq = tp.app_eq(c_fa_n, abs_r_eq);
            let rw_fa_r = tp.trans(pfn_r, fa_r_eq);
            let eq_a = tp.trans(bt_a, rw_fa_r);
            let abs_a_eq = abs_eq_ext(core, &mut tp, l, nat, b, 2, eq_a)?;
            let r_abs_a = tp.refl(abs_a);
            let pfn_a = tp.mk_comb(pf_nat, r_abs_a);
            let fa_a_eq = tp.app_eq(c_fa_n, abs_a_eq);
            let rw_fa_a = tp.trans(pfn_a, fa_a_eq);
            let r_01 = tp.refl(r_0_1);
            let rw_conj = mk_comb2(&mut tp, pa, r_01, rw_fa_a);
            let r_ero = tp.refl(r_e_ro);
            let rw_imp = mk_comb2(&mut tp, pi, rw_conj, r_ero);
            let eq_rel = tp.trans(bt_rel, rw_imp);
            let abs_rel_eq = abs_eq_ext(core, &mut tp, l, rel_ty, b, 4, eq_rel)?;
            let c_fa_rel = tp.arena_mut().mk_const(C_FORALL, vec![rel_ty]);
            let fa_rel_eq = tp.app_eq(c_fa_rel, abs_rel_eq);
            tp.trans_chain(&[bt, pf_rel_rw, fa_rel_eq])
        };

        let pow2_e = mk_nat_pow2(tp.arena_mut(), ve);
        let p2z = ref_core(core, &mut tp, prov.nat_pow2_zero)?;
        let p2s = ref_core(core, &mut tp, prov.nat_pow2_suc)?;
        let pa_eq = ref_core(core, &mut tp, lemmas.pol_add_eq)?;
        let p_clean_p2 = {
            let a_h = tp.assume(hyp_r);
            let h0 = tp.conj_l(l, a_h);
            let hs = tp.conj_r(l, a_h);
            let pred_n = {
                let vn = tp.arena_mut().mk_fvar(6, nat);
                let p2n = mk_nat_pow2(tp.arena_mut(), vn);
                let body = mk_app2(tp.arena_mut(), vrel, vn, p2n);
                mk_lam(tp.arena_mut(), 6, nat, body)
            };
            let p0 = {
                let r_nz = tp.refl(nz);
                let rw = tp.app2_eq(vrel, r_nz, p2z);
                let r0 = tp.eq_mp_rev(rw, h0);
                let bt = tp.beta(pred_n, nz);
                tp.eq_mp_rev(bt, r0)
            };
            let ps = {
                let vn = tp.arena_mut().mk_fvar(6, nat);
                let ih_app = tp.arena_mut().mk_app(pred_n, vn);
                let a_ih = tp.assume(ih_app);
                let bt_n = tp.beta(pred_n, vn);
                let ih = tp.eq_mp(bt_n, a_ih);
                let p2n = mk_nat_pow2(tp.arena_mut(), vn);
                let hs1 = tp.forall_elim(l, hs, vn);
                let hs2 = tp.forall_elim(l, hs1, p2n);
                let r_step = tp.mp(l, hs2, ih);
                let e_pa = tp.inst_term(pa_eq, vec![(0, nat, p2n), (1, nat, p2n)]);
                let p2s_i = tp.inst_term(p2s, vec![(0, nat, vn)]);
                let e_p2s = tp.sym(p2s_i);
                let eq_rhs = tp.trans(e_pa, e_p2s);
                let sn = mk_nat_suc(tp.arena_mut(), vn);
                let r_sn = tp.refl(sn);
                let rw = tp.app2_eq(vrel, r_sn, eq_rhs);
                let r_sn = tp.eq_mp(rw, r_step);
                let bt_s = tp.beta(pred_n, sn);
                let res = tp.eq_mp_rev(bt_s, r_sn);
                let d = tp.disch(l, ih_app, res);
                tp.forall_intro(l, 6, nat, d)
            };
            let all_n = nat_induction_step(&mut tp, nl, pred_n, p0, ps);
            let r_p2 = tp.forall_elim(l, all_n, ve);
            let d = tp.disch(l, hyp_r, r_p2);
            tp.forall_intro(l, 4, rel_ty, d)
        };
        let eq_pred_p2 = tp.inst_term(eq_pred_ro, vec![(5, nat, pow2_e)]);
        let p_raw_p2 = tp.eq_mp_rev(eq_pred_p2, p_clean_p2);

        let graph_rel = {
            let p2a = mk_nat_pow2(tp.arena_mut(), va);
            let eq = tp.arena_mut().mk_eq_typed(nat, vr, p2a);
            mk_lam_many(tp.arena_mut(), &[(2, nat), (3, nat)], eq)
        };
        let a_pr_ro = tp.assume(pr_ro_tm);
        let p_clean_ro = tp.eq_mp(eq_pred_ro, a_pr_ro);
        let inst_g = tp.forall_elim(l, p_clean_ro, graph_rel);
        let g0 = {
            let bt = tp.beta_n(graph_rel, &[nz, n1]);
            let p2z_s = tp.sym(p2z);
            tp.eq_mp_rev(bt, p2z_s)
        };
        let gs = {
            let g_ar = mk_app2(tp.arena_mut(), graph_rel, va, vr);
            let a_gar = tp.assume(g_ar);
            let bt1 = tp.beta_n(graph_rel, &[va, vr]);
            let r_eq = tp.eq_mp(bt1, a_gar);
            let e_pa = tp.inst_term(pa_eq, vec![(0, nat, vr), (1, nat, vr)]);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let e_r = tp.app2_eq(add_c, r_eq, r_eq);
            let p2s_i = tp.inst_term(p2s, vec![(0, nat, va)]);
            let e_p2s = tp.sym(p2s_i);
            let eq = tp.trans_chain(&[e_pa, e_r, e_p2s]);
            let bt2 = tp.beta_n(graph_rel, &[sa, padd_rr]);
            let res = tp.eq_mp_rev(bt2, eq);
            let d = tp.disch(l, g_ar, res);
            let f1 = tp.forall_intro(l, 3, nat, d);
            tp.forall_intro(l, 2, nat, f1)
        };
        let cj_g = tp.conj(l, g0, gs);
        let r_ro = tp.mp(l, inst_g, cj_g);
        let bt_ro = tp.beta_n(graph_rel, &[ve, vr_o]);
        let ro_eq = tp.eq_mp(bt_ro, r_ro);
        let ch_inst = tp.choice_inst(l, nat, pred_raw, pow2_e);
        let p_ch = tp.mp(l, ch_inst, p_raw_p2);
        let d_ro = tp.disch(l, pr_ro_tm, ro_eq);
        let uniq_ch = tp.inst_term(d_ro, vec![(5, nat, ch_tm)]);
        let ch_eq = tp.mp(l, uniq_ch, p_ch);
        let _ = tp.trans(u_p2, ch_eq);
        admit_tp(core, &tp, "pol_pow2_eq_nat_pow2")?
    };

    // 5. `pol_sub_eq`: `⊢ C_NAT_LE y x ==> C_POL_SUB x y = C_NAT_SUB x y`
    let pol_sub_eq = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let vd = a.mk_fvar(2, nat);
        let h_le = mk_nat_le(&mut a, vy, vx);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let po = ref_core(core, &mut tp, lemmas.pol_or_eq)?;
        let ple = ref_core(core, &mut tp, pol_le_eq)?;
        let plt = ref_core(core, &mut tp, pol_lt_eq)?;
        let padd = ref_core(core, &mut tp, lemmas.pol_add_eq)?;
        let sub_cancel = ref_core(core, &mut tp, prov.nat_sub_add_cancel)?;
        let add_comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let add_cancel = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
        let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let lt_neq = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;

        let a_le = tp.assume(h_le);
        let u_sub = unfold_const_app(core, &mut tp, C_POL_SUB, &[], &[vx, vy])?;
        let (_, _, ch_tm) = dest_eq_res(&tp, u_sub.concl, "sub ch")?;
        let (_, pred_raw) = dest_app_res(&tp, ch_tm, "sub pred")?;
        let nsub = mk_nat_sub(tp.arena_mut(), vx, vy);

        // Rewrite `pred_raw vd` to `(y <= x /\ y + d = x) \/ (x < y /\ d = 0)`
        let eq_pred_d = {
            let bt = tp.beta(pred_raw, vd);
            let (_, _, r) = dest_eq_res(&tp, bt.concl, "sub bt")?;
            let (or_app, rhs_b) = dest_app_res(&tp, r, "sub or")?;
            let (_, lhs_b) = dest_app_res(&tp, or_app, "sub lhs")?;
            let (a1_app, eq_add) = dest_app_res(&tp, lhs_b, "sub a1")?;
            let (_, ple_yx) = dest_app_res(&tp, a1_app, "sub ple")?;
            let (a2_app, eq_d0) = dest_app_res(&tp, rhs_b, "sub a2")?;
            let (_, plt_xy) = dest_app_res(&tp, a2_app, "sub plt")?;
            let _ = (ple_yx, plt_xy);
            let e_ple = tp.inst_term(ple, vec![(0, nat, vy), (1, nat, vx)]);
            let e_plt = tp.inst_term(plt, vec![(0, nat, vx), (1, nat, vy)]);
            let e_padd = tp.inst_term(padd, vec![(0, nat, vy), (1, nat, vd)]);
            let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
            let r_vx = tp.refl(vx);
            let rw_eq_add = tp.app2_eq(eq_c, e_padd, r_vx);
            let _ = eq_add;
            let rw_lhs = mk_comb2(&mut tp, pa, e_ple, rw_eq_add);
            let r_eqd0 = tp.refl(eq_d0);
            let rw_rhs = mk_comb2(&mut tp, pa, e_plt, r_eqd0);
            let rw_or = mk_comb2(&mut tp, po, rw_lhs, rw_rhs);
            tp.trans(bt, rw_or)
        };

        // Witness `vd = nsub`: `y + (x - y) = x` from `y <= x` (`∃k. y + k = x`)
        let y_plus_sub = {
            let u_le = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[vy, vx])?;
            let ex_k = tp.eq_mp(u_le, a_le);
            let vk = tp.arena_mut().mk_fvar(3, nat);
            let yk = mk_nat_add(tp.arena_mut(), vy, vk);
            let h_yk = tp.arena_mut().mk_eq_typed(nat, yk, vx);
            let a_yk = tp.assume(h_yk);
            let sub_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_SUB);
            let a_yk_s = tp.sym(a_yk);
            let r_vy = tp.refl(vy);
            let e1 = tp.app2_eq(sub_c, a_yk_s, r_vy); // x - y = (y + k) - y
            let e3 = tp.inst_term(sub_cancel, vec![(0, nat, vy), (1, nat, vk)]); // (y + k) - y = k
            let sub_eq_k = tp.trans(e1, e3);
            let _ = add_comm;
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let e4 = tp.app2_eq(add_c, r_vy, sub_eq_k);
            let res = tp.trans(e4, a_yk);
            tp.exists_elim(l, ex_k, 3, nat, res)
        };
        let p_nsub = {
            let cj = tp.conj(l, a_le, y_plus_sub);
            let lt_xy = mk_nat_lt(tp.arena_mut(), vx, vy);
            let nz = mk_nat_zero(tp.arena_mut());
            let d0 = tp.arena_mut().mk_eq_typed(nat, nsub, nz);
            let rhs_d = mk_c_and(tp.arena_mut(), lt_xy, d0);
            let disj = tp.or_intro_l(l, cj, rhs_d);
            let ep = tp.inst_term(eq_pred_d, vec![(2, nat, nsub)]);
            tp.eq_mp_rev(ep, disj)
        };
        let ch_inst = tp.choice_inst(l, nat, pred_raw, nsub);
        let p_ch = tp.mp(l, ch_inst, p_nsub);
        let ep_ch = tp.inst_term(eq_pred_d, vec![(2, nat, ch_tm)]);
        let disj_ch = tp.eq_mp(ep_ch, p_ch);
        let (_, _, or_rhs) = {
            let (f, b2) = dest_app_res(&tp, disj_ch.concl, "sub disj")?;
            let (_, b1) = dest_app_res(&tp, f, "sub disj2")?;
            (f, b1, b2)
        };
        let or_lhs = {
            let (f, _) = dest_app_res(&tp, disj_ch.concl, "sub disj l")?;
            let (_, b1) = dest_app_res(&tp, f, "sub disj l2")?;
            b1
        };
        let goal_eq = tp.arena_mut().mk_eq_typed(nat, ch_tm, nsub);
        let case1 = {
            let a1 = tp.assume(or_lhs);
            let eq_y = tp.conj_r(l, a1); // y + ch = x
            let yps_s = tp.sym(y_plus_sub);
            let eq_both = tp.trans(eq_y, yps_s); // y + ch = y + nsub
            let ac = tp.inst_term(add_cancel, vec![(0, nat, vy), (1, nat, ch_tm), (2, nat, nsub)]);
            let res = tp.mp(l, ac, eq_both);
            tp.disch(l, or_lhs, res)
        };
        let case2 = {
            let a2 = tp.assume(or_rhs);
            let h_lt = tp.conj_l(l, a2); // x < y
            let ll = tp.inst_term(lt_le, vec![(0, nat, vx), (1, nat, vy), (2, nat, vx)]);
            let lt_xx = tp.mp_many(l, ll, &[h_lt, a_le]);
            let lneq_i = tp.inst_term(lt_neq, vec![(0, nat, vx), (1, nat, vx)]);
            let neq_xx = tp.mp(l, lneq_i, lt_xx);
            let r_vx = tp.refl(vx);
            let fls = tp.not_elim(l, neq_xx, r_vx);
            let res = tp.false_elim(l, fls, goal_eq);
            tp.disch(l, or_rhs, res)
        };
        let ch_eq = tp.or_elim(l, disj_ch, case1, case2);
        let eq_final = tp.trans(u_sub, ch_eq);
        let _ = tp.disch(l, h_le, eq_final);
        admit_tp(core, &tp, "pol_sub_eq_nat_sub")?
    };

    Ok(PolicyNatArith {
        pol_le_eq,
        pol_lt_eq,
        pol_add_eq: lemmas.pol_add_eq,
        pol_mul_eq,
        pol_pow2_eq,
        pol_sub_eq,
    })
}

/// Exact `0x07` slice and `le64` bridge connecting `specs/policy/policy_laws.hol`
/// `C_POL_BSLICE` / `C_POL_READ_LE64` to `C_KP_DROP` / `C_KP_TAKE` / `C_KP_LE64`.
#[derive(Debug, Clone)]
pub struct PolicySliceBridge {
    pub pol_blen_eq_len: Hash,
    pub pol_bapp_eq_append: Hash,
    pub list_len_append: Hash,
    pub list_split_at: Hash,
    pub b2ns_bslice_eq: Hash,
}

pub fn admit_policy_slice_bridge(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
    bridge: &KPolicyBridgeLemmas,
    _narith: &PolicyNatArith,
) -> Result<PolicySliceBridge, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `pol_blen_eq_len`: `⊢ C_POL_BLEN bs = C_LIST_LEN bs`
    let pol_blen_eq_len = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vbs = a.mk_fvar(0, bytes);
        let c_blen = a.mk_const0(C_POL_BLEN);
        let pred = {
            let lhs = a.mk_app(c_blen, vbs);
            let rhs = mk_list_len(&mut a, byte, vbs);
            let eq = a.mk_eq_typed(nat, lhs, rhs);
            mk_lam(&mut a, 0, bytes, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let pbl_nil = ref_core(core, &mut tp, lemmas.pol_blen_nil)?;
        let pbl_cons = ref_core(core, &mut tp, lemmas.pol_blen_cons)?;
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let p_nil = {
            let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
            let rw = tp.app_eq(c_blen, u_bnil);
            let rw_s = tp.sym(rw);
            let ln_s = tp.sym(ln_nil);
            let eq = tp.trans_chain(&[rw_s, pbl_nil, ln_s]);
            let bt = tp.beta(pred, nil_b);
            tp.eq_mp_rev(bt, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);
            let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let rw_bc = tp.app_eq(c_blen, u_bc);
            let rw_bc_s = tp.sym(rw_bc);
            let pbc = tp.inst_term(pbl_cons, vec![(2, byte, vh), (0, bytes, vt)]);
            let s_ih = tp.app_eq(suc_c, ih);
            let lc = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vt)]);
            let lc_s = tp.sym(lc);
            let eq = tp.trans_chain(&[rw_bc_s, pbc, s_ih, lc_s]);
            let bt_c = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_c, eq);
            let d = tp.disch(l, ih_app, res);
            let f1 = tp.forall_intro(l, 11, bytes, d);
            tp.forall_intro(l, 10, byte, f1)
        };
        let all = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, vbs);
        admit_tp(core, &tp, "kp_pol_blen_eq_len")?
    };

    // 2. `pol_bapp_eq_append`: `⊢ C_POL_BAPP a b = C_APPEND a b`
    let pol_bapp_eq_append = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let va = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, bytes);
        let c_bapp = a.mk_const0(C_POL_BAPP);
        let pred = {
            let lhs = mk_app2(&mut a, c_bapp, va, vb);
            let rhs = mk_append(&mut a, byte, va, vb);
            let eq = a.mk_eq_typed(bytes, lhs, rhs);
            mk_lam(&mut a, 0, bytes, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let pba_nil = ref_core(core, &mut tp, lemmas.pol_bapp_nil)?;
        let pba_cons = ref_core(core, &mut tp, lemmas.pol_bapp_cons)?;
        let cons_b = tp.arena_mut().mk_const(C_CONS, vec![byte]);
        let p_nil = {
            let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
            let r_b = tp.refl(vb);
            let rw = tp.app2_eq(c_bapp, u_bnil, r_b);
            let rw_s = tp.sym(rw);
            let pbi = tp.inst_term(pba_nil, vec![(1, bytes, vb)]);
            let anil = append_nil_step(&mut tp, nl, byte, vb);
            let anil_s = tp.sym(anil);
            let eq = tp.trans_chain(&[rw_s, pbi, anil_s]);
            let bt = tp.beta(pred, nil_b);
            tp.eq_mp_rev(bt, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, byte);
            let vt = tp.arena_mut().mk_fvar(11, bytes);
            let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);
            let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let r_b = tp.refl(vb);
            let rw_bc = tp.app2_eq(c_bapp, u_bc, r_b);
            let rw_bc_s = tp.sym(rw_bc);
            let pbi = tp.inst_term(pba_cons, vec![(2, byte, vh), (0, bytes, vt), (1, bytes, vb)]);
            let bt_b = mk_app2(tp.arena_mut(), c_bapp, vt, vb);
            let u_bc2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, bt_b])?;
            let r_h = tp.refl(vh);
            let rw_c = tp.app2_eq(cons_b, r_h, ih);
            let acons = append_cons_step(&mut tp, nl, byte, vh, vt, vb);
            let acons_s = tp.sym(acons);
            let eq = tp.trans_chain(&[rw_bc_s, pbi, u_bc2, rw_c, acons_s]);
            let bt_c = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_c, eq);
            let d = tp.disch(l, ih_app, res);
            let f1 = tp.forall_intro(l, 11, bytes, d);
            tp.forall_intro(l, 10, byte, f1)
        };
        let all = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, va);
        admit_tp(core, &tp, "kp_pol_bapp_eq_append")?
    };

    // 3. `list_len_append`: `⊢ C_LIST_LEN ['0] (C_APPEND a b) = C_LIST_LEN a + C_LIST_LEN b`
    let list_len_append = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(&mut a, tv0);
        let va = a.mk_fvar(0, ltv0);
        let vb = a.mk_fvar(1, ltv0);
        let pred = {
            let ab = mk_append(&mut a, tv0, va, vb);
            let lhs = mk_list_len(&mut a, tv0, ab);
            let la = mk_list_len(&mut a, tv0, va);
            let lb = mk_list_len(&mut a, tv0, vb);
            let rhs = mk_nat_add(&mut a, la, lb);
            let eq = a.mk_eq_typed(nat, lhs, rhs);
            mk_lam(&mut a, 0, ltv0, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let asuc = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tv0]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let lb = mk_list_len(tp.arena_mut(), tv0, vb);
        let p_nil = {
            let anil = append_nil_step(&mut tp, nl, tv0, vb);
            let e1 = tp.app_eq(len_c, anil);
            let az_i = tp.inst_term(az, vec![(0, nat, lb)]);
            let az_s = tp.sym(az_i);
            let ln_s = tp.sym(ln_nil);
            let r_lb = tp.refl(lb);
            let e2 = tp.app2_eq(add_c, ln_s, r_lb);
            let eq = tp.trans_chain(&[e1, az_s, e2]);
            let bt = tp.beta(pred, nil0);
            tp.eq_mp_rev(bt, eq)
        };
        let p_cons = {
            let vh = tp.arena_mut().mk_fvar(10, tv0);
            let vt = tp.arena_mut().mk_fvar(11, ltv0);
            let c_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
            let ih_app = tp.arena_mut().mk_app(pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);
            let acons = append_cons_step(&mut tp, nl, tv0, vh, vt, vb);
            let e1 = tp.app_eq(len_c, acons);
            let tb = mk_append(tp.arena_mut(), tv0, vt, vb);
            let lc1 = tp.inst_term(ln_cons, vec![(0, tv0, vh), (1, ltv0, tb)]);
            let s_ih = tp.app_eq(suc_c, ih);
            let lt = mk_list_len(tp.arena_mut(), tv0, vt);
            let as_i = tp.inst_term(asuc, vec![(0, nat, lt), (1, nat, lb)]);
            let as_s = tp.sym(as_i);
            let lc2 = tp.inst_term(ln_cons, vec![(0, tv0, vh), (1, ltv0, vt)]);
            let lc2_s = tp.sym(lc2);
            let r_lb = tp.refl(lb);
            let e2 = tp.app2_eq(add_c, lc2_s, r_lb);
            let eq = tp.trans_chain(&[e1, lc1, s_ih, as_s, e2]);
            let bt_c = tp.beta(pred, c_ht);
            let res = tp.eq_mp_rev(bt_c, eq);
            let d = tp.disch(l, ih_app, res);
            let f1 = tp.forall_intro(l, 11, ltv0, d);
            tp.forall_intro(l, 10, tv0, f1)
        };
        let all = list_induction_step(&mut tp, nl, tv0, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all, va);
        admit_tp(core, &tp, "kp_list_len_append")?
    };

    // 4. `list_split_at`: `⊢ C_NAT_LE n (C_LIST_LEN ['0] xs) ==> ∃a b. xs = C_APPEND a b /\ C_LIST_LEN a = n`
    let list_split_at = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let tv0 = a.ty_var(0);
        let ltv0 = ty_list(&mut a, tv0);
        let vn = a.mk_fvar(0, nat);
        let vxs = a.mk_fvar(1, ltv0);
        let va = a.mk_fvar(2, ltv0);
        let vb = a.mk_fvar(3, ltv0);
        let mk_goal = |ar: &mut HolArena, n_tm: TermId, xs_tm: TermId| -> TermId {
            let ab = mk_append(ar, tv0, va, vb);
            let e1 = ar.mk_eq_typed(ltv0, xs_tm, ab);
            let la = mk_list_len(ar, tv0, va);
            let e2 = ar.mk_eq_typed(nat, la, n_tm);
            let cj = mk_c_and(ar, e1, e2);
            let ex_b = mk_c_exists(ar, 3, ltv0, cj);
            mk_c_exists(ar, 2, ltv0, ex_b)
        };
        let pred_n = {
            let lxs = mk_list_len(&mut a, tv0, vxs);
            let h = mk_nat_le(&mut a, vn, lxs);
            let g = mk_goal(&mut a, vn, vxs);
            let imp = mk_c_imp(&mut a, h, g);
            let fa = mk_c_forall(&mut a, 1, ltv0, imp);
            mk_lam(&mut a, 0, nat, fa)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil0 = mk_nil(tp.arena_mut(), tv0);
        let nz = mk_nat_zero(tp.arena_mut());
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let not_lt_z = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
        let asuc = ref_core(core, &mut tp, prov.nat_add_suc)?;

        // Base `n = 0`: witness `a = NIL`, `b = xs`
        let p0 = {
            let lxs = mk_list_len(tp.arena_mut(), tv0, vxs);
            let h = mk_nat_le(tp.arena_mut(), nz, lxs);
            let anil = append_nil_step(&mut tp, nl, tv0, vxs);
            let e1 = tp.sym(anil);
            let cj = tp.conj(l, e1, ln_nil);
            let ex_b = {
                let ab = mk_append(tp.arena_mut(), tv0, nil0, vb);
                let g1 = tp.arena_mut().mk_eq_typed(ltv0, vxs, ab);
                let l0 = mk_list_len(tp.arena_mut(), tv0, nil0);
                let g2 = tp.arena_mut().mk_eq_typed(nat, l0, nz);
                let body = mk_c_and(tp.arena_mut(), g1, g2);
                let lam_b = mk_lam(tp.arena_mut(), 3, ltv0, body);
                tp.exists_intro(l, ltv0, lam_b, vxs, cj)
            };
            let ex_a = {
                let ab = mk_append(tp.arena_mut(), tv0, va, vb);
                let g1 = tp.arena_mut().mk_eq_typed(ltv0, vxs, ab);
                let la = mk_list_len(tp.arena_mut(), tv0, va);
                let g2 = tp.arena_mut().mk_eq_typed(nat, la, nz);
                let cj_g = mk_c_and(tp.arena_mut(), g1, g2);
                let body = mk_c_exists(tp.arena_mut(), 3, ltv0, cj_g);
                let lam_a = mk_lam(tp.arena_mut(), 2, ltv0, body);
                tp.exists_intro(l, ltv0, lam_a, nil0, ex_b)
            };
            let d = tp.disch(l, h, ex_a);
            let fa = tp.forall_intro(l, 1, ltv0, d);
            let bt = tp.beta(pred_n, nz);
            tp.eq_mp_rev(bt, fa)
        };

        // Step `n -> S n`: list induction on `xs`
        let ps = {
            let vk = tp.arena_mut().mk_fvar(10, nat);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let ih_app = tp.arena_mut().mk_app(pred_n, vk);
            let a_ih = tp.assume(ih_app);
            let bt_k = tp.beta(pred_n, vk);
            let ih = tp.eq_mp(bt_k, a_ih);
            let pred_xs = {
                let lxs = mk_list_len(tp.arena_mut(), tv0, vxs);
                let h = mk_nat_le(tp.arena_mut(), sk, lxs);
                let g = mk_goal(tp.arena_mut(), sk, vxs);
                let imp = mk_c_imp(tp.arena_mut(), h, g);
                mk_lam(tp.arena_mut(), 1, ltv0, imp)
            };
            // `xs = NIL`: `S k <= 0` contradicts `nat_not_lt_zero`
            let px_nil = {
                let lnil = mk_list_len(tp.arena_mut(), tv0, nil0);
                let h = mk_nat_le(tp.arena_mut(), sk, lnil);
                let a_h = tp.assume(h);
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let r_sk = tp.refl(sk);
                let rw = tp.app2_eq(le_c, r_sk, ln_nil);
                let sk_le_0 = tp.eq_mp(rw, a_h);
                let u_lt = unfold_const_app(core, &mut tp, C_NAT_LT, &[], &[vk, nz])?;
                let k_lt_0 = tp.eq_mp_rev(u_lt, sk_le_0);
                let nlt = tp.inst_term(not_lt_z, vec![(0, nat, vk)]);
                let fls = tp.not_elim(l, nlt, k_lt_0);
                let g = mk_goal(tp.arena_mut(), sk, nil0);
                let res = tp.false_elim(l, fls, g);
                let d = tp.disch(l, h, res);
                let bt = tp.beta(pred_xs, nil0);
                tp.eq_mp_rev(bt, d)
            };
            // `xs = CONS h t`: `S k <= S (len t)` -> `k <= len t` -> IH on `t`
            let px_cons = {
                let vh = tp.arena_mut().mk_fvar(11, tv0);
                let vt = tp.arena_mut().mk_fvar(12, ltv0);
                let c_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
                let l_ht = mk_list_len(tp.arena_mut(), tv0, c_ht);
                let h_le = mk_nat_le(tp.arena_mut(), sk, l_ht);
                let a_hle = tp.assume(h_le);
                let lc = tp.inst_term(ln_cons, vec![(0, tv0, vh), (1, ltv0, vt)]);
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let r_sk = tp.refl(sk);
                let rw_le = tp.app2_eq(le_c, r_sk, lc);
                let sk_le_slt = tp.eq_mp(rw_le, a_hle);
                // Unfold `S k <= S (len t)` -> `∃d. S k + d = S (len t)` -> `k + d = len t` -> `k <= len t`
                let lt_t = mk_list_len(tp.arena_mut(), tv0, vt);
                let s_ltt = mk_nat_suc(tp.arena_mut(), lt_t);
                let u_le1 = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[sk, s_ltt])?;
                let ex_d = tp.eq_mp(u_le1, sk_le_slt);
                let vd = tp.arena_mut().mk_fvar(13, nat);
                let sk_d = mk_nat_add(tp.arena_mut(), sk, vd);
                let h_eq = tp.arena_mut().mk_eq_typed(nat, sk_d, s_ltt);
                let a_eq = tp.assume(h_eq);
                let as_i = tp.inst_term(asuc, vec![(0, nat, vk), (1, nat, vd)]);
                let as_s = tp.sym(as_i);
                let s_kd_eq = tp.trans(as_s, a_eq);
                let kd_eq = nat_suc_inj_step(&mut tp, nl, s_kd_eq)?;
                let k_le_t = {
                    let kd = mk_nat_add(tp.arena_mut(), vk, vd);
                    let body = tp.arena_mut().mk_eq_typed(nat, kd, lt_t);
                    let lam_d = mk_lam(tp.arena_mut(), 13, nat, body);
                    let ex_kd = tp.exists_intro(l, nat, lam_d, vd, kd_eq);
                    let u_le2 = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[vk, lt_t])?;
                    tp.eq_mp_rev(u_le2, ex_kd)
                };
                let k_le_t_clean = tp.exists_elim(l, ex_d, 13, nat, k_le_t);
                let ih_t = tp.forall_elim(l, ih, vt);
                let ex_ab = tp.mp(l, ih_t, k_le_t_clean);

                // Unpack `∃a b. t = a ++ b /\ len a = k`, repack `a' = CONS h a`, `b' = b`
                let va2 = tp.arena_mut().mk_fvar(14, ltv0);
                let vb2 = tp.arena_mut().mk_fvar(15, ltv0);
                let ab2 = mk_append(tp.arena_mut(), tv0, va2, vb2);
                let t_eq = tp.arena_mut().mk_eq_typed(ltv0, vt, ab2);
                let la2 = mk_list_len(tp.arena_mut(), tv0, va2);
                let la_eq = tp.arena_mut().mk_eq_typed(nat, la2, vk);
                let cj_tm = mk_c_and(tp.arena_mut(), t_eq, la_eq);
                let ex_b_tm = mk_c_exists(tp.arena_mut(), 15, ltv0, cj_tm);
                let a_ex_b = tp.assume(ex_b_tm);
                let a_cj = tp.assume(cj_tm);
                let eq_t = tp.conj_l(l, a_cj);
                let eq_la = tp.conj_r(l, a_cj);
                let cons_c = tp.arena_mut().mk_const(C_CONS, vec![tv0]);
                let r_h = tp.refl(vh);
                let e_ht1 = tp.app2_eq(cons_c, r_h, eq_t);
                let acons = append_cons_step(&mut tp, nl, tv0, vh, va2, vb2);
                let acons_s = tp.sym(acons);
                let eq_ht = tp.trans(e_ht1, acons_s);
                let lc_a = tp.inst_term(ln_cons, vec![(0, tv0, vh), (1, ltv0, va2)]);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let s_eq_la = tp.app_eq(suc_c, eq_la);
                let eq_len_ha = tp.trans(lc_a, s_eq_la);
                let cj_new = tp.conj(l, eq_ht, eq_len_ha);
                let c_ha = mk_cons(tp.arena_mut(), tv0, vh, va2);
                let ex_b_new = {
                    let ab = mk_append(tp.arena_mut(), tv0, c_ha, vb);
                    let g1 = tp.arena_mut().mk_eq_typed(ltv0, c_ht, ab);
                    let lha = mk_list_len(tp.arena_mut(), tv0, c_ha);
                    let g2 = tp.arena_mut().mk_eq_typed(nat, lha, sk);
                    let body = mk_c_and(tp.arena_mut(), g1, g2);
                    let lam_b = mk_lam(tp.arena_mut(), 3, ltv0, body);
                    tp.exists_intro(l, ltv0, lam_b, vb2, cj_new)
                };
                let ex_a_new = {
                    let ab = mk_append(tp.arena_mut(), tv0, va, vb);
                    let g1 = tp.arena_mut().mk_eq_typed(ltv0, c_ht, ab);
                    let la = mk_list_len(tp.arena_mut(), tv0, va);
                    let g2 = tp.arena_mut().mk_eq_typed(nat, la, sk);
                    let cj_g = mk_c_and(tp.arena_mut(), g1, g2);
                let body = mk_c_exists(tp.arena_mut(), 3, ltv0, cj_g);
                    let lam_a = mk_lam(tp.arena_mut(), 2, ltv0, body);
                    tp.exists_intro(l, ltv0, lam_a, c_ha, ex_b_new)
                };
                let e_b = tp.exists_elim(l, a_ex_b, 15, ltv0, ex_a_new);
                let e_a = tp.exists_elim(l, ex_ab, 14, ltv0, e_b);
                let d_le = tp.disch(l, h_le, e_a);
                let bt_c = tp.beta(pred_xs, c_ht);
                let res_c = tp.eq_mp_rev(bt_c, d_le);
                let ih_xs = tp.arena_mut().mk_app(pred_xs, vt);
                let d_ih = tp.disch(l, ih_xs, res_c);
                let f1 = tp.forall_intro(l, 12, ltv0, d_ih);
                tp.forall_intro(l, 11, tv0, f1)
            };
            let all_xs = list_induction_step(&mut tp, nl, tv0, pred_xs, px_nil, px_cons);
            let bt_s = tp.beta(pred_n, sk);
            let res_s = tp.eq_mp_rev(bt_s, all_xs);
            let d = tp.disch(l, ih_app, res_s);
            tp.forall_intro(l, 10, nat, d)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred_n, p0, ps);
        let p_n = tp.forall_elim(l, all_n, vn);
        let _ = tp.forall_elim(l, p_n, vxs);
        admit_tp(core, &tp, "kp_list_split_at")?
    };

    // 5. `b2ns_bslice_eq`:
    //    `⊢ C_NAT_LE (off + len) (C_LIST_LEN bs) ==> C_KP_B2NS (C_POL_BSLICE bs off len) = C_KP_TAKE (C_KP_DROP (C_KP_B2NS bs) off) len`
    let b2ns_bslice_eq = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let vbs = a.mk_fvar(0, bytes);
        let voff = a.mk_fvar(1, nat);
        let vlen = a.mk_fvar(2, nat);
        let off_len = mk_nat_add(&mut a, voff, vlen);
        let lbs = mk_list_len(&mut a, byte, vbs);
        let h_bnd = mk_nat_le(&mut a, off_len, lbs);
        let mut tp = TheoryProof::new(&mut a);
        let a_bnd = tp.assume(h_bnd);
        let split_b = {
            let r = ref_core(core, &mut tp, list_split_at)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let len_app_b = {
            let r = ref_core(core, &mut tp, list_len_append)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
        let add_assoc = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let add_cancel = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
        let pbl_eq = ref_core(core, &mut tp, pol_blen_eq_len)?;
        let pba_eq = ref_core(core, &mut tp, pol_bapp_eq_append)?;
        let bsl_intro = ref_core(core, &mut tp, lemmas.pol_bslice_intro)?;
        let b2n_len = ref_core(core, &mut tp, bridge.b2ns_len)?;
        let b2n_app = ref_core(core, &mut tp, bridge.b2ns_append)?;
        let dr_app = {
            let r = ref_core(core, &mut tp, bridge.drop_append_exact)?;
            tp.inst_type(r, vec![(0, nat)])
        };
        let tk_app = {
            let r = ref_core(core, &mut tp, bridge.take_append_exact)?;
            tp.inst_type(r, vec![(0, nat)])
        };

        // `off <= off + len <= len bs` -> split `bs = va ++ vrest` with `len va = off`
        let off_le_ol = {
            let refl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let r_off = tp.inst_term(refl_r, vec![(0, nat, voff)]);
            let ar_i = tp.inst_term(le_add_r, vec![(0, nat, voff), (1, nat, voff), (2, nat, vlen)]);
            tp.mp(l, ar_i, r_off)
        };
        let tr_i = tp.inst_term(le_tr, vec![(0, nat, voff), (1, nat, off_len), (2, nat, lbs)]);
        let off_le_lbs = tp.mp_many(l, tr_i, &[off_le_ol, a_bnd]);
        let sp1 = tp.inst_term(split_b, vec![(0, nat, voff), (1, bytes, vbs)]);
        let ex1 = tp.mp(l, sp1, off_le_lbs);

        let va = tp.arena_mut().mk_fvar(10, bytes);
        let vrest = tp.arena_mut().mk_fvar(11, bytes);
        let a_rest = mk_append(tp.arena_mut(), byte, va, vrest);
        let h1_eq = tp.arena_mut().mk_eq_typed(bytes, vbs, a_rest);
        let la = mk_list_len(tp.arena_mut(), byte, va);
        let h1_len = tp.arena_mut().mk_eq_typed(nat, la, voff);
        let h1_cj = mk_c_and(tp.arena_mut(), h1_eq, h1_len);
        let h1_exr = mk_c_exists(tp.arena_mut(), 11, bytes, h1_cj);
        let a_exr = tp.assume(h1_exr);
        let a_cj1 = tp.assume(h1_cj);
        let bs_eq_ar = tp.conj_l(l, a_cj1);
        let la_eq_off = tp.conj_r(l, a_cj1);

        // From `off + len <= len bs = off + len rest`, deduce `len <= len rest`
        let lrest = mk_list_len(tp.arena_mut(), byte, vrest);
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let e_lbs1 = tp.app_eq(len_c, bs_eq_ar);
        let e_lbs2 = tp.inst_term(len_app_b, vec![(0, bytes, va), (1, bytes, vrest)]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_lrest = tp.refl(lrest);
        let e_lbs3 = tp.app2_eq(add_c, la_eq_off, r_lrest);
        let lbs_eq = tp.trans_chain(&[e_lbs1, e_lbs2, e_lbs3]);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let r_ol = tp.refl(off_len);
        let rw_bnd = tp.app2_eq(le_c, r_ol, lbs_eq);
        let ol_le_or = tp.eq_mp(rw_bnd, a_bnd);
        let off_lrest = mk_nat_add(tp.arena_mut(), voff, lrest);
        let u_le = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[off_len, off_lrest])?;
        let ex_d = tp.eq_mp(u_le, ol_le_or);
        let vd = tp.arena_mut().mk_fvar(12, nat);
        let ol_d = mk_nat_add(tp.arena_mut(), off_len, vd);
        let h_d = tp.arena_mut().mk_eq_typed(nat, ol_d, off_lrest);
        let a_d = tp.assume(h_d);
        let aa = tp.inst_term(add_assoc, vec![(0, nat, voff), (1, nat, vlen), (2, nat, vd)]);
        let aa_s = tp.sym(aa);
        let eq_o_ld = tp.trans(aa_s, a_d);
        let ld = mk_nat_add(tp.arena_mut(), vlen, vd);
        let ac_i = tp.inst_term(add_cancel, vec![(0, nat, voff), (1, nat, ld), (2, nat, lrest)]);
        let ld_eq_lr = tp.mp(l, ac_i, eq_o_ld);
        let len_le_lr_inner = {
            let body = tp.arena_mut().mk_eq_typed(nat, ld, lrest);
            let lam_d = mk_lam(tp.arena_mut(), 12, nat, body);
            let ex_ld = tp.exists_intro(l, nat, lam_d, vd, ld_eq_lr);
            let u_le2 = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[vlen, lrest])?;
            tp.eq_mp_rev(u_le2, ex_ld)
        };
        let len_le_lr = tp.exists_elim(l, ex_d, 12, nat, len_le_lr_inner);

        // Split `vrest = vb ++ vc` with `len vb = len`
        let sp2 = tp.inst_term(split_b, vec![(0, nat, vlen), (1, bytes, vrest)]);
        let ex2 = tp.mp(l, sp2, len_le_lr);
        let vb = tp.arena_mut().mk_fvar(13, bytes);
        let vc = tp.arena_mut().mk_fvar(14, bytes);
        let bc = mk_append(tp.arena_mut(), byte, vb, vc);
        let h2_eq = tp.arena_mut().mk_eq_typed(bytes, vrest, bc);
        let lb = mk_list_len(tp.arena_mut(), byte, vb);
        let h2_len = tp.arena_mut().mk_eq_typed(nat, lb, vlen);
        let h2_cj = mk_c_and(tp.arena_mut(), h2_eq, h2_len);
        let h2_exc = mk_c_exists(tp.arena_mut(), 14, bytes, h2_cj);
        let a_exc = tp.assume(h2_exc);
        let a_cj2 = tp.assume(h2_cj);
        let rest_eq_bc = tp.conj_l(l, a_cj2);
        let lb_eq_len = tp.conj_r(l, a_cj2);

        // Now `bs = C_POL_BAPP va (C_POL_BAPP vb vc)` with `C_POL_BLEN va = voff` and `C_POL_BLEN vb = vlen`
        let c_bapp = tp.arena_mut().mk_const0(C_POL_BAPP);
        let c_bsl = tp.arena_mut().mk_const0(C_POL_BSLICE);
        let c_b2ns = tp.arena_mut().mk_const0(C_KP_B2NS);
        let p_bc = tp.inst_term(pba_eq, vec![(0, bytes, vb), (1, bytes, vc)]);
        let bapp_bc = mk_app2(tp.arena_mut(), c_bapp, vb, vc);
        let p_abc = tp.inst_term(pba_eq, vec![(0, bytes, va), (1, bytes, bapp_bc)]);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let r_va = tp.refl(va);
        let e_bs1 = tp.app2_eq(app_c, r_va, rest_eq_bc);
        let p_bc_s = tp.sym(p_bc);
        let e_bs2 = tp.app2_eq(app_c, r_va, p_bc_s);
        let p_abc_s = tp.sym(p_abc);
        let bs_eq_pol = tp.trans_chain(&[bs_eq_ar, e_bs1, e_bs2, p_abc_s]);

        let blen_a = tp.inst_term(pbl_eq, vec![(0, bytes, va)]);
        let blen_a_eq_off = tp.trans(blen_a, la_eq_off);
        let blen_b = tp.inst_term(pbl_eq, vec![(0, bytes, vb)]);
        let blen_b_eq_len = tp.trans(blen_b, lb_eq_len);

        let bsl_i = tp.inst_term(
            bsl_intro,
            vec![
                (0, bytes, vbs),
                (1, nat, voff),
                (2, nat, vlen),
                (3, bytes, vb),
                (4, bytes, va),
                (5, bytes, vc),
            ],
        );
        let bs_eq_pol_s = tp.sym(bs_eq_pol);
        let bsl_eq_vb = tp.mp_many(l, bsl_i, &[blen_a_eq_off, blen_b_eq_len, bs_eq_pol_s]);
        let _ = c_bsl;
        let lhs_eq = tp.app_eq(c_b2ns, bsl_eq_vb); // b2ns (bslice bs off len) = b2ns vb

        // RHS: `take (drop (b2ns bs) off) len = b2ns vb`
        let b2_bs_eq = tp.app_eq(c_b2ns, bs_eq_pol);
        let b2_a_bc = tp.inst_term(b2n_app, vec![(0, bytes, va), (1, bytes, bapp_bc)]);
        let b2_bc = tp.inst_term(b2n_app, vec![(0, bytes, vb), (1, bytes, vc)]);
        let app_n = tp.arena_mut().mk_const(C_APPEND, vec![nat]);
        let na = tp.arena_mut().mk_app(c_b2ns, va);
        let nb = tp.arena_mut().mk_app(c_b2ns, vb);
        let nc = tp.arena_mut().mk_app(c_b2ns, vc);
        let r_na = tp.refl(na);
        let rw_b2bc = tp.app2_eq(app_n, r_na, b2_bc);
        let b2_bs_full = tp.trans_chain(&[b2_bs_eq, b2_a_bc, rw_b2bc]);

        let lna_eq_off = {
            let s1 = tp.inst_term(b2n_len, vec![(0, bytes, va)]);
            tp.trans(s1, blen_a_eq_off)
        };
        let lnb_eq_len = {
            let s1 = tp.inst_term(b2n_len, vec![(0, bytes, vb)]);
            tp.trans(s1, blen_b_eq_len)
        };
        let c_dr = tp.arena_mut().mk_const(C_KP_DROP, vec![nat]);
        let c_tk = tp.arena_mut().mk_const(C_KP_TAKE, vec![nat]);
        let lna_s = tp.sym(lna_eq_off);
        let rw_dr = tp.app2_eq(c_dr, b2_bs_full, lna_s);
        let nb_nc = mk_append(tp.arena_mut(), nat, nb, nc);
        let dr_i = tp.inst_term(dr_app, vec![(0, lnat, na), (1, lnat, nb_nc)]);
        let dr_eq = tp.trans(rw_dr, dr_i);
        let lnb_s = tp.sym(lnb_eq_len);
        let rw_tk = tp.app2_eq(c_tk, dr_eq, lnb_s);
        let tk_i = tp.inst_term(tk_app, vec![(0, lnat, nb), (1, lnat, nc)]);
        let rhs_eq = tp.trans(rw_tk, tk_i);
        let rhs_eq_s = tp.sym(rhs_eq);
        let eq_final = tp.trans(lhs_eq, rhs_eq_s);

        let e_c = tp.exists_elim(l, a_exc, 14, bytes, eq_final);
        let e_b = tp.exists_elim(l, ex2, 13, bytes, e_c);
        let e_r = tp.exists_elim(l, a_exr, 11, bytes, e_b);
        let e_a = tp.exists_elim(l, ex1, 10, bytes, e_r);
        let _ = tp.disch(l, h_bnd, e_a);
        admit_tp(core, &tp, "kp_b2ns_bslice_eq")?
    };

    Ok(PolicySliceBridge {
        pol_blen_eq_len,
        pol_bapp_eq_append,
        list_len_append,
        list_split_at,
        b2ns_bslice_eq,
    })
}

/// Exact `0x07` `read_le64` bridge connecting `specs/policy/policy_laws.hol`
/// `C_POL_READ_LE64` (`0x301A_0036`) to `C_KP_LE64 (C_KP_TAKE (C_KP_DROP (C_KP_B2NS bs) off) 8)`.
#[derive(Debug, Clone)]
pub struct PolicyLe64Bridge {
    pub nat_mul_add_distrib: Hash,
    pub nat_mul_assoc: Hash,
    pub pol_n8_eq: Hash,
    pub pol_n65536_eq: Hash,
    pub le64_8_bytes_eq: Hash,
    pub b2ns_read_le64_eq: Hash,
}

pub fn admit_policy_le64_bridge(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
    kctx: &KPolicyCtx,
    narith: &PolicyNatArith,
    sbridge: &PolicySliceBridge,
) -> Result<PolicyLe64Bridge, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `nat_mul_add_distrib`: `⊢ a * (b + c) = a * b + a * c`
    let nat_mul_add_distrib = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let pred = {
            let bc = mk_nat_add(&mut a, vb, vc);
            let lhs = mk_nat_mul(&mut a, va, bc);
            let ab = mk_nat_mul(&mut a, va, vb);
            let ac = mk_nat_mul(&mut a, va, vc);
            let rhs = mk_nat_add(&mut a, ab, ac);
            let eq = a.mk_eq_typed(nat, lhs, rhs);
            mk_lam(&mut a, 0, nat, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nz = mk_nat_zero(tp.arena_mut());
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let bc = mk_nat_add(tp.arena_mut(), vb, vc);
        let p0 = {
            let e1 = tp.inst_term(mz, vec![(0, nat, bc)]);
            let e2 = tp.inst_term(az, vec![(0, nat, nz)]);
            let e2_s = tp.sym(e2);
            let mzb = tp.inst_term(mz, vec![(0, nat, vb)]);
            let mzc = tp.inst_term(mz, vec![(0, nat, vc)]);
            let mzb_s = tp.sym(mzb);
            let mzc_s = tp.sym(mzc);
            let e3 = tp.app2_eq(add_c, mzb_s, mzc_s);
            let eq = tp.trans_chain(&[e1, e2_s, e3]);
            let bt = tp.beta(pred, nz);
            tp.eq_mp_rev(bt, eq)
        };
        let ps = {
            let vn = tp.arena_mut().mk_fvar(10, nat);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let ih_app = tp.arena_mut().mk_app(pred, vn);
            let a_ih = tp.assume(ih_app);
            let bt_n = tp.beta(pred, vn);
            let ih = tp.eq_mp(bt_n, a_ih);
            let nb = mk_nat_mul(tp.arena_mut(), vn, vb);
            let nc = mk_nat_mul(tp.arena_mut(), vn, vc);
            let nb_nc = mk_nat_add(tp.arena_mut(), nb, nc);
            // `(S n)*(b+c) = (b+c) + (n*b + n*c) = (b + n*b) + (c + n*c)`
            let e1 = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, bc)]);
            let r_bc = tp.refl(bc);
            let e2 = tp.app2_eq(add_c, r_bc, ih);
            // `(b+c) + (nb+nc) = b + (c + (nb+nc))`
            let a1 = tp.inst_term(aa, vec![(0, nat, vb), (1, nat, vc), (2, nat, nb_nc)]);
            // `c + (nb+nc) = (c+nb) + nc = (nb+c) + nc = nb + (c+nc)`
            let a2 = tp.inst_term(aa, vec![(0, nat, vc), (1, nat, nb), (2, nat, nc)]);
            let a2_s = tp.sym(a2);
            let cm = tp.inst_term(ac, vec![(0, nat, vc), (1, nat, nb)]);
            let r_nc = tp.refl(nc);
            let cm_rw = tp.app2_eq(add_c, cm, r_nc);
            let a3 = tp.inst_term(aa, vec![(0, nat, nb), (1, nat, vc), (2, nat, nc)]);
            let mid1 = tp.trans_chain(&[a2_s, cm_rw, a3]);
            let r_vb = tp.refl(vb);
            let e3 = tp.app2_eq(add_c, r_vb, mid1);
            let c_nc = mk_nat_add(tp.arena_mut(), vc, nc);
            let a4 = tp.inst_term(aa, vec![(0, nat, vb), (1, nat, nb), (2, nat, c_nc)]);
            let a4_s = tp.sym(a4);
            let ms_b = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, vb)]);
            let ms_c = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, vc)]);
            let ms_bs = tp.sym(ms_b);
            let ms_cs = tp.sym(ms_c);
            let e4 = tp.app2_eq(add_c, ms_bs, ms_cs);
            let eq = tp.trans_chain(&[e1, e2, a1, e3, a4_s, e4]);
            let bt_s = tp.beta(pred, sn);
            let res = tp.eq_mp_rev(bt_s, eq);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 10, nat, d)
        };
        let all = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all, va);
        admit_tp(core, &tp, "kp_nat_mul_add_distrib")?
    };

    // 2. `nat_mul_assoc`: `⊢ (a * b) * c = a * (b * c)`
    let nat_mul_assoc = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let pred = {
            let ab = mk_nat_mul(&mut a, va, vb);
            let lhs = mk_nat_mul(&mut a, ab, vc);
            let bc = mk_nat_mul(&mut a, vb, vc);
            let rhs = mk_nat_mul(&mut a, va, bc);
            let eq = a.mk_eq_typed(nat, lhs, rhs);
            mk_lam(&mut a, 0, nat, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nz = mk_nat_zero(tp.arena_mut());
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let bc = mk_nat_mul(tp.arena_mut(), vb, vc);
        // Right distributivity `(x + y) * z = x * z + y * z` via induction on `x`
        let rdist = {
            let vx = tp.arena_mut().mk_fvar(20, nat);
            let vy = tp.arena_mut().mk_fvar(21, nat);
            let vz = tp.arena_mut().mk_fvar(22, nat);
            let p_x = {
                let xy = mk_nat_add(tp.arena_mut(), vx, vy);
                let lhs = mk_nat_mul(tp.arena_mut(), xy, vz);
                let xz = mk_nat_mul(tp.arena_mut(), vx, vz);
                let yz = mk_nat_mul(tp.arena_mut(), vy, vz);
                let rhs = mk_nat_add(tp.arena_mut(), xz, yz);
                let eq = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
                mk_lam(tp.arena_mut(), 20, nat, eq)
            };
            let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
            let asuc = ref_core(core, &mut tp, prov.nat_add_suc)?;
            let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
            let r_vz = tp.refl(vz);
            let pz = {
                let e1 = tp.inst_term(az, vec![(0, nat, vy)]);
                let e2 = tp.app2_eq(mul_c, e1, r_vz);
                let yz = mk_nat_mul(tp.arena_mut(), vy, vz);
                let az_yz = tp.inst_term(az, vec![(0, nat, yz)]);
                let az_s = tp.sym(az_yz);
                let mzz = tp.inst_term(mz, vec![(0, nat, vz)]);
                let mzz_s = tp.sym(mzz);
                let r_yz = tp.refl(yz);
                let e3 = tp.app2_eq(add_c, mzz_s, r_yz);
                let eq = tp.trans_chain(&[e2, az_s, e3]);
                let bt = tp.beta(p_x, nz);
                tp.eq_mp_rev(bt, eq)
            };
            let pst = {
                let vk = tp.arena_mut().mk_fvar(23, nat);
                let sk = mk_nat_suc(tp.arena_mut(), vk);
                let ih_app = tp.arena_mut().mk_app(p_x, vk);
                let a_ih = tp.assume(ih_app);
                let bt_k = tp.beta(p_x, vk);
                let ih = tp.eq_mp(bt_k, a_ih);
                let ky = mk_nat_add(tp.arena_mut(), vk, vy);
                let kz = mk_nat_mul(tp.arena_mut(), vk, vz);
                let yz = mk_nat_mul(tp.arena_mut(), vy, vz);
                let e1 = tp.inst_term(asuc, vec![(0, nat, vk), (1, nat, vy)]);
                let e2 = tp.app2_eq(mul_c, e1, r_vz);
                let e3 = tp.inst_term(ms, vec![(0, nat, ky), (1, nat, vz)]);
                let e4 = tp.app2_eq(add_c, r_vz, ih);
                let a1 = tp.inst_term(aa, vec![(0, nat, vz), (1, nat, kz), (2, nat, yz)]);
                let a1_s = tp.sym(a1);
                let ms_k = tp.inst_term(ms, vec![(0, nat, vk), (1, nat, vz)]);
                let ms_ks = tp.sym(ms_k);
                let r_yz = tp.refl(yz);
                let e5 = tp.app2_eq(add_c, ms_ks, r_yz);
                let eq = tp.trans_chain(&[e2, e3, e4, a1_s, e5]);
                let bt_s = tp.beta(p_x, sk);
                let res = tp.eq_mp_rev(bt_s, eq);
                let d = tp.disch(l, ih_app, res);
                tp.forall_intro(l, 23, nat, d)
            };
            let all_x = nat_induction_step(&mut tp, nl, p_x, pz, pst);
            tp.forall_elim(l, all_x, vx)
        };

        let p0 = {
            let e1 = tp.inst_term(mz, vec![(0, nat, vb)]);
            let r_vc = tp.refl(vc);
            let e2 = tp.app2_eq(mul_c, e1, r_vc);
            let e3 = tp.inst_term(mz, vec![(0, nat, vc)]);
            let e4 = tp.inst_term(mz, vec![(0, nat, bc)]);
            let e4_s = tp.sym(e4);
            let eq = tp.trans_chain(&[e2, e3, e4_s]);
            let bt = tp.beta(pred, nz);
            tp.eq_mp_rev(bt, eq)
        };
        let ps = {
            let vn = tp.arena_mut().mk_fvar(10, nat);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let ih_app = tp.arena_mut().mk_app(pred, vn);
            let a_ih = tp.assume(ih_app);
            let bt_n = tp.beta(pred, vn);
            let ih = tp.eq_mp(bt_n, a_ih);
            let nb = mk_nat_mul(tp.arena_mut(), vn, vb);
            let e1 = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, vb)]);
            let r_vc = tp.refl(vc);
            let e2 = tp.app2_eq(mul_c, e1, r_vc);
            let rd = tp.inst_term(rdist, vec![(20, nat, vb), (21, nat, nb), (22, nat, vc)]);
            let r_bc = tp.refl(bc);
            let e3 = tp.app2_eq(add_c, r_bc, ih);
            let ms_bc = tp.inst_term(ms, vec![(0, nat, vn), (1, nat, bc)]);
            let ms_bcs = tp.sym(ms_bc);
            let eq = tp.trans_chain(&[e2, rd, e3, ms_bcs]);
            let bt_s = tp.beta(pred, sn);
            let res = tp.eq_mp_rev(bt_s, eq);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 10, nat, d)
        };
        let all = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all, va);
        admit_tp(core, &tp, "kp_nat_mul_assoc")?
    };

    // 3. `pol_n8_eq`: `⊢ C_POL_N8 = mk_nat_lit(8)`
    let pol_n8_eq = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u_1d = unfold_const_app(core, &mut tp, C_POL_N8, &[], &[])?;
        let lo_tm = mk_byte_lit(tp.arena_mut(), 8);
        let hi_tm = mk_byte_lit(tp.arena_mut(), 0);
        let u16_r = ref_core(core, &mut tp, lemmas.pol_u16_le_eq)?;
        let u16_i = tp.inst_term(u16_r, vec![(0, byte, lo_tm), (1, byte, hi_tm)]);
        let b_lo = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, 8);
        let b_hi = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, 0);
        let p8 = ref_core(core, &mut tp, bundle.num.pow2_8_eq_num)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let m_rw = tp.app2_eq(mul_c, p8, b_hi);
        let m_val = crate::num_lemmas::prove_cf_mul(&mut tp, prov, &bundle.num, 256, 0);
        let m_eq = tp.trans(m_rw, m_val);
        let a_rw = tp.app2_eq(add_c, b_lo, m_eq);
        let a_val = crate::num_lemmas::prove_cf_add(&mut tp, prov, &bundle.num, 8, 0);
        let u8 = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 8);
        let u8_s = tp.sym(u8);
        let _ = tp.trans_chain(&[u_1d, u16_i, a_rw, a_val, u8_s]);
        admit_tp(core, &tp, "kp_pol_n8_eq")?
    };

    // 4. `pol_n65536_eq`: `⊢ C_POL_N65536 = C_POW2_8 * C_POW2_8`
    let pol_n65536_eq = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u_21 = unfold_const_app(core, &mut tp, C_POL_N65536, &[], &[])?;
        let ff_tm = mk_byte_lit(tp.arena_mut(), 0xFF);
        let u16_r = ref_core(core, &mut tp, lemmas.pol_u16_le_eq)?;
        let u16_i = tp.inst_term(u16_r, vec![(0, byte, ff_tm), (1, byte, ff_tm)]);
        let b_ff = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, 0xFF);
        let p8 = ref_core(core, &mut tp, bundle.num.pow2_8_eq_num)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let m_rw = tp.app2_eq(mul_c, p8, b_ff);
        let m_val = crate::num_lemmas::prove_cf_mul(&mut tp, prov, &bundle.num, 256, 255);
        let m_eq = tp.trans(m_rw, m_val);
        let a_rw = tp.app2_eq(add_c, b_ff, m_eq);
        let a_val = crate::num_lemmas::prove_cf_add(&mut tp, prov, &bundle.num, 255, 256 * 255);
        let e_65535 = tp.trans_chain(&[u16_i, a_rw, a_val]);
        let s_e = tp.app_eq(suc_c, e_65535);
        let s_val = crate::num_lemmas::prove_cf_suc(&mut tp, prov, &bundle.num, 65535);
        let p8_p8 = tp.app2_eq(mul_c, p8, p8);
        let m_65536 = crate::num_lemmas::prove_cf_mul(&mut tp, prov, &bundle.num, 256, 256);
        let p8_eq_65536 = tp.trans(p8_p8, m_65536);
        let p8_s = tp.sym(p8_eq_65536);
        let _ = tp.trans_chain(&[u_21, s_e, s_val, p8_s]);
        admit_tp(core, &tp, "kp_pol_n65536_eq")?
    };

    // 5. `le64_8_bytes_eq`:
    //    `⊢ C_POL_LE64_OF_8 [b0..b7] = C_KP_LE64 (C_KP_B2NS [b0..b7])`
    let le64_8_bytes_eq = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let bvars: Vec<TermId> = (0..8u32).map(|i| a.mk_fvar(i, byte)).collect();
        let bcons = a.mk_const0(C_BCONS);
        let bnil = a.mk_const0(C_BNIL);
        let mut bs8 = bnil;
        for &bv in bvars.iter().rev() {
            bs8 = mk_app2(&mut a, bcons, bv, bs8);
        }
        let mut tp = TheoryProof::new(&mut a);
        let p_l64 = ref_core(core, &mut tp, lemmas.pol_le64_of_8_eq)?;
        let u16_r = ref_core(core, &mut tp, lemmas.pol_u16_le_eq)?;
        let pa_eq = ref_core(core, &mut tp, narith.pol_add_eq)?;
        let pm_eq = ref_core(core, &mut tp, narith.pol_mul_eq)?;
        let n65536 = ref_core(core, &mut tp, pol_n65536_eq)?;
        let mdist = ref_core(core, &mut tp, nat_mul_add_distrib)?;
        let massoc = ref_core(core, &mut tp, nat_mul_assoc)?;
        let aassoc = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let l64_nil = ref_core(core, &mut tp, kctx.le64_nil)?;
        let l64_cons = ref_core(core, &mut tp, kctx.le64_cons)?;
        let b2n_nil = ref_core(core, &mut tp, kctx.b2ns_nil)?;

        let p256 = tp.arena_mut().mk_const0(C_POW2_8);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let nvars: Vec<TermId> = bvars
            .iter()
            .map(|&bv| mk_byte_to_nat(tp.arena_mut(), bv))
            .collect();

        // Helper: `u16_le(b_i, b_j) = n_i + 256 * n_j`
        let u16_of = |tp: &mut TheoryProof<'_>, i: usize, j: usize| -> Step {
            tp.inst_term(u16_r, vec![(0, byte, bvars[i]), (1, byte, bvars[j])])
        };
        // Helper: rewrite `(x + 256*y) + (256*256)*z = x + 256*(y + 256*z)`
        let norm_pair = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId, z: TermId| -> Step {
            let p256_y = mk_nat_mul(tp.arena_mut(), p256, y);
            let p256_z = mk_nat_mul(tp.arena_mut(), p256, z);
            let p65_tmp = mk_nat_mul(tp.arena_mut(), p256, p256);
            let p65_z = mk_nat_mul(tp.arena_mut(), p65_tmp, z);
            let e1 = tp.inst_term(aassoc, vec![(0, nat, x), (1, nat, p256_y), (2, nat, p65_z)]);
            let ma = tp.inst_term(massoc, vec![(0, nat, p256), (1, nat, p256), (2, nat, z)]);
            let r_x = tp.refl(x);
            let r_p256y = tp.refl(p256_y);
            let e2 = tp.app2_eq(add_c, r_p256y, ma);
            let md = tp.inst_term(mdist, vec![(0, nat, p256), (1, nat, y), (2, nat, p256_z)]);
            let md_s = tp.sym(md);
            let mid = tp.trans(e2, md_s);
            let e3 = tp.app2_eq(add_c, r_x, mid);
            tp.trans(e1, e3)
        };

        // Step A: unfold LHS via `pol_le64_of_8_eq`, replace `pol_add`/`pol_mul`/`pol_u16`/`65536`
        // `w0 + 65536*(w1 + 65536*(w2 + 65536*w3))`
        let u_w0 = u16_of(&mut tp, 0, 1);
        let u_w1 = u16_of(&mut tp, 2, 3);
        let u_w2 = u16_of(&mut tp, 4, 5);
        let u_w3 = u16_of(&mut tp, 6, 7);
        let w_tms: Vec<TermId> = [u_w0, u_w1, u_w2, u_w3]
            .iter()
            .map(|s| dest_eq_res(&tp, s.concl, "w").map(|(_, _, r)| r))
            .collect::<Result<Vec<_>, _>>()?;
        let p_w_tms: Vec<TermId> = [u_w0, u_w1, u_w2, u_w3]
            .iter()
            .map(|s| dest_eq_res(&tp, s.concl, "pw").map(|(_, l, _)| l))
            .collect::<Result<Vec<_>, _>>()?;
        let p65_pol = tp.arena_mut().mk_const0(C_POL_N65536);
        let p65_nat = mk_nat_mul(tp.arena_mut(), p256, p256);

        let c_pmul = tp.arena_mut().mk_const0(C_POL_MUL);
        let c_padd = tp.arena_mut().mk_const0(C_POL_ADD);
        // Innermost: `w2 + 65536*w3` -> `n4 + 256*(n5 + 256*(n6 + 256*n7))`
        let pol_m3 = mk_app2(tp.arena_mut(), c_pmul, p65_pol, p_w_tms[3]);
        let eq_m3 = {
            let e1 = tp.inst_term(pm_eq, vec![(0, nat, p65_pol), (1, nat, p_w_tms[3])]);
            let e2 = tp.app2_eq(mul_c, n65536, u_w3);
            tp.trans(e1, e2)
        };
        let pol_t3 = mk_app2(tp.arena_mut(), c_padd, p_w_tms[2], pol_m3);
        let eq_t3_raw = {
            let e1 = tp.inst_term(pa_eq, vec![(0, nat, p_w_tms[2]), (1, nat, pol_m3)]);
            let e2 = tp.app2_eq(add_c, u_w2, eq_m3);
            tp.trans(e1, e2)
        };
        let np3 = norm_pair(&mut tp, nvars[4], nvars[5], w_tms[3]);
        let eq_t3 = tp.trans(eq_t3_raw, np3);
        let (_, _, t3_rhs) = dest_eq_res(&tp, eq_t3.concl, "t3_rhs")?;

        // Middle: `w1 + 65536*t3`
        let pol_m2 = mk_app2(tp.arena_mut(), c_pmul, p65_pol, pol_t3);
        let eq_m2 = {
            let e1 = tp.inst_term(pm_eq, vec![(0, nat, p65_pol), (1, nat, pol_t3)]);
            let e2 = tp.app2_eq(mul_c, n65536, eq_t3);
            tp.trans(e1, e2)
        };
        let pol_t2 = mk_app2(tp.arena_mut(), c_padd, p_w_tms[1], pol_m2);
        let eq_t2_raw = {
            let e1 = tp.inst_term(pa_eq, vec![(0, nat, p_w_tms[1]), (1, nat, pol_m2)]);
            let e2 = tp.app2_eq(add_c, u_w1, eq_m2);
            tp.trans(e1, e2)
        };
        let np2 = norm_pair(&mut tp, nvars[2], nvars[3], t3_rhs);
        let eq_t2 = tp.trans(eq_t2_raw, np2);
        let (_, _, t2_rhs) = dest_eq_res(&tp, eq_t2.concl, "t2_rhs")?;

        // Outer: `w0 + 65536*t2`
        let pol_m1 = mk_app2(tp.arena_mut(), c_pmul, p65_pol, pol_t2);
        let eq_m1 = {
            let e1 = tp.inst_term(pm_eq, vec![(0, nat, p65_pol), (1, nat, pol_t2)]);
            let e2 = tp.app2_eq(mul_c, n65536, eq_t2);
            tp.trans(e1, e2)
        };
        let eq_t1_raw = {
            let e1 = tp.inst_term(pa_eq, vec![(0, nat, p_w_tms[0]), (1, nat, pol_m1)]);
            let e2 = tp.app2_eq(add_c, u_w0, eq_m1);
            tp.trans(e1, e2)
        };
        let np1 = norm_pair(&mut tp, nvars[0], nvars[1], t2_rhs);
        let eq_lhs = tp.trans_chain(&[p_l64, eq_t1_raw, np1]);
        let _ = p65_nat;

        // Step B: evaluate RHS `C_KP_LE64 (C_KP_B2NS [b0..b7])` down to the exact same Horner form
        // First evaluate `C_KP_B2NS [b0..b7] = [n0, ..., n7]`
        let c_b2ns = tp.arena_mut().mk_const0(C_KP_B2NS);
        let cons_n = tp.arena_mut().mk_const(C_CONS, vec![nat]);
        let fcons_b = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, byte), (1, lnat)])
        };
        let mut cur_bs = bnil;
        let mut cur_ns = mk_nil(tp.arena_mut(), nat);
        let mut b2n_eq = b2n_nil;
        for i in (0..8usize).rev() {
            let b_i = bvars[i];
            let n_i = nvars[i];
            let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[b_i, cur_bs])?;
            let rw_bc = tp.app_eq(c_b2ns, u_bc);
            let c_bi = mk_cons(tp.arena_mut(), byte, b_i, cur_bs);
            let u1 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[c_bi])?;
            let u2 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[cur_bs])?;
            let (_, _, ur) = dest_eq_res(&tp, u1.concl, "l64 b2n")?;
            let (r1, _) = dest_app_res(&tp, ur, "l64 b2n1")?;
            let (r2, s_fn) = dest_app_res(&tp, r1, "l64 b2n2")?;
            let (_, z_tm) = dest_app_res(&tp, r2, "l64 b2n3")?;
            let s_ty = {
                let t1 = tp.arena_mut().ty_fun(lnat, lnat);
                tp.arena_mut().ty_fun(byte, t1)
            };
            let fi = tp.inst_term(
                fcons_b,
                vec![(0, lnat, z_tm), (1, s_ty, s_fn), (2, byte, b_i), (3, bytes, cur_bs)],
            );
            let fold_t = mk_list_fold(tp.arena_mut(), byte, lnat, z_tm, s_fn, cur_bs);
            let bt = tp.beta_n(s_fn, &[b_i, fold_t]);
            let u2_s = tp.sym(u2);
            let r_ni = tp.refl(n_i);
            let u2_tr = tp.trans(u2_s, b2n_eq);
            let rw_c = tp.app2_eq(cons_n, r_ni, u2_tr);
            b2n_eq = tp.trans_chain(&[rw_bc, u1, fi, bt, rw_c]);
            cur_bs = mk_app2(tp.arena_mut(), bcons, b_i, cur_bs);
            cur_ns = mk_cons(tp.arena_mut(), nat, n_i, cur_ns);
        }

        // Now evaluate `C_KP_LE64 [n0..n7]` = `n0 + 256*(n1 + ... + 256*n7)`
        let c_le64 = tp.arena_mut().mk_const0(C_KP_LE64);
        let mut tails = vec![mk_nil(tp.arena_mut(), nat)];
        for i in (0..8usize).rev() {
            let prev = *tails.last().ok_or_else(|| "tails".to_string())?;
            tails.push(mk_cons(tp.arena_mut(), nat, nvars[i], prev));
        }
        // `tails[0] = NIL`, `tails[1] = [n7]`, ..., `tails[8] = [n0..n7]`
        // Base `C_KP_LE64 [n7] = n7 + 256*0 = n7`
        let mut le64_eval = {
            let s1 = tp.inst_term(l64_cons, vec![(0, nat, nvars[7]), (1, lnat, tails[0])]);
            let r_p256 = tp.refl(p256);
            let e_m = tp.app2_eq(mul_c, r_p256, l64_nil);
            let nz = mk_nat_zero(tp.arena_mut());
            let mz_i = {
                // `256 * 0 = 0` via `nat_mul_zero` + `nat_mul_comm`? Simpler: `prove_cf_mul` or `nat_mul_zero_r`!
                // Actually `C_POW2_8 * 0`: use `prove_cf_mul` on 256*0 -> `C_POW2_8 * 0 = 0`!
                let p8 = ref_core(core, &mut tp, bundle.num.pow2_8_eq_num)?;
                let z_eq = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 0);
                let rw = tp.app2_eq(mul_c, p8, z_eq);
                let mv = crate::num_lemmas::prove_cf_mul(&mut tp, prov, &bundle.num, 256, 0);
                let z_s = tp.sym(z_eq);
                let _ = (nz, mz);
                tp.trans_chain(&[rw, mv, z_s])
            };
            let m0 = tp.trans(e_m, mz_i);
            let r_n7 = tp.refl(nvars[7]);
            let a_rw = tp.app2_eq(add_c, r_n7, m0);
            let az_i = tp.inst_term(azr, vec![(0, nat, nvars[7])]);
            tp.trans_chain(&[s1, a_rw, az_i])
        };
        for (step, &tail_tm) in tails.iter().enumerate().take(8usize).skip(1) {
            let idx = 7 - step; // 6, 5, ..., 0
            let s1 = tp.inst_term(l64_cons, vec![(0, nat, nvars[idx]), (1, lnat, tail_tm)]);
            let r_p256 = tp.refl(p256);
            let m_rw = tp.app2_eq(mul_c, r_p256, le64_eval);
            let r_ni = tp.refl(nvars[idx]);
            let a_rw = tp.app2_eq(add_c, r_ni, m_rw);
            le64_eval = tp.trans(s1, a_rw);
        }
        let rw_b2n = tp.app_eq(c_le64, b2n_eq);
        let eq_rhs = tp.trans(rw_b2n, le64_eval);
        let eq_rhs_s = tp.sym(eq_rhs);
        let _ = tp.trans(eq_lhs, eq_rhs_s);
        let _ = (bs8, cur_ns);
        admit_tp(core, &tp, "kp_le64_8_bytes_eq")?
    };

    // 6. `b2ns_read_le64_eq`:
    //    `⊢ C_NAT_LE (off + 8) (C_LIST_LEN bs) ==> C_POL_READ_LE64 bs off = C_KP_LE64 (C_KP_TAKE (C_KP_DROP (C_KP_B2NS bs) off) 8)`
    let b2ns_read_le64_eq = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vbs = a.mk_fvar(0, bytes);
        let voff = a.mk_fvar(1, nat);
        let n8 = mk_nat_lit(&mut a, 8);
        let off8 = mk_nat_add(&mut a, voff, n8);
        let lbs = mk_list_len(&mut a, byte, vbs);
        let h_bnd = mk_nat_le(&mut a, off8, lbs);
        let mut tp = TheoryProof::new(&mut a);
        let a_bnd = tp.assume(h_bnd);

        // Unfold `C_POL_READ_LE64 vbs voff` = `C_POL_LE64_OF_8 (C_POL_BSLICE vbs voff C_POL_N8)`
        let u_r64 = unfold_const_app(core, &mut tp, C_POL_READ_LE64, &[], &[vbs, voff])?;
        let pn8 = ref_core(core, &mut tp, pol_n8_eq)?;
        let c_bsl = tp.arena_mut().mk_const0(C_POL_BSLICE);
        let c_l64_8 = tp.arena_mut().mk_const0(C_POL_LE64_OF_8);
        let r_vbs = tp.refl(vbs);
        let r_voff = tp.refl(voff);
        let rw_n8 = tp.app_many_eq(c_bsl, &[r_vbs, r_voff, pn8]);
        let rw_l64 = tp.app_eq(c_l64_8, rw_n8);
        let eq_1 = tp.trans(u_r64, rw_l64);

        // From `b2ns_bslice_eq` on `(vbs, voff, 8)`:
        // `b2ns (C_POL_BSLICE vbs voff 8) = C_KP_TAKE (C_KP_DROP (b2ns vbs) voff) 8`
        let bsl_eq_r = ref_core(core, &mut tp, sbridge.b2ns_bslice_eq)?;
        let bsl_i = tp.inst_term(bsl_eq_r, vec![(0, bytes, vbs), (1, nat, voff), (2, nat, n8)]);
        let b2n_bsl_eq = tp.mp(l, bsl_i, a_bnd);

        // Also `len (C_POL_BSLICE vbs voff 8) = 8`, so `C_POL_BSLICE vbs voff 8 = [b0..b7]`!
        // Prove `len (C_KP_TAKE (C_KP_DROP ... ) 8) = 8`? Even easier:
        // prove `∀xs:Bytes. len xs = 8 ==> C_POL_LE64_OF_8 xs = C_KP_LE64 (C_KP_B2NS xs)` by 8x `list_split_at`?
        // Actually, directly from `b2ns_bslice_eq`'s proof structure, we can prove `len (bslice bs off 8) = 8` via `list_split_at`!
        let bsl_tm = {
            let t1 = tp.arena_mut().mk_app(c_bsl, vbs);
            let t2 = tp.arena_mut().mk_app(t1, voff);
            tp.arena_mut().mk_app(t2, n8)
        };
        // Helper: `∀xs:List Byte. C_LIST_LEN xs = 8 ==> C_POL_LE64_OF_8 xs = C_KP_LE64 (C_KP_B2NS xs)`
        let le64_len8 = {
            let vxs = tp.arena_mut().mk_fvar(30, bytes);
            let lxs = mk_list_len(tp.arena_mut(), byte, vxs);
            let h_l8 = tp.arena_mut().mk_eq_typed(nat, lxs, n8);
            let a_l8 = tp.assume(h_l8);
            let ln_nil = {
                let r = ref_core(core, &mut tp, prov.list_len_nil)?;
                tp.inst_type(r, vec![(0, byte)])
            };
            let ln_cons = {
                let r = ref_core(core, &mut tp, prov.list_len_cons)?;
                tp.inst_type(r, vec![(0, byte)])
            };
            let l8_eq = ref_core(core, &mut tp, le64_8_bytes_eq)?;
            // `list_cases` helper: `∀ys:Bytes. ys = NIL \/ ∃h t. ys = CONS h t`
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let list_cases = {
                let vys = tp.arena_mut().mk_fvar(40, bytes);
                let vh = tp.arena_mut().mk_fvar(41, byte);
                let vt = tp.arena_mut().mk_fvar(42, bytes);
                let p_c = {
                    let e_nil = tp.arena_mut().mk_eq_typed(bytes, vys, nil_b);
                    let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
                    let e_c = tp.arena_mut().mk_eq_typed(bytes, vys, c_ht);
                    let ex_t = mk_c_exists(tp.arena_mut(), 42, bytes, e_c);
                    let ex_ht = mk_c_exists(tp.arena_mut(), 41, byte, ex_t);
                    let body = mk_c_or(tp.arena_mut(), e_nil, ex_ht);
                    mk_lam(tp.arena_mut(), 40, bytes, body)
                };
                let p_n = {
                    let r = tp.refl(nil_b);
                    let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
                    let e_c = tp.arena_mut().mk_eq_typed(bytes, nil_b, c_ht);
                    let ex_t = mk_c_exists(tp.arena_mut(), 42, bytes, e_c);
                    let ex_ht = mk_c_exists(tp.arena_mut(), 41, byte, ex_t);
                    let d = tp.or_intro_l(l, r, ex_ht);
                    let bt = tp.beta(p_c, nil_b);
                    tp.eq_mp_rev(bt, d)
                };
                let p_s = {
                    let vh2 = tp.arena_mut().mk_fvar(43, byte);
                    let vt2 = tp.arena_mut().mk_fvar(44, bytes);
                    let c_ht2 = mk_cons(tp.arena_mut(), byte, vh2, vt2);
                    let r = tp.refl(c_ht2);
                    let lam_t = {
                        let c_h2t = mk_cons(tp.arena_mut(), byte, vh2, vt);
                        let eq = tp.arena_mut().mk_eq_typed(bytes, c_ht2, c_h2t);
                        mk_lam(tp.arena_mut(), 42, bytes, eq)
                    };
                    let ex_t = tp.exists_intro(l, bytes, lam_t, vt2, r);
                    let lam_h = {
                        let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
                        let eq = tp.arena_mut().mk_eq_typed(bytes, c_ht2, c_ht);
                        let body = mk_c_exists(tp.arena_mut(), 42, bytes, eq);
                        mk_lam(tp.arena_mut(), 41, byte, body)
                    };
                    let ex_ht = tp.exists_intro(l, byte, lam_h, vh2, ex_t);
                    let e_nil = tp.arena_mut().mk_eq_typed(bytes, c_ht2, nil_b);
                    let d = tp.or_intro_r(l, e_nil, ex_ht);
                    let bt = tp.beta(p_c, c_ht2);
                    let res = tp.eq_mp_rev(bt, d);
                    let ih_t = tp.arena_mut().mk_app(p_c, vt2);
                    let d_ih = tp.disch(l, ih_t, res);
                    let f1 = tp.forall_intro(l, 44, bytes, d_ih);
                    tp.forall_intro(l, 43, byte, f1)
                };
                list_induction_step(&mut tp, nl, byte, p_c, p_n, p_s)
            };
            // Peel 8 elements off `vxs` using `list_cases`!
            let b_ids: [u32; 8] = [50, 51, 52, 53, 54, 55, 56, 57];
            let t_ids: [u32; 8] = [60, 61, 62, 63, 64, 65, 66, 67];
            let mut cur_ys = vxs;
            let mut cur_len_eq = a_l8;
            let mut peel_stack: Vec<(Step, TermId, u32, u32, Step, TermId)> = Vec::new();
            let mut eq_chain_steps: Vec<(u32, u32, Step)> = Vec::new();
            let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
            for k in 0..8usize {
                let rem = (8 - k) as u32;
                let n_rem = mk_nat_lit(tp.arena_mut(), rem);
                let cases_ys = tp.forall_elim(l, list_cases, cur_ys);
                let e_nil_tm = tp.arena_mut().mk_eq_typed(bytes, cur_ys, nil_b);
                let vh = tp.arena_mut().mk_fvar(b_ids[k], byte);
                let vt = tp.arena_mut().mk_fvar(t_ids[k], bytes);
                let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
                let e_cons_tm = tp.arena_mut().mk_eq_typed(bytes, cur_ys, c_ht);
                let ex_t_tm = mk_c_exists(tp.arena_mut(), t_ids[k], bytes, e_cons_tm);
                let ex_ht_tm = mk_c_exists(tp.arena_mut(), b_ids[k], byte, ex_t_tm);
                // Branch 1: `cur_ys = NIL` -> `0 = S (rem - 1)` contradiction!
                let b1_fls = {
                    let a_nil = tp.assume(e_nil_tm);
                    let e1 = tp.app_eq(len_c, a_nil);
                    let e2 = tp.trans(e1, ln_nil); // len cur_ys = 0
                    let e2_s = tp.sym(e2);
                    let z_eq_s = tp.trans(e2_s, cur_len_eq); // 0 = S (rem-1)
                    let s_eq_z = tp.sym(z_eq_s);
                    let pred_n = mk_nat_lit(tp.arena_mut(), rem - 1);
                    let neq = nat_suc_neq_zero_step(&mut tp, nl, pred_n);
                    tp.not_elim(l, neq, s_eq_z)
                };
                // Branch 2: `cur_ys = CONS vh vt` -> `len vt = rem - 1`
                let a_cons = tp.assume(e_cons_tm);
                let e1 = tp.app_eq(len_c, a_cons);
                let lc = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vt)]);
                let e2 = tp.trans(e1, lc); // len cur_ys = S (len vt)
                let e2_s = tp.sym(e2);
                let s_eq = tp.trans(e2_s, cur_len_eq); // S (len vt) = S (rem-1)
                let next_len_eq = nat_suc_inj_step(&mut tp, nl, s_eq)?;
                let _ = n_rem;
                peel_stack.push((cases_ys, e_nil_tm, b_ids[k], t_ids[k], b1_fls, ex_ht_tm));
                eq_chain_steps.push((b_ids[k], t_ids[k], a_cons));
                cur_ys = vt;
                cur_len_eq = next_len_eq;
            }
            // Now `len cur_ys = 0` -> `cur_ys = NIL`!
            let t7_eq_nil = {
                let cases_t7 = tp.forall_elim(l, list_cases, cur_ys);
                let e_nil_tm = tp.arena_mut().mk_eq_typed(bytes, cur_ys, nil_b);
                let vh = tp.arena_mut().mk_fvar(70, byte);
                let vt = tp.arena_mut().mk_fvar(71, bytes);
                let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
                let e_cons_tm = tp.arena_mut().mk_eq_typed(bytes, cur_ys, c_ht);
                let ex_t_tm = mk_c_exists(tp.arena_mut(), 71, bytes, e_cons_tm);
                let ex_ht_tm = mk_c_exists(tp.arena_mut(), 70, byte, ex_t_tm);
                let a_enil = tp.assume(e_nil_tm);
                let b1 = tp.disch(l, e_nil_tm, a_enil);
                let b2_inner = {
                    let a_c = tp.assume(e_cons_tm);
                    let e1 = tp.app_eq(len_c, a_c);
                    let lc = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vt)]);
                    let e2 = tp.trans(e1, lc);
                    let e2_s = tp.sym(e2);
                    let s_eq_z = tp.trans(e2_s, cur_len_eq);
                    let lvt = mk_list_len(tp.arena_mut(), byte, vt);
                    let neq = nat_suc_neq_zero_step(&mut tp, nl, lvt);
                    let fls = tp.not_elim(l, neq, s_eq_z);
                    tp.false_elim(l, fls, e_nil_tm)
                };
                let a_ext = tp.assume(ex_t_tm);
                let a_exht = tp.assume(ex_ht_tm);
                let e_t = tp.exists_elim(l, a_ext, 71, bytes, b2_inner);
                let e_ht = tp.exists_elim(l, a_exht, 70, byte, e_t);
                let b2 = tp.disch(l, ex_ht_tm, e_ht);
                tp.or_elim(l, cases_t7, b1, b2)
            };
            // Reconstruct `vxs = C_BCONS b0 (... C_BNIL)`
            let bnil_c = tp.arena_mut().mk_const0(C_BNIL);
            let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
            let cons_b = tp.arena_mut().mk_const(C_CONS, vec![byte]);
            let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
            let u_bnil_s = tp.sym(u_bnil);
            let mut acc_eq = tp.trans(t7_eq_nil, u_bnil_s);
            let mut acc_tm = bnil_c;
            for k in (0..8usize).rev() {
                let (bid, _, step_eq) = eq_chain_steps[k];
                let vh = tp.arena_mut().mk_fvar(bid, byte);
                let r_h = tp.refl(vh);
                let rw_c = tp.app2_eq(cons_b, r_h, acc_eq);
                let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, acc_tm])?;
                let u_bc_s = tp.sym(u_bc);
                acc_eq = tp.trans_chain(&[step_eq, rw_c, u_bc_s]);
                acc_tm = mk_app2(tp.arena_mut(), bcons_c, vh, acc_tm);
            }
            // Apply `le64_8_bytes_eq` to `[b0..b7]` and rewrite `vxs = [b0..b7]`!
            let b_inst: Vec<(u32, TypeId, TermId)> = (0..8usize)
                .map(|k| (k as u32, byte, tp.arena_mut().mk_fvar(b_ids[k], byte)))
                .collect();
            let l8_i = tp.inst_term(l8_eq, b_inst);
            let c_b2ns = tp.arena_mut().mk_const0(C_KP_B2NS);
            let c_le64 = tp.arena_mut().mk_const0(C_KP_LE64);
            let e_lhs = tp.app_eq(c_l64_8, acc_eq);
            let acc_s = tp.sym(acc_eq);
            let e_rhs1 = tp.app_eq(c_b2ns, acc_s);
            let e_rhs = tp.app_eq(c_le64, e_rhs1);
            let mut goal_step = tp.trans_chain(&[e_lhs, l8_i, e_rhs]);
            let goal_tm = goal_step.concl;
            // Unwind the 8 `or_elim` + `exists_elim` layers!
            for (cases_ys, e_nil_tm, bid, tid, b1_fls, ex_ht_tm) in peel_stack.into_iter().rev() {
                let b1_res = tp.false_elim(l, b1_fls, goal_tm);
                let d1 = tp.disch(l, e_nil_tm, b1_res);
                let vh = tp.arena_mut().mk_fvar(bid, byte);
                let vt = tp.arena_mut().mk_fvar(tid, bytes);
                let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
                let (_, _, _) = (vh, vt, c_ht);
                // Extract `ex_t_tm` from `ex_ht_tm`
                let (_, lam_h) = dest_app_res(&tp, ex_ht_tm, "unwind h")?;
                let ex_t_tm = {
                    let bt = tp.beta(lam_h, vh);
                    let (_, _, r) = dest_eq_res(&tp, bt.concl, "unwind bt")?;
                    r
                };
                let a_ext = tp.assume(ex_t_tm);
                let a_exht = tp.assume(ex_ht_tm);
                let e_t = tp.exists_elim(l, a_ext, tid, bytes, goal_step);
                let e_ht = tp.exists_elim(l, a_exht, bid, byte, e_t);
                let d2 = tp.disch(l, ex_ht_tm, e_ht);
                goal_step = tp.or_elim(l, cases_ys, d1, d2);
            }
            tp.disch(l, h_l8, goal_step)
        };

        // Prove `C_LIST_LEN bsl_tm = 8` (via `list_split_at` + `pol_bslice_intro` or `b2ns_len`? Even simpler:
        // `len (C_KP_TAKE (C_KP_DROP (b2ns vbs) voff) 8) = 8`? No, we already have `b2n_bsl_eq`!)
        // Wait: `len bsl_tm = len (b2ns bsl_tm)`! Let's prove `len bsl_tm = 8` directly via `pol_blen_eq_len` + `pol_bslice_intro`?
        // Even simpler: reuse `list_split_at`? Or prove `∀xs n. n <= len xs ==> len (take xs n) = n`?
        // Actually `b2ns_bslice_eq` ALREADY proves `b2ns bsl_tm = take (drop (b2ns vbs) voff) 8`, and we can prove `len bsl_tm = 8` in 15 lines from `list_split_at`!
        // WAIT: let's just prove `bslice_len`: `off + len <= len bs ==> len (C_POL_BSLICE bs off len) = len`!
        // Wait — in `b2ns_bslice_eq`, `bsl_eq_vb` ALREADY showed `C_POL_BSLICE bs off len = vb` where `len vb = len`!
        // Let's do the exact 5-line `take_len` or `len bsl_tm = 8` via `list_split_at` right here:
        let len_bsl_eq_8 = {
            let split_b = {
                let r = ref_core(core, &mut tp, sbridge.list_split_at)?;
                tp.inst_type(r, vec![(0, byte)])
            };
            let len_app_b = {
                let r = ref_core(core, &mut tp, sbridge.list_len_append)?;
                tp.inst_type(r, vec![(0, byte)])
            };
            let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
            let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
            let refl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let add_assoc = ref_core(core, &mut tp, prov.nat_add_assoc)?;
            let add_cancel = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
            let pbl_eq = ref_core(core, &mut tp, sbridge.pol_blen_eq_len)?;
            let pba_eq = ref_core(core, &mut tp, sbridge.pol_bapp_eq_append)?;
            let bsl_intro = ref_core(core, &mut tp, lemmas.pol_bslice_intro)?;

            let r_off = tp.inst_term(refl_r, vec![(0, nat, voff)]);
            let ar_i = tp.inst_term(le_add_r, vec![(0, nat, voff), (1, nat, voff), (2, nat, n8)]);
            let off_le_o8 = tp.mp(l, ar_i, r_off);
            let tr_i = tp.inst_term(le_tr, vec![(0, nat, voff), (1, nat, off8), (2, nat, lbs)]);
            let off_le_lbs = tp.mp_many(l, tr_i, &[off_le_o8, a_bnd]);
            let sp1 = tp.inst_term(split_b, vec![(0, nat, voff), (1, bytes, vbs)]);
            let ex1 = tp.mp(l, sp1, off_le_lbs);

            let va = tp.arena_mut().mk_fvar(80, bytes);
            let vrest = tp.arena_mut().mk_fvar(81, bytes);
            let a_rest = mk_append(tp.arena_mut(), byte, va, vrest);
            let h1_eq = tp.arena_mut().mk_eq_typed(bytes, vbs, a_rest);
            let la = mk_list_len(tp.arena_mut(), byte, va);
            let h1_len = tp.arena_mut().mk_eq_typed(nat, la, voff);
            let h1_cj = mk_c_and(tp.arena_mut(), h1_eq, h1_len);
            let h1_exr = mk_c_exists(tp.arena_mut(), 81, bytes, h1_cj);
            let a_exr = tp.assume(h1_exr);
            let a_cj1 = tp.assume(h1_cj);
            let bs_eq_ar = tp.conj_l(l, a_cj1);
            let la_eq_off = tp.conj_r(l, a_cj1);

            let lrest = mk_list_len(tp.arena_mut(), byte, vrest);
            let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let e_lbs1 = tp.app_eq(len_c, bs_eq_ar);
            let e_lbs2 = tp.inst_term(len_app_b, vec![(0, bytes, va), (1, bytes, vrest)]);
            let r_lr = tp.refl(lrest);
            let e_lbs3 = tp.app2_eq(add_c, la_eq_off, r_lr);
            let lbs_eq = tp.trans_chain(&[e_lbs1, e_lbs2, e_lbs3]);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let r_o8 = tp.refl(off8);
            let rw_bnd = tp.app2_eq(le_c, r_o8, lbs_eq);
            let o8_le_or = tp.eq_mp(rw_bnd, a_bnd);
            let off_lr = mk_nat_add(tp.arena_mut(), voff, lrest);
            let u_le = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[off8, off_lr])?;
            let ex_d = tp.eq_mp(u_le, o8_le_or);
            let vd = tp.arena_mut().mk_fvar(82, nat);
            let o8_d = mk_nat_add(tp.arena_mut(), off8, vd);
            let h_d = tp.arena_mut().mk_eq_typed(nat, o8_d, off_lr);
            let a_d = tp.assume(h_d);
            let aa = tp.inst_term(add_assoc, vec![(0, nat, voff), (1, nat, n8), (2, nat, vd)]);
            let aa_s = tp.sym(aa);
            let eq_o_8d = tp.trans(aa_s, a_d);
            let n8_d = mk_nat_add(tp.arena_mut(), n8, vd);
            let ac_i = tp.inst_term(add_cancel, vec![(0, nat, voff), (1, nat, n8_d), (2, nat, lrest)]);
            let n8d_eq = tp.mp(l, ac_i, eq_o_8d);
            let n8_le_lr_in = {
                let body = tp.arena_mut().mk_eq_typed(nat, n8_d, lrest);
                let lam_d = mk_lam(tp.arena_mut(), 82, nat, body);
                let ex_8d = tp.exists_intro(l, nat, lam_d, vd, n8d_eq);
                let u_le2 = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[n8, lrest])?;
                tp.eq_mp_rev(u_le2, ex_8d)
            };
            let n8_le_lr = tp.exists_elim(l, ex_d, 82, nat, n8_le_lr_in);

            let sp2 = tp.inst_term(split_b, vec![(0, nat, n8), (1, bytes, vrest)]);
            let ex2 = tp.mp(l, sp2, n8_le_lr);
            let vb = tp.arena_mut().mk_fvar(83, bytes);
            let vc = tp.arena_mut().mk_fvar(84, bytes);
            let bc = mk_append(tp.arena_mut(), byte, vb, vc);
            let h2_eq = tp.arena_mut().mk_eq_typed(bytes, vrest, bc);
            let lb = mk_list_len(tp.arena_mut(), byte, vb);
            let h2_len = tp.arena_mut().mk_eq_typed(nat, lb, n8);
            let h2_cj = mk_c_and(tp.arena_mut(), h2_eq, h2_len);
            let h2_exc = mk_c_exists(tp.arena_mut(), 84, bytes, h2_cj);
            let a_exc = tp.assume(h2_exc);
            let a_cj2 = tp.assume(h2_cj);
            let rest_eq_bc = tp.conj_l(l, a_cj2);
            let lb_eq_8 = tp.conj_r(l, a_cj2);

            let c_bapp = tp.arena_mut().mk_const0(C_POL_BAPP);
            let p_bc = tp.inst_term(pba_eq, vec![(0, bytes, vb), (1, bytes, vc)]);
            let bapp_bc = mk_app2(tp.arena_mut(), c_bapp, vb, vc);
            let p_abc = tp.inst_term(pba_eq, vec![(0, bytes, va), (1, bytes, bapp_bc)]);
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let r_va = tp.refl(va);
            let e_bs1 = tp.app2_eq(app_c, r_va, rest_eq_bc);
            let p_bc_s = tp.sym(p_bc);
            let e_bs2 = tp.app2_eq(app_c, r_va, p_bc_s);
            let p_abc_s = tp.sym(p_abc);
            let bs_eq_pol = tp.trans_chain(&[bs_eq_ar, e_bs1, e_bs2, p_abc_s]);
            let bs_eq_pol_s = tp.sym(bs_eq_pol);

            let blen_a = tp.inst_term(pbl_eq, vec![(0, bytes, va)]);
            let blen_a_eq_off = tp.trans(blen_a, la_eq_off);
            let blen_b = tp.inst_term(pbl_eq, vec![(0, bytes, vb)]);
            let blen_b_eq_8 = tp.trans(blen_b, lb_eq_8);

            let bsl_i = tp.inst_term(
                bsl_intro,
                vec![
                    (0, bytes, vbs),
                    (1, nat, voff),
                    (2, nat, n8),
                    (3, bytes, vb),
                    (4, bytes, va),
                    (5, bytes, vc),
                ],
            );
            let bsl_eq_vb = tp.mp_many(l, bsl_i, &[blen_a_eq_off, blen_b_eq_8, bs_eq_pol_s]);
            let len_app = tp.app_eq(len_c, bsl_eq_vb);
            let len_bsl = tp.trans(len_app, lb_eq_8);
            let e_c = tp.exists_elim(l, a_exc, 84, bytes, len_bsl);
            let e_b = tp.exists_elim(l, ex2, 83, bytes, e_c);
            let e_r = tp.exists_elim(l, a_exr, 81, bytes, e_b);
            tp.exists_elim(l, ex1, 80, bytes, e_r)
        };

        let le64_inst = tp.inst_term(le64_len8, vec![(30, bytes, bsl_tm)]);
        let eq_2 = tp.mp(l, le64_inst, len_bsl_eq_8);
        let c_le64 = tp.arena_mut().mk_const0(C_KP_LE64);
        let eq_3 = tp.app_eq(c_le64, b2n_bsl_eq);
        let eq_final = tp.trans_chain(&[eq_1, eq_2, eq_3]);
        let _ = tp.disch(l, h_bnd, eq_final);
        admit_tp(core, &tp, "kp_b2ns_read_le64_eq")?
    };

    Ok(PolicyLe64Bridge {
        nat_mul_add_distrib,
        nat_mul_assoc,
        pol_n8_eq,
        pol_n65536_eq,
        le64_8_bytes_eq,
        b2ns_read_le64_eq,
    })
}

/// Exact `0x07` word64 injectivity and non-zero/neq bridges for 64-byte slices.
#[derive(Debug, Clone)]
pub struct PolicyWord64Bridge {
    /// `⊢ C_LIST_LEN a = C_LIST_LEN b ==> C_KP_LE64 (C_KP_B2NS a) = C_KP_LE64 (C_KP_B2NS b) ==> a = b`
    pub le64_b2ns_inj: Hash,
    /// `⊢ C_NAT_LE (off + 8) (C_LIST_LEN bs) ==> ~(C_POL_READ_LE64 bs off = 0) ==> ~(C_POL_BALL_ZERO bs)`
    pub ball_zero_neq_from_read_le64: Hash,
}

pub fn admit_policy_word64_bridge(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
    kctx: &KPolicyCtx,
    sbridge: &PolicySliceBridge,
    l64bridge: &PolicyLe64Bridge,
) -> Result<PolicyWord64Bridge, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // Helper theorem: `⊢ C_KP_B2NS (CONS h t) = CONS (C_BYTE_TO_NAT h) (C_KP_B2NS t)`
    let b2ns_cons_raw = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let vh = a.mk_fvar(0, byte);
        let vt = a.mk_fvar(1, bytes);
        let c_ht = mk_cons(&mut a, byte, vh, vt);
        let mut tp = TheoryProof::new(&mut a);
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, byte), (1, lnat)])
        };
        let u1 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[c_ht])?;
        let u2 = unfold_const_app(core, &mut tp, C_KP_B2NS, &[], &[vt])?;
        let (_, _, ur) = dest_eq_res(&tp, u1.concl, "w64 b2c")?;
        let (r1, _) = dest_app_res(&tp, ur, "w64 b2c1")?;
        let (r2, s_fn) = dest_app_res(&tp, r1, "w64 b2c2")?;
        let (_, z_tm) = dest_app_res(&tp, r2, "w64 b2c3")?;
        let s_ty = {
            let t1 = tp.arena_mut().ty_fun(lnat, lnat);
            tp.arena_mut().ty_fun(byte, t1)
        };
        let fi = tp.inst_term(
            fcons,
            vec![(0, lnat, z_tm), (1, s_ty, s_fn), (2, byte, vh), (3, bytes, vt)],
        );
        let fold_t = mk_list_fold(tp.arena_mut(), byte, lnat, z_tm, s_fn, vt);
        let bt = tp.beta_n(s_fn, &[vh, fold_t]);
        let cons_n = tp.arena_mut().mk_const(C_CONS, vec![nat]);
        let b2n_h = mk_byte_to_nat(tp.arena_mut(), vh);
        let r_h = tp.refl(b2n_h);
        let u2_s = tp.sym(u2);
        let rw = tp.app2_eq(cons_n, r_h, u2_s);
        let _ = tp.trans_chain(&[u1, fi, bt, rw]);
        admit_tp(core, &tp, "kp_w64_b2ns_cons")?
    };

    // 1. `le64_b2ns_inj`:
    //    `⊢ C_LIST_LEN a = C_LIST_LEN b ==> C_KP_LE64 (C_KP_B2NS a) = C_KP_LE64 (C_KP_B2NS b) ==> a = b`
    let le64_b2ns_inj = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let lnat = ty_list(&mut a, nat);
        let va = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, bytes);
        let c_b2ns = a.mk_const0(C_KP_B2NS);
        let c_le64 = a.mk_const0(C_KP_LE64);
        let mk_body = |ar: &mut HolArena, x: TermId, y: TermId| -> TermId {
            let lx = mk_list_len(ar, byte, x);
            let ly = mk_list_len(ar, byte, y);
            let h1 = ar.mk_eq_typed(nat, lx, ly);
            let nx = ar.mk_app(c_b2ns, x);
            let ny = ar.mk_app(c_b2ns, y);
            let gx = ar.mk_app(c_le64, nx);
            let gy = ar.mk_app(c_le64, ny);
            let h2 = ar.mk_eq_typed(nat, gx, gy);
            let g = ar.mk_eq_typed(bytes, x, y);
            let i2 = mk_c_imp(ar, h2, g);
            mk_c_imp(ar, h1, i2)
        };
        let pred_a = {
            let b_tm = mk_body(&mut a, va, vb);
            let fa = mk_c_forall(&mut a, 1, bytes, b_tm);
            mk_lam(&mut a, 0, bytes, fa)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let nz = mk_nat_zero(tp.arena_mut());
        let p256 = tp.arena_mut().mk_const0(C_POW2_8);
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let b2c = ref_core(core, &mut tp, b2ns_cons_raw)?;
        let l64_c = ref_core(core, &mut tp, kctx.le64_cons)?;
        let dm_uniq = ref_core(core, &mut tp, prov.nat_div_mod_unique)?;
        let b_lt256 = ref_core(core, &mut tp, bundle.hoare.byte_to_nat_lt256)?;
        let b_inj = ref_core(core, &mut tp, bundle.hoare.byte_to_nat_inj)?;
        let add_comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let p256_nz = {
            // `~(C_POW2_8 = 0)` from `0 < C_POW2_8` via `pow2_8_eq_num` + `prove_cf_lt(0, 256)` + `nat_lt_not_eq`
            let p8_num = ref_core(core, &mut tp, bundle.num.pow2_8_eq_num)?;
            let z_num = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 0);
            let lt_num = crate::num_lemmas::prove_cf_lt(&mut tp, prov, &bundle.num, 0, 256)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let rw_lt = tp.app2_eq(lt_c, z_num, p8_num);
            let z_lt_p8 = tp.eq_mp_rev(rw_lt, lt_num);
            let lt_neq = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
            let lt_neq_i = tp.inst_term(lt_neq, vec![(0, nat, nz), (1, nat, p256)]);
            let z_neq_p8 = tp.mp(l, lt_neq_i, z_lt_p8);
            let h_eq = tp.arena_mut().mk_eq_typed(nat, p256, nz);
            let a_eq = tp.assume(h_eq);
            let eq_s = tp.sym(a_eq);
            let fls = tp.not_elim(l, z_neq_p8, eq_s);
            tp.not_intro(l, h_eq, fls)
        };

        // Base `a = NIL`: list induction on `b`
        let p_nil = {
            let pred_b = {
                let b_tm = mk_body(tp.arena_mut(), nil_b, vb);
                mk_lam(tp.arena_mut(), 1, bytes, b_tm)
            };
            let pb_nil = {
                let l0 = mk_list_len(tp.arena_mut(), byte, nil_b);
                let h1 = tp.arena_mut().mk_eq_typed(nat, l0, l0);
                let n0 = tp.arena_mut().mk_app(c_b2ns, nil_b);
                let g0 = tp.arena_mut().mk_app(c_le64, n0);
                let h2 = tp.arena_mut().mk_eq_typed(nat, g0, g0);
                let r = tp.refl(nil_b);
                let d = tp.disch_many(l, &[h1, h2], r);
                let bt = tp.beta(pred_b, nil_b);
                tp.eq_mp_rev(bt, d)
            };
            let pb_cons = {
                let vbh = tp.arena_mut().mk_fvar(20, byte);
                let vbt = tp.arena_mut().mk_fvar(21, bytes);
                let cb = mk_cons(tp.arena_mut(), byte, vbh, vbt);
                let l0 = mk_list_len(tp.arena_mut(), byte, nil_b);
                let lcb = mk_list_len(tp.arena_mut(), byte, cb);
                let h1 = tp.arena_mut().mk_eq_typed(nat, l0, lcb);
                let n0 = tp.arena_mut().mk_app(c_b2ns, nil_b);
                let ncb = tp.arena_mut().mk_app(c_b2ns, cb);
                let g0 = tp.arena_mut().mk_app(c_le64, n0);
                let gcb = tp.arena_mut().mk_app(c_le64, ncb);
                let h2 = tp.arena_mut().mk_eq_typed(nat, g0, gcb);
                let a1 = tp.assume(h1);
                let ln_s = tp.sym(ln_nil);
                let lc = tp.inst_term(ln_cons, vec![(0, byte, vbh), (1, bytes, vbt)]);
                let z_eq_s = tp.trans_chain(&[ln_s, a1, lc]);
                let s_eq_z = tp.sym(z_eq_s);
                let lbt = mk_list_len(tp.arena_mut(), byte, vbt);
                let neq = nat_suc_neq_zero_step(&mut tp, nl, lbt);
                let fls = tp.not_elim(l, neq, s_eq_z);
                let g = tp.arena_mut().mk_eq_typed(bytes, nil_b, cb);
                let res = tp.false_elim(l, fls, g);
                let d = tp.disch_many(l, &[h1, h2], res);
                let bt = tp.beta(pred_b, cb);
                let res_b = tp.eq_mp_rev(bt, d);
                let ih_b = tp.arena_mut().mk_app(pred_b, vbt);
                let d_ih = tp.disch(l, ih_b, res_b);
                let f1 = tp.forall_intro(l, 21, bytes, d_ih);
                tp.forall_intro(l, 20, byte, f1)
            };
            let all_b = list_induction_step(&mut tp, nl, byte, pred_b, pb_nil, pb_cons);
            let bt_a = tp.beta(pred_a, nil_b);
            tp.eq_mp_rev(bt_a, all_b)
        };

        // Step `a = CONS ah at`: list induction on `b`
        let p_cons = {
            let vah = tp.arena_mut().mk_fvar(10, byte);
            let vat = tp.arena_mut().mk_fvar(11, bytes);
            let ca = mk_cons(tp.arena_mut(), byte, vah, vat);
            let ih_app = tp.arena_mut().mk_app(pred_a, vat);
            let a_ih = tp.assume(ih_app);
            let bt_at = tp.beta(pred_a, vat);
            let ih = tp.eq_mp(bt_at, a_ih);

            let pred_b = {
                let b_tm = mk_body(tp.arena_mut(), ca, vb);
                mk_lam(tp.arena_mut(), 1, bytes, b_tm)
            };
            let pb_nil = {
                let lca = mk_list_len(tp.arena_mut(), byte, ca);
                let l0 = mk_list_len(tp.arena_mut(), byte, nil_b);
                let h1 = tp.arena_mut().mk_eq_typed(nat, lca, l0);
                let nca = tp.arena_mut().mk_app(c_b2ns, ca);
                let n0 = tp.arena_mut().mk_app(c_b2ns, nil_b);
                let gca = tp.arena_mut().mk_app(c_le64, nca);
                let g0 = tp.arena_mut().mk_app(c_le64, n0);
                let h2 = tp.arena_mut().mk_eq_typed(nat, gca, g0);
                let a1 = tp.assume(h1);
                let lc = tp.inst_term(ln_cons, vec![(0, byte, vah), (1, bytes, vat)]);
                let lc_s = tp.sym(lc);
                let s_eq_z = tp.trans_chain(&[lc_s, a1, ln_nil]);
                let lat = mk_list_len(tp.arena_mut(), byte, vat);
                let neq = nat_suc_neq_zero_step(&mut tp, nl, lat);
                let fls = tp.not_elim(l, neq, s_eq_z);
                let g = tp.arena_mut().mk_eq_typed(bytes, ca, nil_b);
                let res = tp.false_elim(l, fls, g);
                let d = tp.disch_many(l, &[h1, h2], res);
                let bt = tp.beta(pred_b, nil_b);
                tp.eq_mp_rev(bt, d)
            };
            let pb_cons = {
                let vbh = tp.arena_mut().mk_fvar(20, byte);
                let vbt = tp.arena_mut().mk_fvar(21, bytes);
                let cb = mk_cons(tp.arena_mut(), byte, vbh, vbt);
                let lca = mk_list_len(tp.arena_mut(), byte, ca);
                let lcb = mk_list_len(tp.arena_mut(), byte, cb);
                let h1 = tp.arena_mut().mk_eq_typed(nat, lca, lcb);
                let nca = tp.arena_mut().mk_app(c_b2ns, ca);
                let ncb = tp.arena_mut().mk_app(c_b2ns, cb);
                let gca = tp.arena_mut().mk_app(c_le64, nca);
                let gcb = tp.arena_mut().mk_app(c_le64, ncb);
                let h2 = tp.arena_mut().mk_eq_typed(nat, gca, gcb);
                let a1 = tp.assume(h1);
                let a2 = tp.assume(h2);
                // `len at = len bt`
                let lc_a = tp.inst_term(ln_cons, vec![(0, byte, vah), (1, bytes, vat)]);
                let lc_b = tp.inst_term(ln_cons, vec![(0, byte, vbh), (1, bytes, vbt)]);
                let lc_as = tp.sym(lc_a);
                let s_eq = tp.trans_chain(&[lc_as, a1, lc_b]);
                let len_eq = nat_suc_inj_step(&mut tp, nl, s_eq)?;
                // Unfold `le64(b2ns ca) = le64(b2ns cb)` -> `256*q1 + r1 = 256*q2 + r2`
                let ra = mk_byte_to_nat(tp.arena_mut(), vah);
                let rb = mk_byte_to_nat(tp.arena_mut(), vbh);
                let nat_at = tp.arena_mut().mk_app(c_b2ns, vat);
                let nat_bt = tp.arena_mut().mk_app(c_b2ns, vbt);
                let qa = tp.arena_mut().mk_app(c_le64, nat_at);
                let qb = tp.arena_mut().mk_app(c_le64, nat_bt);
                let p256_qa = mk_nat_mul(tp.arena_mut(), p256, qa);
                let p256_qb = mk_nat_mul(tp.arena_mut(), p256, qb);
                let b2c_a = tp.inst_term(b2c, vec![(0, byte, vah), (1, bytes, vat)]);
                let ea1 = tp.app_eq(c_le64, b2c_a);
                let ea2 = tp.inst_term(l64_c, vec![(0, nat, ra), (1, lnat, nat_at)]);
                let ea3 = tp.inst_term(add_comm, vec![(0, nat, ra), (1, nat, p256_qa)]);
                let ea = tp.trans_chain(&[ea1, ea2, ea3]);
                let b2c_b = tp.inst_term(b2c, vec![(0, byte, vbh), (1, bytes, vbt)]);
                let eb1 = tp.app_eq(c_le64, b2c_b);
                let eb2 = tp.inst_term(l64_c, vec![(0, nat, rb), (1, lnat, nat_bt)]);
                let eb3 = tp.inst_term(add_comm, vec![(0, nat, rb), (1, nat, p256_qb)]);
                let eb = tp.trans_chain(&[eb1, eb2, eb3]);
                let ea_s = tp.sym(ea);
                let dm_eq = tp.trans_chain(&[ea_s, a2, eb]);
                let r1_lt = tp.inst_term(b_lt256, vec![(0, byte, vah)]);
                let r2_lt = tp.inst_term(b_lt256, vec![(0, byte, vbh)]);
                let dm_i = tp.inst_term(
                    dm_uniq,
                    vec![(0, nat, p256), (1, nat, qa), (2, nat, ra), (3, nat, qb), (4, nat, rb)],
                );
                let dm_cj = tp.mp_many(l, dm_i, &[p256_nz, r1_lt, r2_lt, dm_eq]);
                let q_eq = tp.conj_l(l, dm_cj);
                let r_eq = tp.conj_r(l, dm_cj);
                let b_inj_i = tp.inst_term(b_inj, vec![(0, byte, vah), (1, byte, vbh)]);
                let ah_eq_bh = tp.mp(l, b_inj_i, r_eq);
                let ih_bt = tp.forall_elim(l, ih, vbt);
                let at_eq_bt = tp.mp_many(l, ih_bt, &[len_eq, q_eq]);
                let cons_b = tp.arena_mut().mk_const(C_CONS, vec![byte]);
                let res = tp.app2_eq(cons_b, ah_eq_bh, at_eq_bt);
                let d = tp.disch_many(l, &[h1, h2], res);
                let bt = tp.beta(pred_b, cb);
                let res_b = tp.eq_mp_rev(bt, d);
                let ih_b = tp.arena_mut().mk_app(pred_b, vbt);
                let d_ih = tp.disch(l, ih_b, res_b);
                let f1 = tp.forall_intro(l, 21, bytes, d_ih);
                tp.forall_intro(l, 20, byte, f1)
            };
            let all_b = list_induction_step(&mut tp, nl, byte, pred_b, pb_nil, pb_cons);
            let bt_a = tp.beta(pred_a, ca);
            let res_a = tp.eq_mp_rev(bt_a, all_b);
            let d_ih = tp.disch(l, ih_app, res_a);
            let f1 = tp.forall_intro(l, 11, bytes, d_ih);
            tp.forall_intro(l, 10, byte, f1)
        };
        let all_a = list_induction_step(&mut tp, nl, byte, pred_a, p_nil, p_cons);
        let fa_b = tp.forall_elim(l, all_a, va);
        let _ = tp.forall_elim(l, fa_b, vb);
        admit_tp(core, &tp, "kp_le64_b2ns_inj")?
    };

    // 2. `ball_zero_neq_from_read_le64`:
    //    `⊢ C_NAT_LE (off + 8) (C_LIST_LEN bs) ==> ~(C_POL_READ_LE64 bs off = 0) ==> ~(C_POL_BALL_ZERO bs)`
    let ball_zero_neq_from_read_le64 = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vbs = a.mk_fvar(0, bytes);
        let voff = a.mk_fvar(1, nat);
        let n8 = mk_nat_lit(&mut a, 8);
        let nz = mk_nat_zero(&mut a);
        let off8 = mk_nat_add(&mut a, voff, n8);
        let lbs = mk_list_len(&mut a, byte, vbs);
        let h_bnd = mk_nat_le(&mut a, off8, lbs);
        let c_r64 = a.mk_const0(C_POL_READ_LE64);
        let r64_tm = mk_app2(&mut a, c_r64, vbs, voff);
        let r64_eq_0 = a.mk_eq_typed(nat, r64_tm, nz);
        let h_nz = mk_c_not(&mut a, r64_eq_0);
        let c_baz = a.mk_const0(C_POL_BALL_ZERO);
        let baz_tm = a.mk_app(c_baz, vbs);
        let mut tp = TheoryProof::new(&mut a);
        let a_bnd = tp.assume(h_bnd);
        let a_nz = tp.assume(h_nz);
        let a_baz = tp.assume(baz_tm);

        // Unfold `C_POL_BALL_ZERO vbs` -> `∀pre b suf. C_POL_BAPP pre (C_BCONS b suf) = vbs ==> b = B8 N0 N0`
        let pf_raw = ref_core(core, &mut tp, lemmas.pol_forall_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let u_baz = unfold_const_app(core, &mut tp, C_POL_BALL_ZERO, &[], &[vbs])?;
        let pf_bs = tp.inst_type(pf_raw, vec![(0, bytes)]);
        let pf_b = tp.inst_type(pf_raw, vec![(0, byte)]);
        let (_, _, baz_rhs) = dest_eq_res(&tp, u_baz.concl, "baz")?;
        let (_, abs1) = dest_app_res(&tp, baz_rhs, "baz1")?;
        let r_abs1 = tp.refl(abs1);
        let mk_p1 = tp.mk_comb(pf_bs, r_abs1);
        let u_baz_fa = tp.trans(u_baz, mk_p1);
        let baz_fa1 = tp.eq_mp(u_baz_fa, a_baz);

        // Helper: given `C_POL_BAPP pre (C_BCONS b suf) = vbs`, deduce `b = B8 N0 N0`
        let baz_elem = |tp: &mut TheoryProof<'_>, pre: TermId, b_tm: TermId, suf: TermId, eq_bs: Step| -> Result<Step, String> {
            let e1 = tp.forall_elim(l, baz_fa1, pre);
            let (_, abs2) = dest_app_res(tp, e1.concl, "baz2")?;
            let r_abs2 = tp.refl(abs2);
            let mk_p2 = tp.mk_comb(pf_b, r_abs2);
            let fa2 = tp.eq_mp(mk_p2, e1);
            let e2 = tp.forall_elim(l, fa2, b_tm);
            let (_, abs3) = dest_app_res(tp, e2.concl, "baz3")?;
            let r_abs3 = tp.refl(abs3);
            let mk_p3 = tp.mk_comb(pf_bs, r_abs3);
            let fa3 = tp.eq_mp(mk_p3, e2);
            let e3 = tp.forall_elim(l, fa3, suf);
            let (imp_app, rhs_b) = dest_app_res(tp, e3.concl, "baz imp")?;
            let (_, lhs_b) = dest_app_res(tp, imp_app, "baz imp l")?;
            let r_l = tp.refl(lhs_b);
            let r_r = tp.refl(rhs_b);
            let rw = mk_comb2(tp, pi, r_l, r_r);
            let imp_s = tp.eq_mp(rw, e3);
            Ok(tp.mp(l, imp_s, eq_bs))
        };

        // Split `vbs = va ++ (vb ++ vc)` with `len va = voff`, `len vb = 8`, then show `C_POL_BSLICE vbs voff 8 = [0; 8]`
        // Actually even simpler: prove `∀pre suf. C_POL_BAPP pre suf = vbs ==> C_POL_BALL_ZERO suf` ->
        // on `vb` (len 8), `vb = [0,0,0,0,0,0,0,0]`!
        // First prove `C_POL_READ_LE64 vbs voff = 0` from `a_baz` by splitting `vbs = va ++ vb ++ vc`
        let split_b = {
            let r = ref_core(core, &mut tp, sbridge.list_split_at)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let len_app_b = {
            let r = ref_core(core, &mut tp, sbridge.list_len_append)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
        let refl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let add_assoc = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let add_cancel = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
        let pbl_eq = ref_core(core, &mut tp, sbridge.pol_blen_eq_len)?;
        let pba_eq = ref_core(core, &mut tp, sbridge.pol_bapp_eq_append)?;
        let bsl_intro = ref_core(core, &mut tp, lemmas.pol_bslice_intro)?;
        let pn8 = ref_core(core, &mut tp, l64bridge.pol_n8_eq)?;

        let r_off = tp.inst_term(refl_r, vec![(0, nat, voff)]);
        let ar_i = tp.inst_term(le_add_r, vec![(0, nat, voff), (1, nat, voff), (2, nat, n8)]);
        let off_le_o8 = tp.mp(l, ar_i, r_off);
        let tr_i = tp.inst_term(le_tr, vec![(0, nat, voff), (1, nat, off8), (2, nat, lbs)]);
        let off_le_lbs = tp.mp_many(l, tr_i, &[off_le_o8, a_bnd]);
        let sp1 = tp.inst_term(split_b, vec![(0, nat, voff), (1, bytes, vbs)]);
        let ex1 = tp.mp(l, sp1, off_le_lbs);

        let va = tp.arena_mut().mk_fvar(10, bytes);
        let vrest = tp.arena_mut().mk_fvar(11, bytes);
        let a_rest = mk_append(tp.arena_mut(), byte, va, vrest);
        let h1_eq = tp.arena_mut().mk_eq_typed(bytes, vbs, a_rest);
        let la = mk_list_len(tp.arena_mut(), byte, va);
        let h1_len = tp.arena_mut().mk_eq_typed(nat, la, voff);
        let h1_cj = mk_c_and(tp.arena_mut(), h1_eq, h1_len);
        let h1_exr = mk_c_exists(tp.arena_mut(), 11, bytes, h1_cj);
        let a_exr = tp.assume(h1_exr);
        let a_cj1 = tp.assume(h1_cj);
        let bs_eq_ar = tp.conj_l(l, a_cj1);
        let la_eq_off = tp.conj_r(l, a_cj1);

        let lrest = mk_list_len(tp.arena_mut(), byte, vrest);
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let e_lbs1 = tp.app_eq(len_c, bs_eq_ar);
        let e_lbs2 = tp.inst_term(len_app_b, vec![(0, bytes, va), (1, bytes, vrest)]);
        let r_lr = tp.refl(lrest);
        let e_lbs3 = tp.app2_eq(add_c, la_eq_off, r_lr);
        let lbs_eq = tp.trans_chain(&[e_lbs1, e_lbs2, e_lbs3]);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let r_o8 = tp.refl(off8);
        let rw_bnd = tp.app2_eq(le_c, r_o8, lbs_eq);
        let o8_le_or = tp.eq_mp(rw_bnd, a_bnd);
        let off_lr = mk_nat_add(tp.arena_mut(), voff, lrest);
        let u_le = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[off8, off_lr])?;
        let ex_d = tp.eq_mp(u_le, o8_le_or);
        let vd = tp.arena_mut().mk_fvar(12, nat);
        let o8_d = mk_nat_add(tp.arena_mut(), off8, vd);
        let h_d = tp.arena_mut().mk_eq_typed(nat, o8_d, off_lr);
        let a_d = tp.assume(h_d);
        let aa = tp.inst_term(add_assoc, vec![(0, nat, voff), (1, nat, n8), (2, nat, vd)]);
        let aa_s = tp.sym(aa);
        let eq_o_8d = tp.trans(aa_s, a_d);
        let n8_d = mk_nat_add(tp.arena_mut(), n8, vd);
        let ac_i = tp.inst_term(add_cancel, vec![(0, nat, voff), (1, nat, n8_d), (2, nat, lrest)]);
        let n8d_eq = tp.mp(l, ac_i, eq_o_8d);
        let n8_le_lr_in = {
            let body = tp.arena_mut().mk_eq_typed(nat, n8_d, lrest);
            let lam_d = mk_lam(tp.arena_mut(), 12, nat, body);
            let ex_8d = tp.exists_intro(l, nat, lam_d, vd, n8d_eq);
            let u_le2 = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[n8, lrest])?;
            tp.eq_mp_rev(u_le2, ex_8d)
        };
        let n8_le_lr = tp.exists_elim(l, ex_d, 12, nat, n8_le_lr_in);

        // Peel 8 bytes off `vrest` by `list_split_at`? Even cleaner: `∀pre xs. vbs = pre ++ xs ==> len xs >= 1 ==> ...`
        // Split `vrest = vb ++ vc` with `len vb = 8`:
        let sp2 = tp.inst_term(split_b, vec![(0, nat, n8), (1, bytes, vrest)]);
        let ex2 = tp.mp(l, sp2, n8_le_lr);
        let vb = tp.arena_mut().mk_fvar(13, bytes);
        let vc = tp.arena_mut().mk_fvar(14, bytes);
        let bc = mk_append(tp.arena_mut(), byte, vb, vc);
        let h2_eq = tp.arena_mut().mk_eq_typed(bytes, vrest, bc);
        let lb = mk_list_len(tp.arena_mut(), byte, vb);
        let h2_len = tp.arena_mut().mk_eq_typed(nat, lb, n8);
        let h2_cj = mk_c_and(tp.arena_mut(), h2_eq, h2_len);
        let h2_exc = mk_c_exists(tp.arena_mut(), 14, bytes, h2_cj);
        let a_exc = tp.assume(h2_exc);
        let a_cj2 = tp.assume(h2_cj);
        let rest_eq_bc = tp.conj_l(l, a_cj2);
        let lb_eq_8 = tp.conj_r(l, a_cj2);

        // Prove `C_POL_BSLICE vbs voff 8 = vb`
        let c_bapp = tp.arena_mut().mk_const0(C_POL_BAPP);
        let p_bc = tp.inst_term(pba_eq, vec![(0, bytes, vb), (1, bytes, vc)]);
        let bapp_bc = mk_app2(tp.arena_mut(), c_bapp, vb, vc);
        let p_abc = tp.inst_term(pba_eq, vec![(0, bytes, va), (1, bytes, bapp_bc)]);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let r_va = tp.refl(va);
        let e_bs1 = tp.app2_eq(app_c, r_va, rest_eq_bc);
        let p_bc_s = tp.sym(p_bc);
        let e_bs2 = tp.app2_eq(app_c, r_va, p_bc_s);
        let p_abc_s = tp.sym(p_abc);
        let bs_eq_pol = tp.trans_chain(&[bs_eq_ar, e_bs1, e_bs2, p_abc_s]);
        let bs_eq_pol_s = tp.sym(bs_eq_pol);

        let blen_a = tp.inst_term(pbl_eq, vec![(0, bytes, va)]);
        let blen_a_eq_off = tp.trans(blen_a, la_eq_off);
        let blen_b = tp.inst_term(pbl_eq, vec![(0, bytes, vb)]);
        let blen_b_eq_8 = tp.trans(blen_b, lb_eq_8);

        let bsl_i = tp.inst_term(
            bsl_intro,
            vec![
                (0, bytes, vbs),
                (1, nat, voff),
                (2, nat, n8),
                (3, bytes, vb),
                (4, bytes, va),
                (5, bytes, vc),
            ],
        );
        let bsl_eq_vb = tp.mp_many(l, bsl_i, &[blen_a_eq_off, blen_b_eq_8, bs_eq_pol_s]);

        // Prove by list induction on `ys` that `∀pre suf. pre ++ (ys ++ suf) = vbs ==> C_KP_LE64 (C_KP_B2NS ys) = 0`!
        let le64_zero_of_sub = {
            let vys = tp.arena_mut().mk_fvar(30, bytes);
            let vpre = tp.arena_mut().mk_fvar(31, bytes);
            let vsuf = tp.arena_mut().mk_fvar(32, bytes);
            let c_b2ns = tp.arena_mut().mk_const0(C_KP_B2NS);
            let c_le64 = tp.arena_mut().mk_const0(C_KP_LE64);
            let pred_ys = {
                let ys_suf = mk_append(tp.arena_mut(), byte, vys, vsuf);
                let all_b = mk_append(tp.arena_mut(), byte, vpre, ys_suf);
                let h = tp.arena_mut().mk_eq_typed(bytes, all_b, vbs);
                let nys = tp.arena_mut().mk_app(c_b2ns, vys);
                let l64_nys = tp.arena_mut().mk_app(c_le64, nys);
                let g = tp.arena_mut().mk_eq_typed(nat, l64_nys, nz);
                let imp = mk_c_imp(tp.arena_mut(), h, g);
                let fa2 = mk_c_forall(tp.arena_mut(), 32, bytes, imp);
                let fa1 = mk_c_forall(tp.arena_mut(), 31, bytes, fa2);
                mk_lam(tp.arena_mut(), 30, bytes, fa1)
            };
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let b2n_nil = ref_core(core, &mut tp, kctx.b2ns_nil)?;
            let l64_nil = ref_core(core, &mut tp, kctx.le64_nil)?;
            let l64_c = ref_core(core, &mut tp, kctx.le64_cons)?;
            let b2c = ref_core(core, &mut tp, b2ns_cons_raw)?;
            let b0_eq_0 = {
                let b0 = mk_byte_lit(tp.arena_mut(), 0);
                let e1 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, 0);
                let e2 = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 0);
                let e2_s = tp.sym(e2);
                let _ = b0;
                tp.trans(e1, e2_s)
            };
            let p256_z0 = {
                let p8 = ref_core(core, &mut tp, bundle.num.pow2_8_eq_num)?;
                let z_eq = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 0);
                let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
                let rw = tp.app2_eq(mul_c, p8, z_eq);
                let mv = crate::num_lemmas::prove_cf_mul(&mut tp, prov, &bundle.num, 256, 0);
                let z_s = tp.sym(z_eq);
                tp.trans_chain(&[rw, mv, z_s])
            };
            let az = ref_core(core, &mut tp, prov.nat_add_zero)?;

            let p_nil = {
                let n_suf = mk_append(tp.arena_mut(), byte, nil_b, vsuf);
                let all_b = mk_append(tp.arena_mut(), byte, vpre, n_suf);
                let h = tp.arena_mut().mk_eq_typed(bytes, all_b, vbs);
                let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
                let rw1 = tp.app_eq(c_b2ns, u_bnil);
                let rw1_s = tp.sym(rw1);
                let b2_0 = tp.trans(rw1_s, b2n_nil);
                let l64_b2 = tp.app_eq(c_le64, b2_0);
                let eq = tp.trans(l64_b2, l64_nil);
                let d = tp.disch(l, h, eq);
                let fa = tp.forall_intro_many(l, &[(31, bytes), (32, bytes)], d);
                let bt = tp.beta(pred_ys, nil_b);
                tp.eq_mp_rev(bt, fa)
            };
            let p_cons = {
                let vh = tp.arena_mut().mk_fvar(33, byte);
                let vt = tp.arena_mut().mk_fvar(34, bytes);
                let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
                let ih_app = tp.arena_mut().mk_app(pred_ys, vt);
                let a_ih = tp.assume(ih_app);
                let bt_t = tp.beta(pred_ys, vt);
                let ih = tp.eq_mp(bt_t, a_ih);
                let ht_suf = mk_append(tp.arena_mut(), byte, c_ht, vsuf);
                let all_b = mk_append(tp.arena_mut(), byte, vpre, ht_suf);
                let h = tp.arena_mut().mk_eq_typed(bytes, all_b, vbs);
                let a_h = tp.assume(h);
                // 1. Show `vh = B8 N0 N0` via `baz_elem`!
                let acons = append_cons_step(&mut tp, nl, byte, vh, vt, vsuf);
                let t_suf = mk_append(tp.arena_mut(), byte, vt, vsuf);
                let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, t_suf])?;
                let u_bc_s = tp.sym(u_bc);
                let ht_eq_bc = tp.trans(acons, u_bc_s);
                let r_pre = tp.refl(vpre);
                let e_app = tp.app2_eq(app_c, r_pre, ht_eq_bc);
                let c_bc = tp.arena_mut().mk_const0(C_BCONS);
                let bc_t_suf = mk_app2(tp.arena_mut(), c_bc, vh, t_suf);
                let pba_i = tp.inst_term(pba_eq, vec![(0, bytes, vpre), (1, bytes, bc_t_suf)]);
                let e_app_s = tp.sym(e_app);
                let pol_eq_bs = tp.trans_chain(&[pba_i, e_app_s, a_h]);
                let vh_eq_0 = baz_elem(&mut tp, vpre, vh, t_suf, pol_eq_bs)?;
                // 2. Show `le64(b2ns vt) = 0` via IH with `pre' = vpre ++ [vh]`!
                let sing_h = mk_cons(tp.arena_mut(), byte, vh, nil_b);
                let pre_h = mk_append(tp.arena_mut(), byte, vpre, sing_h);
                // Need `(vpre ++ [vh]) ++ (vt ++ vsuf) = vpre ++ (CONS vh (vt ++ vsuf))`!
                // Prove `append_assoc`: `(x ++ y) ++ z = x ++ (y ++ z)` inline for `Byte`?
                // Wait: `pre_h ++ (vt ++ vsuf) = vpre ++ ([vh] ++ (vt ++ vsuf)) = vpre ++ CONS vh (vt ++ vsuf)`!
                // Let's prove `append_assoc` for `vpre`:
                let app_assoc_pre = {
                    let vx = tp.arena_mut().mk_fvar(35, bytes);
                    let p_aa = {
                        let xy = mk_append(tp.arena_mut(), byte, vx, sing_h);
                        let lhs = mk_append(tp.arena_mut(), byte, xy, t_suf);
                        let yz = mk_append(tp.arena_mut(), byte, sing_h, t_suf);
                        let rhs = mk_append(tp.arena_mut(), byte, vx, yz);
                        let eq = tp.arena_mut().mk_eq_typed(bytes, lhs, rhs);
                        mk_lam(tp.arena_mut(), 35, bytes, eq)
                    };
                    let yz = mk_append(tp.arena_mut(), byte, sing_h, t_suf);
                    let an1 = append_nil_step(&mut tp, nl, byte, sing_h);
                    let r_ts = tp.refl(t_suf);
                    let e1 = tp.app2_eq(app_c, an1, r_ts);
                    let an2 = append_nil_step(&mut tp, nl, byte, yz);
                    let an2_s = tp.sym(an2);
                    let bt0 = tp.beta(p_aa, nil_b);
                    let e0 = tp.trans(e1, an2_s);
                    let p0 = tp.eq_mp_rev(bt0, e0);
                    let p1 = {
                        let vw = tp.arena_mut().mk_fvar(36, byte);
                        let vws = tp.arena_mut().mk_fvar(37, bytes);
                        let c_w = mk_cons(tp.arena_mut(), byte, vw, vws);
                        let ih_a = tp.arena_mut().mk_app(p_aa, vws);
                        let a_iha = tp.assume(ih_a);
                        let bt_w = tp.beta(p_aa, vws);
                        let iha = tp.eq_mp(bt_w, a_iha);
                        let ac1 = append_cons_step(&mut tp, nl, byte, vw, vws, sing_h);
                        let e_1 = tp.app2_eq(app_c, ac1, r_ts);
                        let ws_sh = mk_append(tp.arena_mut(), byte, vws, sing_h);
                        let ac2 = append_cons_step(&mut tp, nl, byte, vw, ws_sh, t_suf);
                        let cons_b = tp.arena_mut().mk_const(C_CONS, vec![byte]);
                        let r_w = tp.refl(vw);
                        let e_2 = tp.app2_eq(cons_b, r_w, iha);
                        let ac3 = append_cons_step(&mut tp, nl, byte, vw, vws, yz);
                        let ac3_s = tp.sym(ac3);
                        let eq = tp.trans_chain(&[e_1, ac2, e_2, ac3_s]);
                        let bt_cw = tp.beta(p_aa, c_w);
                        let res = tp.eq_mp_rev(bt_cw, eq);
                        let d = tp.disch(l, ih_a, res);
                        tp.forall_intro_many(l, &[(36, byte), (37, bytes)], d)
                    };
                    let all_x = list_induction_step(&mut tp, nl, byte, p_aa, p0, p1);
                    tp.forall_elim(l, all_x, vpre)
                };
                let ac_sh = append_cons_step(&mut tp, nl, byte, vh, nil_b, t_suf);
                let an_ts = append_nil_step(&mut tp, nl, byte, t_suf);
                let cons_b = tp.arena_mut().mk_const(C_CONS, vec![byte]);
                let r_vh = tp.refl(vh);
                let rw_cb = tp.app2_eq(cons_b, r_vh, an_ts);
                let sh_ts_eq = tp.trans(ac_sh, rw_cb);
                let acons_s = tp.sym(acons);
                let sh_ts_eq2 = tp.trans(sh_ts_eq, acons_s);
                let rw_pre = tp.app2_eq(app_c, r_pre, sh_ts_eq2);
                let eq_pre_h = tp.trans_chain(&[app_assoc_pre, rw_pre, a_h]);
                let ih_inst = tp.forall_elim_many(l, ih, &[pre_h, vsuf]);
                let le64_vt_0 = tp.mp(l, ih_inst, eq_pre_h);

                // 3. Combine: `le64(b2ns (CONS vh vt)) = byte_to_nat vh + 256 * le64(b2ns vt) = 0 + 256 * 0 = 0`!
                let b2c_i = tp.inst_term(b2c, vec![(0, byte, vh), (1, bytes, vt)]);
                let e1 = tp.app_eq(c_le64, b2c_i);
                let b2n_h = mk_byte_to_nat(tp.arena_mut(), vh);
                let nat_t = tp.arena_mut().mk_app(c_b2ns, vt);
                let lnat = ty_list(tp.arena_mut(), nat);
                let e2 = tp.inst_term(l64_c, vec![(0, nat, b2n_h), (1, lnat, nat_t)]);
                let c_b2n = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
                let b2n_app = tp.app_eq(c_b2n, vh_eq_0);
                let b2n_h_0 = tp.trans(b2n_app, b0_eq_0);
                let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
                let p256 = tp.arena_mut().mk_const0(C_POW2_8);
                let r_p256 = tp.refl(p256);
                let m_app = tp.app2_eq(mul_c, r_p256, le64_vt_0);
                let m_0 = tp.trans(m_app, p256_z0);
                let e3 = tp.app2_eq(add_c, b2n_h_0, m_0);
                let az_0 = tp.inst_term(az, vec![(0, nat, nz)]);
                let eq = tp.trans_chain(&[e1, e2, e3, az_0]);
                let d = tp.disch(l, h, eq);
                let fa = tp.forall_intro_many(l, &[(31, bytes), (32, bytes)], d);
                let bt_cht = tp.beta(pred_ys, c_ht);
                let res = tp.eq_mp_rev(bt_cht, fa);
                let d_ih = tp.disch(l, ih_app, res);
                tp.forall_intro_many(l, &[(33, byte), (34, bytes)], d_ih)
            };
            list_induction_step(&mut tp, nl, byte, pred_ys, p_nil, p_cons)
        };

        // Instantiate `le64_zero_of_sub` on `ys = vb, pre = va, suf = vc` -> `C_KP_LE64 (C_KP_B2NS vb) = 0`!
        let bs_eq_abc = tp.trans(bs_eq_ar, e_bs1);
        let abc_eq_bs = tp.sym(bs_eq_abc);
        let sub_inst = tp.forall_elim_many(l, le64_zero_of_sub, &[vb, va, vc]);
        let le64_vb_0 = tp.mp(l, sub_inst, abc_eq_bs);

        // Now connect `C_POL_READ_LE64 vbs voff` to `C_KP_LE64 (C_KP_B2NS vb)` via `b2ns_read_le64_eq` + `b2ns_bslice_eq`!
        let r64_eq_r = ref_core(core, &mut tp, l64bridge.b2ns_read_le64_eq)?;
        let r64_i = tp.inst_term(r64_eq_r, vec![(0, bytes, vbs), (1, nat, voff)]);
        let e_r64 = tp.mp(l, r64_i, a_bnd); // read_le64 = le64(take(drop(b2ns bs) off) 8)
        let bsl_eq_r = ref_core(core, &mut tp, sbridge.b2ns_bslice_eq)?;
        let bsl_i2 = tp.inst_term(bsl_eq_r, vec![(0, bytes, vbs), (1, nat, voff), (2, nat, n8)]);
        let b2n_bsl = tp.mp(l, bsl_i2, a_bnd);
        let b2n_bsl_s = tp.sym(b2n_bsl);
        let c_b2ns = tp.arena_mut().mk_const0(C_KP_B2NS);
        let c_le64 = tp.arena_mut().mk_const0(C_KP_LE64);
        let b2n_vb = tp.app_eq(c_b2ns, bsl_eq_vb);
        let l64_bsl = tp.app_eq(c_le64, b2n_bsl_s);
        let l64_vb = tp.app_eq(c_le64, b2n_vb);
        let eq_r64_0 = tp.trans_chain(&[e_r64, l64_bsl, l64_vb, le64_vb_0]);
        let fls = tp.not_elim(l, a_nz, eq_r64_0);
        let e_c = tp.exists_elim(l, a_exc, 14, bytes, fls);
        let e_b = tp.exists_elim(l, ex2, 13, bytes, e_c);
        let e_r = tp.exists_elim(l, a_exr, 11, bytes, e_b);
        let fls_clean = tp.exists_elim(l, ex1, 10, bytes, e_r);
        let not_baz = tp.not_intro(l, baz_tm, fls_clean);
        let _ = tp.disch_many(l, &[h_bnd, h_nz], not_baz);
        let _ = pn8;
        admit_tp(core, &tp, "kp_ball_zero_neq_from_read_le64")?
    };

    Ok(PolicyWord64Bridge {
        le64_b2ns_inj,
        ball_zero_neq_from_read_le64,
    })
}

/// Exact `0x07` field bridges for all 45 `u64` (`0x301A_0048..=0x301A_0074`) and
/// 7 64-byte slice (`0x301A_0040..=0x301A_0046`) accessors in `specs/policy/policy_laws.hol`.
#[derive(Debug, Clone)]
pub struct PolicyFieldBridges {
    /// For each `(cid, off)` in `0x301A_0048..=0x301A_0074`:
    /// `⊢ C_LIST_LEN bs = mk_cf_num(816) ==> cid bs = C_KP_F64 (C_KP_B2NS bs) (mk_cf_num(off))`
    pub u64_fields: HashMap<u32, Hash>,
    /// For each `(cid, off)` in `0x301A_0040..=0x301A_0046`:
    /// `⊢ C_LIST_LEN bs = mk_cf_num(816) ==> C_KP_B2NS (cid bs) = C_KP_TAKE (C_KP_DROP (C_KP_B2NS bs) (mk_cf_num(off))) (mk_cf_num(64))`
    pub slice64_fields: HashMap<u32, Hash>,
}

pub fn admit_policy_field_bridges(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
    sbridge: &PolicySliceBridge,
    l64bridge: &PolicyLe64Bridge,
) -> Result<PolicyFieldBridges, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let mut u64_fields = HashMap::new();
    let mut slice64_fields = HashMap::new();

    // 45 u64 fields: `0x301A_0048` (off=8) and `0x301A_0049..=0x301A_0074` (off=464 + 8*i)
    let mut u64_list: Vec<(u32, u16)> = vec![(0x301A_0048, 8)];
    for i in 0u32..44 {
        u64_list.push((0x301A_0049 + i, (464 + 8 * i) as u16));
    }

    for (cid, off) in u64_list {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vbs = a.mk_fvar(0, bytes);
        let n816 = crate::num_lemmas::mk_cf_num(&mut a, 816);
        let lbs = mk_list_len(&mut a, byte, vbs);
        let h_len = a.mk_eq_typed(nat, lbs, n816);
        let mut tp = TheoryProof::new(&mut a);
        let a_len = tp.assume(h_len);

        // Unfold `cid vbs` -> `C_POL_READ_LE64 vbs off_u16_tm`
        let u_fld = unfold_const_app(core, &mut tp, cid, &[], &[vbs])?;
        let lo_b = (off & 0xFF) as u8;
        let hi_b = (off >> 8) as u8;
        let lo_tm = mk_byte_lit(tp.arena_mut(), lo_b);
        let hi_tm = mk_byte_lit(tp.arena_mut(), hi_b);
        let u16_r = ref_core(core, &mut tp, lemmas.pol_u16_le_eq)?;
        let u16_i = tp.inst_term(u16_r, vec![(0, byte, lo_tm), (1, byte, hi_tm)]);
        let b_lo = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, lo_b);
        let b_hi = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, hi_b);
        let p8 = ref_core(core, &mut tp, bundle.num.pow2_8_eq_num)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let m_rw = tp.app2_eq(mul_c, p8, b_hi);
        let m_val = crate::num_lemmas::prove_cf_mul(&mut tp, prov, &bundle.num, 256, u64::from(hi_b));
        let m_eq = tp.trans(m_rw, m_val);
        let a_rw = tp.app2_eq(add_c, b_lo, m_eq);
        let a_val = crate::num_lemmas::prove_cf_add(
            &mut tp,
            prov,
            &bundle.num,
            u64::from(lo_b),
            256 * u64::from(hi_b),
        );
        let off_eq_num = tp.trans_chain(&[u16_i, a_rw, a_val]); // off_u16_tm = mk_cf_num(off)
        let c_r64 = tp.arena_mut().mk_const0(C_POL_READ_LE64);
        let r_vbs = tp.refl(vbs);
        let rw_off = tp.app2_eq(c_r64, r_vbs, off_eq_num);
        let eq_1 = tp.trans(u_fld, rw_off); // cid vbs = C_POL_READ_LE64 vbs (mk_cf_num(off))

        // Prove `mk_cf_num(off) + mk_nat_lit(8) <= C_LIST_LEN vbs`
        let off_num = crate::num_lemmas::mk_cf_num(tp.arena_mut(), u64::from(off));
        let u8_eq = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 8);
        let r_off = tp.refl(off_num);
        let add_rw = tp.app2_eq(add_c, r_off, u8_eq);
        let add_val = crate::num_lemmas::prove_cf_add(&mut tp, prov, &bundle.num, u64::from(off), 8);
        let sum_eq = tp.trans(add_rw, add_val);
        let le_num = crate::num_lemmas::prove_cf_le(&mut tp, prov, &bundle.num, u64::from(off) + 8, 816)?;
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let rw_le = tp.app2_eq(le_c, sum_eq, a_len);
        let h_bnd = tp.eq_mp_rev(rw_le, le_num);

        let r64_r = ref_core(core, &mut tp, l64bridge.b2ns_read_le64_eq)?;
        let r64_i = tp.inst_term(r64_r, vec![(0, bytes, vbs), (1, nat, off_num)]);
        let eq_2 = tp.mp(l, r64_i, h_bnd);
        let c_b2ns = tp.arena_mut().mk_const0(C_KP_B2NS);
        let b2_bs = tp.arena_mut().mk_app(c_b2ns, vbs);
        let u_f64 = unfold_const_app(core, &mut tp, C_KP_F64, &[], &[b2_bs, off_num])?;
        let u_f64_s = tp.sym(u_f64);
        let eq_final = tp.trans_chain(&[eq_1, eq_2, u_f64_s]);
        let _ = tp.disch(l, h_len, eq_final);
        let h = admit_tp(core, &tp, &format!("kp_fld_u64_{cid:08x}"))?;
        u64_fields.insert(cid, h);
    }

    // 7 64-byte slice fields: `0x301A_0040..=0x301A_0046` (off = 16 + 64*i)
    for i in 0u32..7 {
        let cid = 0x301A_0040 + i;
        let off = (16 + 64 * i) as u16;
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vbs = a.mk_fvar(0, bytes);
        let n816 = crate::num_lemmas::mk_cf_num(&mut a, 816);
        let lbs = mk_list_len(&mut a, byte, vbs);
        let h_len = a.mk_eq_typed(nat, lbs, n816);
        let mut tp = TheoryProof::new(&mut a);
        let a_len = tp.assume(h_len);

        let u_fld = unfold_const_app(core, &mut tp, cid, &[], &[vbs])?;
        let eval_u16_num = |tp: &mut TheoryProof<'_>, val: u16| -> Result<Step, String> {
            let lo_b = (val & 0xFF) as u8;
            let hi_b = (val >> 8) as u8;
            let lo_tm = mk_byte_lit(tp.arena_mut(), lo_b);
            let hi_tm = mk_byte_lit(tp.arena_mut(), hi_b);
            let u16_r = ref_core(core, tp, lemmas.pol_u16_le_eq)?;
            let u16_i = tp.inst_term(u16_r, vec![(0, byte, lo_tm), (1, byte, hi_tm)]);
            let b_lo = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, &bundle.num, lo_b);
            let b_hi = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, &bundle.num, hi_b);
            let p8 = ref_core(core, tp, bundle.num.pow2_8_eq_num)?;
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let m_rw = tp.app2_eq(mul_c, p8, b_hi);
            let m_val = crate::num_lemmas::prove_cf_mul(tp, prov, &bundle.num, 256, u64::from(hi_b));
            let m_eq = tp.trans(m_rw, m_val);
            let a_rw = tp.app2_eq(add_c, b_lo, m_eq);
            let a_val = crate::num_lemmas::prove_cf_add(
                tp,
                prov,
                &bundle.num,
                u64::from(lo_b),
                256 * u64::from(hi_b),
            );
            Ok(tp.trans_chain(&[u16_i, a_rw, a_val]))
        };
        let off_eq = eval_u16_num(&mut tp, off)?;
        let len64_eq = eval_u16_num(&mut tp, 64)?;
        let c_bsl = tp.arena_mut().mk_const0(C_POL_BSLICE);
        let r_vbs = tp.refl(vbs);
        let rw_bsl = tp.app_many_eq(c_bsl, &[r_vbs, off_eq, len64_eq]);
        let eq_1 = tp.trans(u_fld, rw_bsl);
        let c_b2ns = tp.arena_mut().mk_const0(C_KP_B2NS);
        let eq_1b = tp.app_eq(c_b2ns, eq_1);

        let off_num = crate::num_lemmas::mk_cf_num(tp.arena_mut(), u64::from(off));
        let n64_num = crate::num_lemmas::mk_cf_num(tp.arena_mut(), 64);
        let add_val = crate::num_lemmas::prove_cf_add(&mut tp, prov, &bundle.num, u64::from(off), 64);
        let le_num = crate::num_lemmas::prove_cf_le(&mut tp, prov, &bundle.num, u64::from(off) + 64, 816)?;
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let rw_le = tp.app2_eq(le_c, add_val, a_len);
        let h_bnd = tp.eq_mp_rev(rw_le, le_num);

        let bsl_r = ref_core(core, &mut tp, sbridge.b2ns_bslice_eq)?;
        let bsl_i = tp.inst_term(bsl_r, vec![(0, bytes, vbs), (1, nat, off_num), (2, nat, n64_num)]);
        let eq_2 = tp.mp(l, bsl_i, h_bnd);
        let eq_final = tp.trans(eq_1b, eq_2);
        let _ = tp.disch(l, h_len, eq_final);
        let h = admit_tp(core, &tp, &format!("kp_fld_s64_{cid:08x}"))?;
        slice64_fields.insert(cid, h);
    }

    Ok(PolicyFieldBridges {
        u64_fields,
        slice64_fields,
    })
}

/// Exact `0x07` equalities `C_POL_N* = mk_cf_num(val)` for all 8 numeric constants
/// (`0x301A_001A..=0x301A_0021`) in `specs/policy/policy_laws.hol`.
#[derive(Debug, Clone)]
pub struct PolicyConstEqs {
    pub const_eqs: HashMap<u32, (u64, Hash)>,
}

pub fn admit_policy_const_eqs(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
) -> Result<PolicyConstEqs, String> {
    let prov = &bundle.chkvm.prov_holw;
    let mut const_eqs = HashMap::new();

    // `C_POL_ONE = mk_cf_num(1)`
    {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_POL_ONE, &[], &[])?;
        let u1 = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 1);
        let _ = tp.trans(u, u1);
        let h = admit_tp(core, &tp, "kp_pol_c_one")?;
        const_eqs.insert(C_POL_ONE, (1, h));
    }

    // `C_POL_N4, N5, N8, N128, N816, N10000` (each is `u16_le(lo, hi)`)
    for (cid, val) in [
        (C_POL_N4, 4u64),
        (C_POL_N5, 5),
        (C_POL_N8, 8),
        (C_POL_N128, 128),
        (C_POL_N816, 816),
        (C_POL_N10000, 10000),
    ] {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, cid, &[], &[])?;
        let lo_b = (val & 0xFF) as u8;
        let hi_b = ((val >> 8) & 0xFF) as u8;
        let lo_tm = mk_byte_lit(tp.arena_mut(), lo_b);
        let hi_tm = mk_byte_lit(tp.arena_mut(), hi_b);
        let u16_r = ref_core(core, &mut tp, lemmas.pol_u16_le_eq)?;
        let u16_i = tp.inst_term(u16_r, vec![(0, byte, lo_tm), (1, byte, hi_tm)]);
        let b_lo = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, lo_b);
        let b_hi = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, hi_b);
        let p8 = ref_core(core, &mut tp, bundle.num.pow2_8_eq_num)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let m_rw = tp.app2_eq(mul_c, p8, b_hi);
        let m_val = crate::num_lemmas::prove_cf_mul(&mut tp, prov, &bundle.num, 256, u64::from(hi_b));
        let m_eq = tp.trans(m_rw, m_val);
        let a_rw = tp.app2_eq(add_c, b_lo, m_eq);
        let a_val = crate::num_lemmas::prove_cf_add(
            &mut tp,
            prov,
            &bundle.num,
            u64::from(lo_b),
            256 * u64::from(hi_b),
        );
        let _ = tp.trans_chain(&[u, u16_i, a_rw, a_val]);
        let h = admit_tp(core, &tp, &format!("kp_pol_c_{val}"))?;
        const_eqs.insert(cid, (val, h));
    }

    // `C_POL_N65536 = mk_cf_num(65536)`
    {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_POL_N65536, &[], &[])?;
        let ff_tm = mk_byte_lit(tp.arena_mut(), 0xFF);
        let u16_r = ref_core(core, &mut tp, lemmas.pol_u16_le_eq)?;
        let u16_i = tp.inst_term(u16_r, vec![(0, byte, ff_tm), (1, byte, ff_tm)]);
        let b_ff = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, &bundle.num, 0xFF);
        let p8 = ref_core(core, &mut tp, bundle.num.pow2_8_eq_num)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let m_rw = tp.app2_eq(mul_c, p8, b_ff);
        let m_val = crate::num_lemmas::prove_cf_mul(&mut tp, prov, &bundle.num, 256, 255);
        let m_eq = tp.trans(m_rw, m_val);
        let a_rw = tp.app2_eq(add_c, b_ff, m_eq);
        let a_val = crate::num_lemmas::prove_cf_add(&mut tp, prov, &bundle.num, 255, 256 * 255);
        let e_65535 = tp.trans_chain(&[u16_i, a_rw, a_val]);
        let s_e = tp.app_eq(suc_c, e_65535);
        let s_val = crate::num_lemmas::prove_cf_suc(&mut tp, prov, &bundle.num, 65535);
        let _ = tp.trans_chain(&[u, s_e, s_val]);
        let h = admit_tp(core, &tp, "kp_pol_c_65536")?;
        const_eqs.insert(C_POL_N65536, (65536, h));
    }

    Ok(PolicyConstEqs { const_eqs })
}

/// Recursive `0x07` rewriter translating any `specs/policy/policy_laws.hol` (`0x301A_xxxx`)
/// expression into canonical `archive_theories` logic + `Nat` + `C_KP_F64` form.
#[allow(clippy::too_many_arguments)]
fn rewrite_pol_expr(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    lemmas: &PolicyLawsLemmas,
    narith: &PolicyNatArith,
    fbridges: &PolicyFieldBridges,
    ceqs: &PolicyConstEqs,
    pol_rollout_dom_eq: Option<Hash>,
    l: &archive_theories::logic::LogicHashes,
    len_hyps: &HashMap<TermId, Step>,
    tm: TermId,
) -> Result<Step, String> {
    let nat = ty_nat(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let kind = tp
        .arena_mut()
        .terms
        .get(tm)
        .map_err(|e| format!("rewrite_pol_expr get: {e:?}"))?
        .clone();
    match kind {
        holw_core::hol::TermKind::Const(cid, ref targs) if targs.is_empty() => {
            if let Some(&(_, h)) = ceqs.const_eqs.get(&cid) {
                return ref_core(core, tp, h);
            }
            match cid {
                C_POL_TRUE => ref_core(core, tp, lemmas.pol_true_eq),
                C_POL_FALSE => ref_core(core, tp, lemmas.pol_false_eq),
                C_POL_AND => ref_core(core, tp, lemmas.pol_and_eq),
                C_POL_OR => ref_core(core, tp, lemmas.pol_or_eq),
                C_POL_IMP => ref_core(core, tp, lemmas.pol_imp_eq),
                C_POL_NOT => ref_core(core, tp, lemmas.pol_not_eq),
                _ => Ok(tp.refl(tm)),
            }
        }
        holw_core::hol::TermKind::App(_, _) => {
            // Collect spine `(head, args)`
            let mut args = Vec::new();
            let mut cur = tm;
            while let Ok(holw_core::hol::TermKind::App(f, x)) = tp.arena_mut().terms.get(cur) {
                let (f_id, x_id) = (*f, *x);
                args.push(x_id);
                cur = f_id;
            }
            args.reverse();
            let head_const = match tp.arena_mut().terms.get(cur) {
                Ok(holw_core::hol::TermKind::Const(cid, targs)) if targs.is_empty() => Some(*cid),
                _ => None,
            };
            if let Some(cid) = head_const {
                // 1. `u64` field accessor `0x301A_0048..=0x301A_0074` applied to `s` with `len s = 816`
                if args.len() == 1 {
                    if let (Some(&fh), Some(&h_len)) =
                        (fbridges.u64_fields.get(&cid), len_hyps.get(&args[0]))
                    {
                        let r = ref_core(core, tp, fh)?;
                        let ri = tp.inst_term(r, vec![(0, bytes, args[0])]);
                        return Ok(tp.mp(l, ri, h_len));
                    }
                    if cid == C_POL_POW2 {
                        let ea = rewrite_pol_expr(
                            core, tp, lemmas, narith, fbridges, ceqs, pol_rollout_dom_eq, l, len_hyps, args[0],
                        )?;
                        let (_, _, ra) = dest_eq_res(tp, ea.concl, "rw pow2")?;
                        let c_p2 = tp.arena_mut().mk_const0(C_POL_POW2);
                        let e1 = tp.app_eq(c_p2, ea);
                        let p2_r = ref_core(core, tp, narith.pol_pow2_eq)?;
                        let e2 = tp.inst_term(p2_r, vec![(0, nat, ra)]);
                        return Ok(tp.trans(e1, e2));
                    }
                }
                // 2. Binary arithmetic `C_POL_LE`, `C_POL_LT`, `C_POL_ADD`, `C_POL_MUL`
                if args.len() == 2
                    && matches!(cid, C_POL_LE | C_POL_LT | C_POL_ADD | C_POL_MUL)
                {
                    let ea = rewrite_pol_expr(
                        core, tp, lemmas, narith, fbridges, ceqs, pol_rollout_dom_eq, l, len_hyps, args[0],
                    )?;
                    let eb = rewrite_pol_expr(
                        core, tp, lemmas, narith, fbridges, ceqs, pol_rollout_dom_eq, l, len_hyps, args[1],
                    )?;
                    let (_, _, ra) = dest_eq_res(tp, ea.concl, "rw bin a")?;
                    let (_, _, rb) = dest_eq_res(tp, eb.concl, "rw bin b")?;
                    let c_op = tp.arena_mut().mk_const0(cid);
                    let e1 = tp.app2_eq(c_op, ea, eb);
                    let eq_h = match cid {
                        C_POL_LE => narith.pol_le_eq,
                        C_POL_LT => narith.pol_lt_eq,
                        C_POL_ADD => narith.pol_add_eq,
                        _ => narith.pol_mul_eq,
                    };
                    let op_r = ref_core(core, tp, eq_h)?;
                    let e2 = tp.inst_term(op_r, vec![(0, nat, ra), (1, nat, rb)]);
                    return Ok(tp.trans(e1, e2));
                }
                // 3. Domain predicates: unfold and recursively rewrite!
                let unfold_arity = match cid {
                    C_POL_DYADIC_LE => Some(4usize),
                    C_POL_DYADIC_ADD_EQ | C_POL_DYADIC_ADD_LE | C_POL_ROLLOUT_RATIO => Some(6),
                    C_POL_METRIC_DOM => Some(5),
                    _ => None,
                };
                if unfold_arity == Some(args.len()) {
                    let u = unfold_const_app(core, tp, cid, &[], &args)?;
                    let (_, _, ur) = dest_eq_res(tp, u.concl, "rw dom")?;
                    let eq_r = rewrite_pol_expr(
                        core, tp, lemmas, narith, fbridges, ceqs, pol_rollout_dom_eq, l, len_hyps, ur,
                    )?;
                    return Ok(tp.trans(u, eq_r));
                }
                if cid == C_POL_ROLLOUT_DOM && args.len() == 5 {
                    if let Some(rd_h) = pol_rollout_dom_eq {
                        let mut ea = Vec::with_capacity(5);
                        let mut ra = Vec::with_capacity(5);
                        for &arg in &args {
                            let e = rewrite_pol_expr(
                                core, tp, lemmas, narith, fbridges, ceqs, pol_rollout_dom_eq, l,
                                len_hyps, arg,
                            )?;
                            let (_, _, r) = dest_eq_res(tp, e.concl, "rw rdom arg")?;
                            ea.push(e);
                            ra.push(r);
                        }
                        let c_rd = tp.arena_mut().mk_const0(C_POL_ROLLOUT_DOM);
                        let e1 = tp.app_many_eq(c_rd, &ea);
                        let rd_r = ref_core(core, tp, rd_h)?;
                        let e2 = tp.inst_term(
                            rd_r,
                            vec![
                                (0, nat, ra[0]),
                                (1, nat, ra[1]),
                                (2, nat, ra[2]),
                                (3, nat, ra[3]),
                                (4, nat, ra[4]),
                            ],
                        );
                        return Ok(tp.trans(e1, e2));
                    }
                }
            }
            // Default: recurse on `(f, x)`
            let (f_id, x_id) = dest_app_res(tp, tm, "rw app")?;
            let ef = rewrite_pol_expr(
                core, tp, lemmas, narith, fbridges, ceqs, pol_rollout_dom_eq, l, len_hyps, f_id,
            )?;
            let ex = rewrite_pol_expr(
                core, tp, lemmas, narith, fbridges, ceqs, pol_rollout_dom_eq, l, len_hyps, x_id,
            )?;
            Ok(tp.mk_comb(ef, ex))
        }
        _ => Ok(tp.refl(tm)),
    }
}

/// Exact `0x07` rewritten clause equalities for Clauses 3, 5, 6, 7
/// (`C_POL_CLAUSE_i ... = <canonical Nat + C_KP_F64 formula>`).
#[derive(Debug, Clone)]
pub struct PolicyClauseRewrites {
    pub pol_rollout_dom_eq: Hash,
    pub clause3_eq: Hash,
    pub clause4_eq: Hash,
    pub clause5_eq: Hash,
    pub clause6_eq: Hash,
    pub clause7_eq: Hash,
}

pub fn admit_policy_clause_rewrites(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
    narith: &PolicyNatArith,
    fbridges: &PolicyFieldBridges,
    ceqs: &PolicyConstEqs,
) -> Result<PolicyClauseRewrites, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;

    // `pol_rollout_dom_eq`: `⊢ C_POL_ROLLOUT_DOM a b c d e = (C_NAT_LT b a /\ C_NAT_LT (d*(a+c)) (2^e*(a-b)))`
    let pol_rollout_dom_eq = {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let vd = a.mk_fvar(3, nat);
        let ve = a.mk_fvar(4, nat);
        let lhs_std = mk_nat_lt(&mut a, vb, va);
        let ac = mk_nat_add(&mut a, va, vc);
        let d_ac = mk_nat_mul(&mut a, vd, ac);
        let p2e = mk_nat_pow2(&mut a, ve);
        let sub_ab = mk_nat_sub(&mut a, va, vb);
        let p2e_sub = mk_nat_mul(&mut a, p2e, sub_ab);
        let rhs_std = mk_nat_lt(&mut a, d_ac, p2e_sub);
        let clean = mk_c_and(&mut a, lhs_std, rhs_std);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_POL_ROLLOUT_DOM, &[], &[va, vb, vc, vd, ve])?;
        let (_, rdom_tm, ur) = dest_eq_res(&tp, u.concl, "rdom")?;
        let (and_app, rhs_raw) = dest_app_res(&tp, ur, "rdom and")?;
        let (_, lhs_raw) = dest_app_res(&tp, and_app, "rdom lhs")?;
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let empty = HashMap::new();
        let eq_lhs = rewrite_pol_expr(
            core, &mut tp, lemmas, narith, fbridges, ceqs, None, l, &empty, lhs_raw,
        )?;
        let r_rhs_raw = tp.refl(rhs_raw);
        let rw_and = mk_comb2(&mut tp, pa, eq_lhs, r_rhs_raw);
        let u_clean_and = tp.trans(u, rw_and); // rdom_tm = (lhs_std /\ rhs_raw)

        // Under `lhs_std` (`vb < va`), prove `vb <= va` -> `C_POL_SUB va vb = C_NAT_SUB va vb` -> `rhs_raw = rhs_std`!
        let prove_rhs_eq = |tp: &mut TheoryProof<'_>, h_lt: Step| -> Result<Step, String> {
            let le_refl = ref_core(core, tp, prov.nat_le_refl)?;
            let le_suc = ref_core(core, tp, prov.nat_le_suc_r)?;
            let le_tr = ref_core(core, tp, prov.nat_le_trans)?;
            let b_le_b = tp.inst_term(le_refl, vec![(0, nat, vb)]);
            let ls_i = tp.inst_term(le_suc, vec![(0, nat, vb), (1, nat, vb)]);
            let b_le_sb = tp.mp(l, ls_i, b_le_b);
            let u_lt = unfold_const_app(core, tp, C_NAT_LT, &[], &[vb, va])?;
            let sb_le_a = tp.eq_mp(u_lt, h_lt);
            let sb = mk_nat_suc(tp.arena_mut(), vb);
            let tr_i = tp.inst_term(le_tr, vec![(0, nat, vb), (1, nat, sb), (2, nat, va)]);
            let b_le_a = tp.mp_many(l, tr_i, &[b_le_sb, sb_le_a]);
            let psub_r = ref_core(core, tp, narith.pol_sub_eq)?;
            let psub_i = tp.inst_term(psub_r, vec![(0, nat, va), (1, nat, vb)]);
            let sub_eq = tp.mp(l, psub_i, b_le_a);
            // `rhs_raw = C_POL_LT (C_POL_MUL d (C_POL_ADD a c)) (C_POL_MUL (C_POL_POW2 e) (C_POL_SUB a b))`
            let (lt_app, r_arg) = dest_app_res(tp, rhs_raw, "rdom lt")?;
            let (_, l_arg) = dest_app_res(tp, lt_app, "rdom lt l")?;
            let eq_l = rewrite_pol_expr(
                core, tp, lemmas, narith, fbridges, ceqs, None, l, &empty, l_arg,
            )?;
            let (m_app, s_arg) = dest_app_res(tp, r_arg, "rdom mul")?;
            let (_, p2_arg) = dest_app_res(tp, m_app, "rdom p2")?;
            let eq_p2 = rewrite_pol_expr(
                core, tp, lemmas, narith, fbridges, ceqs, None, l, &empty, p2_arg,
            )?;
            let _ = s_arg;
            let c_pmul = tp.arena_mut().mk_const0(C_POL_MUL);
            let e_m1 = tp.app2_eq(c_pmul, eq_p2, sub_eq);
            let pm_r = ref_core(core, tp, narith.pol_mul_eq)?;
            let e_m2 = tp.inst_term(pm_r, vec![(0, nat, p2e), (1, nat, sub_ab)]);
            let eq_r = tp.trans(e_m1, e_m2);
            let c_plt = tp.arena_mut().mk_const0(C_POL_LT);
            let e_lt1 = tp.app2_eq(c_plt, eq_l, eq_r);
            let plt_r = ref_core(core, tp, narith.pol_lt_eq)?;
            let e_lt2 = tp.inst_term(plt_r, vec![(0, nat, d_ac), (1, nat, p2e_sub)]);
            Ok(tp.trans(e_lt1, e_lt2))
        };

        let fwd = {
            let a_rd = tp.assume(rdom_tm);
            let cj = tp.eq_mp(u_clean_and, a_rd);
            let h_lt = tp.conj_l(l, cj);
            let h_rr = tp.conj_r(l, cj);
            let eq_r = prove_rhs_eq(&mut tp, h_lt)?;
            let h_rs = tp.eq_mp(eq_r, h_rr);
            tp.conj(l, h_lt, h_rs)
        };
        let bwd = {
            let a_cl = tp.assume(clean);
            let h_lt = tp.conj_l(l, a_cl);
            let h_rs = tp.conj_r(l, a_cl);
            let eq_r = prove_rhs_eq(&mut tp, h_lt)?;
            let h_rr = tp.eq_mp_rev(eq_r, h_rs);
            let cj = tp.conj(l, h_lt, h_rr);
            tp.eq_mp_rev(u_clean_and, cj)
        };
        let _ = tp.deduct(bwd, fwd);
        admit_tp(core, &tp, "kp_pol_rollout_dom_eq")?
    };

    let rewrite_1arg_clause = |core: &mut Core, cid: u32, name: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vsn = a.mk_fvar(0, bytes);
        let n816 = crate::num_lemmas::mk_cf_num(&mut a, 816);
        let lsn = mk_list_len(&mut a, byte, vsn);
        let h_len = a.mk_eq_typed(nat, lsn, n816);
        let mut tp = TheoryProof::new(&mut a);
        let a_len = tp.assume(h_len);
        let mut len_hyps = HashMap::new();
        len_hyps.insert(vsn, a_len);
        let u = unfold_const_app(core, &mut tp, cid, &[], &[vsn])?;
        let (_, _, ur) = dest_eq_res(&tp, u.concl, name)?;
        let rw = rewrite_pol_expr(
            core,
            &mut tp,
            lemmas,
            narith,
            fbridges,
            ceqs,
            Some(pol_rollout_dom_eq),
            l,
            &len_hyps,
            ur,
        )?;
        let eq = tp.trans(u, rw);
        let _ = tp.disch(l, h_len, eq);
        admit_tp(core, &tp, name)
    };

    let rewrite_2arg_clause = |core: &mut Core, cid: u32, name: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_k_policy_all_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vsc = a.mk_fvar(0, bytes);
        let vsn = a.mk_fvar(1, bytes);
        let n816 = crate::num_lemmas::mk_cf_num(&mut a, 816);
        let lsc = mk_list_len(&mut a, byte, vsc);
        let lsn = mk_list_len(&mut a, byte, vsn);
        let h_lc = a.mk_eq_typed(nat, lsc, n816);
        let h_ln = a.mk_eq_typed(nat, lsn, n816);
        let mut tp = TheoryProof::new(&mut a);
        let a_lc = tp.assume(h_lc);
        let a_ln = tp.assume(h_ln);
        let mut len_hyps = HashMap::new();
        len_hyps.insert(vsc, a_lc);
        len_hyps.insert(vsn, a_ln);
        let u = unfold_const_app(core, &mut tp, cid, &[], &[vsc, vsn])?;
        let (_, _, ur) = dest_eq_res(&tp, u.concl, name)?;
        let rw = rewrite_pol_expr(
            core,
            &mut tp,
            lemmas,
            narith,
            fbridges,
            ceqs,
            Some(pol_rollout_dom_eq),
            l,
            &len_hyps,
            ur,
        )?;
        let eq = tp.trans(u, rw);
        let _ = tp.disch_many(l, &[h_lc, h_ln], eq);
        admit_tp(core, &tp, name)
    };

    let clause3_eq = rewrite_1arg_clause(core, C_POL_CLAUSE_3, "kp_clause3_nat_eq")?;
    let clause4_eq = rewrite_1arg_clause(core, C_POL_CLAUSE_4, "kp_clause4_nat_eq")?;
    let clause5_eq = rewrite_2arg_clause(core, C_POL_CLAUSE_5, "kp_clause5_nat_eq")?;
    let clause6_eq = rewrite_1arg_clause(core, C_POL_CLAUSE_6, "kp_clause6_nat_eq")?;
    let clause7_eq = rewrite_2arg_clause(core, C_POL_CLAUSE_7, "kp_clause7_nat_eq")?;

    Ok(PolicyClauseRewrites {
        pol_rollout_dom_eq,
        clause3_eq,
        clause4_eq,
        clause5_eq,
        clause6_eq,
        clause7_eq,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn real_policy_laws_105_defs_and_non_vacuity_disproof_0x07() {
        let cas = std::env::temp_dir().join(format!("wrela_kpolicy_unit_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cas);
        let mut core = Core::open(&cas).expect("Core::open");
        let bundle = CheckerForgeBundle::admit(&mut core).expect("CheckerForgeBundle::admit");
        let policy_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../specs/policy/policy_laws.hol");
        let admitted =
            admit_real_policy_laws(&mut core, &policy_path).expect("admit_real_policy_laws");
        assert_eq!(admitted.def_count, 105);

        let lemmas = admit_policy_laws_lemmas_and_disproof(&mut core, &bundle)
            .expect("admit_policy_laws_lemmas_and_disproof");
        let disproof = core
            .kernel()
            .get_thm(&lemmas.non_vacuity_disproof)
            .expect("disproof thm");
        assert!(
            disproof.hyps.is_empty(),
            "non-vacuity disproof must have 0 hyps"
        );
        assert_eq!(
            disproof.used_axioms.0 & !holw_sdk::v2::ALLOWED_AXIOMS_V2,
            0,
            "non-vacuity disproof must be <= 0x07"
        );
        println!(
            "PASS: 105 real policy_laws.hol defs + 0x07 non-vacuity disproof admitted (used_axioms=0x{:02x})",
            disproof.used_axioms.0
        );
        let _ = std::fs::remove_dir_all(&cas);
    }

    #[test]
    fn k_policy_chkisa_exec_positive_and_all_negative_controls() {
        use archive_theories::chkvm::{exec_chkisa_ref, pack_chk_env_bytes, VmStatus};
        use holw_sdk::v2::Digest128;

        let sig_ctx = vec![0x5Au8; 64];
        let kp = build_k_policy_checker(&sig_ctx).expect("build_k_policy_checker");
        let h_pol = [0xA1u8; POLICY_HASH_LEN];
        let h_con = [0xB2u8; POLICY_HASH_LEN];
        let (s0, s1, s2) = PolicyStateV2::sample_chain(&h_pol, &h_con);

        let run_case = |sc: &[u8], cur: &PolicyStateV2, new: &PolicyStateV2| -> VmStatus {
            let mut pkg = sc.to_vec();
            pkg.extend_from_slice(&encode_policy_claim_canon_bytes(
                &h_pol,
                &h_con,
                &cur.encode(),
                &new.encode(),
            ));
            let env = pack_chk_env_bytes(&Digest128([0u8; 128]), &pkg, &[]).expect("pack");
            let out = exec_chkisa_ref(&kp.compiled.code, &env, 500_000).expect("exec");
            out.status
        };

        // Positive 1: cold_install (S_0 -> S_1)
        assert_eq!(run_case(&sig_ctx, &s0, &s1), VmStatus::Accept, "cold_install must Accept");
        // Positive 2: ProvedUpgrade (S_1 -> S_2)
        assert_eq!(run_case(&sig_ctx, &s1, &s2), VmStatus::Accept, "ProvedUpgrade must Accept");

        // Negative controls for ALL 7 clauses:
        // C1a: wrong policy hash
        let mut bad = s2.clone();
        bad.policy_hash_64[0] ^= 1;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C1b: wrong contract hash
        let mut bad = s2.clone();
        bad.contract_hash_64[0] ^= 1;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C1c: stale epoch
        let mut bad = s2.clone();
        bad.epoch = s1.epoch;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C2: broken hash chain
        let mut bad = s2.clone();
        bad.prev_state_hash[0] ^= 1;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C2b: chain_verified = 0
        let mut bad = s2.clone();
        bad.chain_verified = 0;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C3: unverified migration
        let mut bad = s2.clone();
        bad.upg_flag_1 = 0;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C4: failed rollout dominance
        let mut bad = s2.clone();
        bad.v_lo = bad.v_hi;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C5: dyadic risk > budget
        let mut bad = s2.clone();
        bad.step_risk_num = 64;
        bad.cum_risk_num = 64;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C6: tamper flag != 0
        let mut bad = s2.clone();
        bad.tamper_flag_0 = 1;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // C7: RefThm isolation flag != 0
        let mut bad = s2.clone();
        bad.ref_thm_iso_flag = 1;
        assert_eq!(run_case(&sig_ctx, &s1, &bad), VmStatus::Reject);
        // Tampered ctx -> Reject
        let mut bad_sc = sig_ctx.clone();
        bad_sc[0] ^= 1;
        assert_eq!(run_case(&bad_sc, &s1, &s2), VmStatus::Reject);
        // Non-policy claim -> Fallback (2)
        let mut non_pol_pkg = sig_ctx.clone();
        non_pol_pkg.extend_from_slice(&[0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]);
        let env = pack_chk_env_bytes(&Digest128([0u8; 128]), &non_pol_pkg, &[]).expect("pack");
        let out = exec_chkisa_ref(&kp.compiled.code, &env, 500_000).expect("exec");
        assert_eq!(out.status, VmStatus::Fallback, "non-policy claim must Fallback (2)");

        println!(
            "PASS: K_policy ChkISA ({} instrs) accepted cold_install + ProvedUpgrade and rejected all 12 negative controls!",
            kp.compiled.n_instrs
        );
    }

    #[test]
    fn k_policy_ctx_0x07_and_sig_ctx_invariant() {
        let cas = std::env::temp_dir().join(format!("wrela_kpolicy_ctx_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cas);
        let mut core = Core::open(&cas).expect("Core::open");
        let bundle = CheckerForgeBundle::admit(&mut core).expect("CheckerForgeBundle::admit");
        let policy_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../specs/policy/policy_laws.hol");
        admit_real_policy_laws(&mut core, &policy_path).expect("admit_real_policy_laws");
        let lemmas = admit_policy_laws_lemmas_and_disproof(&mut core, &bundle)
            .expect("admit_policy_laws_lemmas_and_disproof");
        let kctx = admit_k_policy_ctx(&mut core, &bundle, &lemmas).expect("admit_k_policy_ctx");
        let rdefs =
            admit_k_policy_reflect_defs(&mut core, &bundle).expect("admit_k_policy_reflect_defs");
        for &h in &[
            rdefs.mem_slice_zero,
            rdefs.mem_slice_suc,
            rdefs.mem_slice_len,
            rdefs.mem_slice_split,
            rdefs.htm_of_nat_zero,
            rdefs.htm_of_nat_suc,
            rdefs.htm_of_bytes_nil,
            rdefs.htm_of_bytes_cons,
            rdefs.enc_bytes_lit_nil,
            rdefs.enc_bytes_lit_cons,
        ] {
            let thm = core.kernel().get_thm(&h).expect("rdef thm");
            assert!(thm.hyps.is_empty());
            assert_eq!(thm.used_axioms.0 & !holw_sdk::v2::ALLOWED_AXIOMS_V2, 0);
        }
        for &h in &kctx.ctx_hashes {
            let thm = core.kernel().get_thm(&h).expect("ctx thm");
            assert!(thm.hyps.is_empty(), "ctx thm must have 0 hyps");
            assert_eq!(
                thm.used_axioms.0 & !holw_sdk::v2::ALLOWED_AXIOMS_V2,
                0,
                "ctx thm must be <= 0x07"
            );
        }
        let kp = build_k_policy_checker(&kctx.sig_ctx_bytes).expect("build_k_policy_checker");
        let mut ctx_total = 0usize;
        for (idx, &h) in kctx.ctx_hashes.iter().enumerate() {
            let thm = core.kernel().get_thm(&h).expect("ctx thm");
            let v2_t = legacy_term_to_v2(core.kernel().arena(), thm.concl).expect("v2");
            let b = encode_pkg(&[], &[], &[], &v2_t).expect("enc");
            let sz = b.len() - 12;
            ctx_total += sz;
            println!("  ctx[{idx:2}] = {sz} bytes");
        }
        println!(
            "PASS: KPolicyCtx ({} genuine 0x07 thms, sig={}B + ctx={}B = {}B) -> K_policy {} instrs!",
            kctx.ctx_hashes.len(),
            kctx.sig_ctx_bytes.len() - ctx_total,
            ctx_total,
            kctx.sig_ctx_bytes.len(),
            kp.compiled.n_instrs
        );
        // Benchmark Phase 1 `prove_bytes_eq_chunked` on the first 248B segment with chunk_size=8!
        let t_p1 = std::time::Instant::now();
        let ram = crate::synth::admit_cf_ram_theorems(&mut core, &bundle).expect("ram");
        let mut synth = crate::synth::ProofSynth::new(kp.compiled.code.clone(), 8);
        let (p1, next_pc) = synth
            .prove_bytes_eq_chunked(
                &mut core,
                &bundle,
                &ram,
                &kp.compiled,
                &kp.sig_ctx_specs[0],
                kp.pc_after_header,
                "kp_sc_0",
            )
            .expect("prove_bytes_eq_chunked");
        println!(
            "PASS: Phase 1 segment[0] ({} bytes -> {} RefThm chunks, next_pc={next_pc}, wall={:.2}s)",
            p1.byte_count,
            p1.chunk_thms.len(),
            t_p1.elapsed().as_secs_f64()
        );
        let _ = std::fs::remove_dir_all(&cas);
    }

    #[test]
    fn k_policy_sync_to_live_seed_0x07() {
        use archive_theories::chkvm::compute_pin_reflect_defgraph;
        use holw_core::seed::SeedCore;

        let cas = std::env::temp_dir().join(format!("wrela_kpolicy_seed_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cas);
        let mut core = Core::open(&cas).expect("Core::open");
        let chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
        let pin = compute_pin_reflect_defgraph(&core).expect("pin");
        let bundle = CheckerForgeBundle::from_chkvm(&mut core, chkvm).expect("bundle");
        let policy_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../specs/policy/policy_laws.hol");
        admit_real_policy_laws(&mut core, &policy_path).expect("admit_real_policy_laws");
        let lemmas = admit_policy_laws_lemmas_and_disproof(&mut core, &bundle)
            .expect("admit_policy_laws_lemmas_and_disproof");
        let kctx = admit_k_policy_ctx(&mut core, &bundle, &lemmas).expect("admit_k_policy_ctx");
        let _rdefs =
            admit_k_policy_reflect_defs(&mut core, &bundle).expect("admit_k_policy_reflect_defs");
        let _bridge = admit_k_policy_bridge_lemmas(&mut core, &bundle, &lemmas, &kctx)
            .expect("admit_k_policy_bridge_lemmas");
        let _narith =
            admit_policy_nat_arith(&mut core, &bundle, &lemmas).expect("admit_policy_nat_arith");
        let _sbridge = admit_policy_slice_bridge(&mut core, &bundle, &lemmas, &_bridge, &_narith)
            .expect("admit_policy_slice_bridge");
        let _l64bridge =
            admit_policy_le64_bridge(&mut core, &bundle, &lemmas, &kctx, &_narith, &_sbridge)
                .expect("admit_policy_le64_bridge");
        let _w64bridge = admit_policy_word64_bridge(
            &mut core,
            &bundle,
            &lemmas,
            &kctx,
            &_sbridge,
            &_l64bridge,
        )
        .expect("admit_policy_word64_bridge");
        let _fbridges =
            admit_policy_field_bridges(&mut core, &bundle, &lemmas, &_sbridge, &_l64bridge)
                .expect("admit_policy_field_bridges");
        let _ceqs =
            admit_policy_const_eqs(&mut core, &bundle, &lemmas).expect("admit_policy_const_eqs");
        let _crews = admit_policy_clause_rewrites(
            &mut core,
            &bundle,
            &lemmas,
            &_narith,
            &_fbridges,
            &_ceqs,
        )
        .expect("admit_policy_clause_rewrites");

        let mut seed = SeedCore::spawn().expect("SeedCore::spawn");
        let sync = crate::step_synth::sync_core_to_seed(&core, &cas, &mut seed)
            .expect("sync_core_to_seed");
        assert_eq!(sync.max_axioms & !holw_sdk::v2::ALLOWED_AXIOMS_V2, 0);
        let dg = seed.defgraph().expect("defgraph");
        assert_eq!(dg, pin.0, "SeedCore defgraph must match PIN_REFLECT_DEFGRAPH");
        for &h in &kctx.ctx_hashes {
            let v2 = sync.legacy_to_v2.get(&h).expect("ctx thm synced to SeedCore");
            assert!(seed.has_thm(&v2.0).expect("has_thm ctx"));
        }
        let dis_v2 = sync
            .legacy_to_v2
            .get(&lemmas.non_vacuity_disproof)
            .expect("disproof synced");
        assert!(seed.has_thm(&dis_v2.0).expect("has_thm disproof"));
        let spec_dis_v2 = sync
            .legacy_to_v2
            .get(&kctx.spec_ok_non_vacuity)
            .expect("spec_ok disproof synced");
        assert!(seed.has_thm(&spec_dis_v2.0).expect("has_thm spec_ok disproof"));
        seed.close().expect("close");
        println!(
            "PASS: live SeedCore sync ({} records, max_axioms=0x{:02x}, defgraph==PIN_REFLECT_DEFGRAPH, sig_ctx={}B)",
            sync.records.len(),
            sync.max_axioms,
            kctx.sig_ctx_bytes.len()
        );
        let _ = std::fs::remove_dir_all(&cas);
    }
}
