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
    mk_list_fold, mk_nat_suc, mk_nat_zero, mk_nil, ty_nat, C_APPEND, C_CONS, C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_byte_to_nat, mk_htm_app, mk_htm_const, mk_list_len, mk_nat_add, mk_nat_div,
    mk_nat_le, mk_nat_lit, mk_nat_mod, mk_nat_mul, mk_nat_pow2, mk_nat_rec, mk_nat_to_byte,
    ty_byte, ty_bytes_v2, ty_htm, ty_hty, C_BCONS, C_BNIL, C_BYTE_TO_NAT, C_LIST_LEN, C_NAT_ADD,
    C_NAT_LE, C_NAT_LT, C_NAT_MUL, C_NIB_BASE,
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

    // 13. `pol_add_zero`, `pol_add_suc`, `pol_mul_zero`
    let (pol_add_zero, pol_add_suc) =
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
) -> Result<(Hash, Hash), String> {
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

    Ok((pol_add_zero, pol_add_suc))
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
    pub sig_ctx_spec: CheckBytesSpec,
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

    // Phase 1: Rule 5.4 `sig ++ ctx` verification via `emit_check_bytes_exact_chunked`
    let mut b_sc = IrBuilder::new();
    let sig_ctx_spec = emit_check_bytes_exact_chunked(
        &mut b_sc,
        v3,
        OFF_PKG_START,
        sig_ctx_bytes,
        v1,
        v2,
        ReturnCode::Reject,
    );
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
        sig_ctx_spec,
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

/// Genuine, non-vacuous `0x07` (`hyps = 0`) context theorem bundle for `K_policy`,
/// derived verbatim from the real `specs/policy/policy_laws.hol` definitions
/// (`0x301A_0000..=0x301A_0100`). ZERO unconditional `ActivateAuthorized` lemma!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KPolicyCtx {
    /// Ordered list of admitted `0x07` theorem hashes passed as `ctx` in `.chk`.
    pub ctx_hashes: Vec<Hash>,
    /// Exact byte-invariant `sig ++ ctx` prefix (stripped of the 60,455-byte claim).
    pub sig_ctx_bytes: Vec<u8>,
    /// Individual named handles into `ctx_hashes`.
    pub pol_activate_intro: Hash,
    pub pol_imp_elim: Hash,
    pub pol_and_intro: Hash,
    pub pol_or_intro_l: Hash,
    pub pol_or_intro_r: Hash,
    pub pol_imp_intro_triv: Hash,
    pub pol_imp_intro_contra: Hash,
    pub pol_mul_eq_nat_mul: Hash,
    pub pol_mul_suc: Hash,
    pub pol_pow2_eq_nat_pow2: Hash,
    pub pol_pow2_zero: Hash,
    pub pol_pow2_suc: Hash,
    pub pol_le_eq_nat_le: Hash,
    pub pol_le_intro: Hash,
    pub pol_lt_eq_nat_lt: Hash,
    pub pol_lt_intro: Hash,
    pub pol_not_all_zero_intro: Hash,
    pub pol_bytes_neq_intro: Hash,
    pub pol_byte_neq_intro: Hash,
    pub pol_nat_neq_intro: Hash,
    pub pol_nib_anchor: Hash,
    pub pol_clause_intros: [Hash; 7],
}

fn mk_pol_imp(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_POL_IMP);
    mk_app2(a, c, p, q)
}

fn mk_pol_or(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_POL_OR);
    mk_app2(a, c, p, q)
}

fn mk_pol_not(a: &mut HolArena, p: TermId) -> TermId {
    let c = a.mk_const0(C_POL_NOT);
    a.mk_app(c, p)
}

/// Converts `⊢ C_IMP p q` into `⊢ C_POL_IMP p q` using `pol_imp_eq`.
fn to_pol_imp(
    tp: &mut TheoryProof<'_>,
    pol_imp_eq_step: Step,
    step_c_imp: Step,
) -> Result<Step, String> {
    let (imp_f, q) = dest_app_res(tp, step_c_imp.concl, "to_pol_imp q")?;
    let (_, p) = dest_app_res(tp, imp_f, "to_pol_imp p")?;
    let rp = tp.refl(p);
    let rq = tp.refl(q);
    let rw = mk_comb2(tp, pol_imp_eq_step, rp, rq);
    Ok(tp.eq_mp_rev(rw, step_c_imp))
}

/// Proves `⊢ C_POL_IMP (0x301a0081 hp hc sc sn) (... (C_POL_IMP (0x301a0087 sc sn) (0x301a0100 hp hc sc sn)))`
/// directly from the real `0x301a0100` in `specs/policy/policy_laws.hol`!
fn prove_pol_activate_intro(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
) -> Result<Hash, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let mut a = TheoryArena::new();
    register_policy_laws_sigs(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let vhp = a.mk_fvar(0, bytes);
    let vhc = a.mk_fvar(1, bytes);
    let vsc = a.mk_fvar(2, bytes);
    let vsn = a.mk_fvar(3, bytes);
    let mut tp = TheoryProof::new(&mut a);

    let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
    let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
    let u = unfold_const_app(core, &mut tp, C_ACTIVATE_AUTHORIZED, &[], &[vhp, vhc, vsc, vsn])?;
    let (_, _, rhs) = dest_eq_res(&tp, u.concl, "act_intro rhs")?;

    // Extract the 7 real clause terms `c1..c7` from `0x301a0100`'s unfolded RHS
    let mut clauses = Vec::with_capacity(7);
    let mut cur = rhs;
    for _ in 0..6 {
        let (f, rest) = dest_app_res(&tp, cur, "act_intro and_r")?;
        let (_, lhs) = dest_app_res(&tp, f, "act_intro and_l")?;
        clauses.push(lhs);
        cur = rest;
    }
    clauses.push(cur);

    let a_cl: Vec<Step> = clauses.iter().map(|&c| tp.assume(c)).collect();
    let mut acc = a_cl[6];
    for k in (0..6).rev() {
        let cj = tp.conj(l, a_cl[k], acc);
        let r1 = tp.refl(a_cl[k].concl);
        let r2 = tp.refl(acc.concl);
        let rw = mk_comb2(&mut tp, pa, r1, r2);
        acc = tp.eq_mp_rev(rw, cj);
    }
    let mut res = tp.eq_mp_rev(u, acc);
    for &c in clauses.iter().rev() {
        let d = tp.disch(l, c, res);
        res = to_pol_imp(&mut tp, pi, d)?;
    }
    let _ = res;
    admit_tp(core, &tp, "k_policy_activate_intro")
}

/// Proves the primitive logic bridge `⊢ HTM_IMP (C_POL_IMP p q) (HTM_IMP p q)` (using
/// raw `CONST_EQ` encoding matching `prov_holw_v2::C_HTM_IMP`), plus `pol_and_intro`,
/// `pol_or_intro_l/r`, `pol_imp_intro_triv/contra`.
#[allow(clippy::type_complexity)]
fn prove_pol_logic_ctx_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash), String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;

    // 1. `pol_imp_elim`: `⊢ HTM_IMP (C_POL_IMP p q) (HTM_IMP p q)`
    let pol_imp_elim = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let pi_tm = mk_pol_imp(&mut a, vp, vq);
        let mut tp = TheoryProof::new(&mut a);
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        // First prove `C_IMP (C_POL_IMP p q) (C_IMP p q)`
        let a_pi = tp.assume(pi_tm);
        let rp = tp.refl(vp);
        let rq = tp.refl(vq);
        let rw_pi = mk_comb2(&mut tp, pi, rp, rq);
        let c_imp_pq = tp.eq_mp(rw_pi, a_pi);
        let d_outer = tp.disch(l, pi_tm, c_imp_pq);

        // Directly unfold `C_IMP (C_POL_IMP p q) (C_IMP p q)` into raw `CONST_EQ` form matching `C_HTM_IMP`!
        let (dh_imp, dc_imp, _) = lookup_const_def_thm(core, C_IMP, tp.arena_mut())?;
        let d_imp = tp.ref_thm_concl(dh_imp, dc_imp);
        let (dh_and, dc_and, _) = lookup_const_def_thm(core, C_AND, tp.arena_mut())?;
        let d_and = tp.ref_thm_concl(dh_and, dc_and);
        let (dh_t, dc_t, _) = lookup_const_def_thm(core, C_TRUE, tp.arena_mut())?;
        let d_t = tp.ref_thm_concl(dh_t, dc_t);

        let unfold_and_prim = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId| -> Result<Step, String> {
            let u_a = tp.unfold_const_app(d_and, &[x, y]);
            // RHS is `(\f. f x y) = (\f. f C_TRUE C_TRUE)`. Rewrite `C_TRUE` inside the RHS lambda!
            let bb = tp.arena_mut().ty_fun(b, b);
            let bbb = tp.arena_mut().ty_fun(b, bb);
            let bbb_b = tp.arena_mut().ty_fun(bbb, b);
            let vf = tp.arena_mut().mk_fvar(99, bbb);
            let r_f = tp.refl(vf);
            let f_t1 = tp.mk_comb(r_f, d_t);
            let f_tt = tp.mk_comb(f_t1, d_t);
            let abs_tt = tp.abs(99, bbb, f_tt);
            let (_, _, u_rhs) = dest_eq_res(tp, u_a.concl, "u_and rhs")?;
            let (_, lhs_lam, _) = dest_eq_res(tp, u_rhs, "u_and eq")?;
            let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![bbb_b]);
            let r_lhs = tp.refl(lhs_lam);
            let rw = tp.app2_eq(eq_c, r_lhs, abs_tt);
            Ok(tp.trans(u_a, rw))
        };
        let unfold_imp_prim = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId| -> Result<Step, String> {
            let u_i = tp.unfold_const_app(d_imp, &[x, y]);
            let u_a = unfold_and_prim(tp, x, y)?;
            let eq_b = tp.arena_mut().mk_const(CONST_EQ, vec![b]);
            let r_x = tp.refl(x);
            let rw = tp.app2_eq(eq_b, u_a, r_x);
            Ok(tp.trans(u_i, rw))
        };

        let u_inner = unfold_imp_prim(&mut tp, vp, vq)?;
        let (_, _, inner_prim) = dest_eq_res(&tp, u_inner.concl, "inner_prim")?;
        let u_outer = unfold_imp_prim(&mut tp, pi_tm, inner_prim)?;
        let imp_c = tp.arena_mut().mk_const0(C_IMP);
        let r_pi = tp.refl(pi_tm);
        let rw_in = tp.app2_eq(imp_c, r_pi, u_inner);
        let eq_all = tp.trans(rw_in, u_outer);
        let _ = tp.eq_mp(eq_all, d_outer);
        admit_tp(core, &tp, "k_policy_imp_elim")?
    };

    // 2. `pol_and_intro`: `⊢ C_POL_IMP p (C_POL_IMP q (C_POL_AND p q))`
    let pol_and_intro = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let ap = tp.assume(vp);
        let aq = tp.assume(vq);
        let cj = tp.conj(l, ap, aq);
        let rp = tp.refl(vp);
        let rq = tp.refl(vq);
        let rw = mk_comb2(&mut tp, pa, rp, rq);
        let pand = tp.eq_mp_rev(rw, cj);
        let d1 = tp.disch(l, vq, pand);
        let p1 = to_pol_imp(&mut tp, pi, d1)?;
        let d2 = tp.disch(l, vp, p1);
        let _ = to_pol_imp(&mut tp, pi, d2)?;
        admit_tp(core, &tp, "k_policy_and_intro")?
    };

    // 3. `pol_or_intro_l`: `⊢ C_POL_IMP p (C_POL_OR p q)`
    let pol_or_intro_l = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let mut tp = TheoryProof::new(&mut a);
        let po = ref_core(core, &mut tp, lemmas.pol_or_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let ap = tp.assume(vp);
        let disj = tp.or_intro_l(l, ap, vq);
        let rp = tp.refl(vp);
        let rq = tp.refl(vq);
        let rw = mk_comb2(&mut tp, po, rp, rq);
        let por = tp.eq_mp_rev(rw, disj);
        let d = tp.disch(l, vp, por);
        let _ = to_pol_imp(&mut tp, pi, d)?;
        admit_tp(core, &tp, "k_policy_or_intro_l")?
    };

    // 4. `pol_or_intro_r`: `⊢ C_POL_IMP q (C_POL_OR p q)`
    let pol_or_intro_r = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let mut tp = TheoryProof::new(&mut a);
        let po = ref_core(core, &mut tp, lemmas.pol_or_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let aq = tp.assume(vq);
        let disj = tp.or_intro_r(l, vp, aq);
        let rp = tp.refl(vp);
        let rq = tp.refl(vq);
        let rw = mk_comb2(&mut tp, po, rp, rq);
        let por = tp.eq_mp_rev(rw, disj);
        let d = tp.disch(l, vq, por);
        let _ = to_pol_imp(&mut tp, pi, d)?;
        admit_tp(core, &tp, "k_policy_or_intro_r")?
    };

    // 5. `pol_imp_intro_triv`: `⊢ C_POL_IMP q (C_POL_IMP p q)`
    let pol_imp_intro_triv = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let mut tp = TheoryProof::new(&mut a);
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let aq = tp.assume(vq);
        let d1 = tp.disch(l, vp, aq);
        let p1 = to_pol_imp(&mut tp, pi, d1)?;
        let d2 = tp.disch(l, vq, p1);
        let _ = to_pol_imp(&mut tp, pi, d2)?;
        admit_tp(core, &tp, "k_policy_imp_intro_triv")?
    };

    // 6. `pol_imp_intro_contra`: `⊢ C_POL_IMP (C_POL_NOT p) (C_POL_IMP p q)`
    let pol_imp_intro_contra = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let np = mk_pol_not(&mut a, vp);
        let mut tp = TheoryProof::new(&mut a);
        let pn = ref_core(core, &mut tp, lemmas.pol_not_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let a_np = tp.assume(np);
        let rp = tp.refl(vp);
        let rw = tp.mk_comb(pn, rp);
        let c_np = tp.eq_mp(rw, a_np);
        let ap = tp.assume(vp);
        let fls = tp.not_elim(l, c_np, ap);
        let pq = tp.false_elim(l, fls, vq);
        let d1 = tp.disch(l, vp, pq);
        let p1 = to_pol_imp(&mut tp, pi, d1)?;
        let d2 = tp.disch(l, np, p1);
        let _ = to_pol_imp(&mut tp, pi, d2)?;
        admit_tp(core, &tp, "k_policy_imp_intro_contra")?
    };

    Ok((
        pol_imp_elim,
        pol_and_intro,
        pol_or_intro_l,
        pol_or_intro_r,
        pol_imp_intro_triv,
        pol_imp_intro_contra,
    ))
}

/// Proves `0x301a0014 x y = C_NAT_MUL x y` + `pol_mul_suc`,
/// `0x301a0015 e = C_NAT_POW2 e` + `pol_pow2_zero/suc`,
/// `0x301a0010 a b = C_NAT_LE a b` + `pol_le_intro`,
/// `0x301a0011 a b = C_NAT_LT a b` + `pol_lt_intro`.
#[allow(clippy::type_complexity)]
fn prove_pol_arith_ctx_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash, Hash, Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // Helper: prove `0x301a0012 x y = C_NAT_ADD x y` from `pol_add_zero` & `pol_add_suc`
    let pol_add_eq_nat = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let padd = a.mk_const0(C_POL_ADD);
        let lhs = mk_app2(&mut a, padd, vx, vy);
        let rhs = mk_nat_add(&mut a, vx, vy);
        let eq = a.mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(&mut a, 0, nat, eq);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let paz = ref_core(core, &mut tp, lemmas.pol_add_zero)?;
        let pas = ref_core(core, &mut tp, lemmas.pol_add_suc)?;
        let naz = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let nas = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let p0 = {
            let e1 = tp.inst_term(paz, vec![(1, nat, vy)]);
            let e2 = tp.inst_term(naz, vec![(0, nat, vy)]);
            let e2s = tp.sym(e2);
            let e = tp.trans(e1, e2s);
            let bt = tp.beta(pred, nz);
            tp.eq_mp_rev(bt, e)
        };
        let ps = {
            let vk = tp.arena_mut().mk_fvar(2, nat);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let ih_app = tp.arena_mut().mk_app(pred, vk);
            let a_ih = tp.assume(ih_app);
            let bt_k = tp.beta(pred, vk);
            let ih = tp.eq_mp(bt_k, a_ih);
            let e1 = tp.inst_term(pas, vec![(0, nat, vk), (1, nat, vy)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let e2 = tp.app_eq(suc_c, ih);
            let e3 = tp.inst_term(nas, vec![(0, nat, vk), (1, nat, vy)]);
            let e3s = tp.sym(e3);
            let e = tp.trans_chain(&[e1, e2, e3s]);
            let bt_s = tp.beta(pred, sk);
            let res = tp.eq_mp_rev(bt_s, e);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 2, nat, d)
        };
        let all_x = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all_x, vx);
        admit_tp(core, &tp, "k_policy_add_eq_nat")?
    };

    // 1. `pol_mul_eq_nat_mul`: `⊢ 0x301a0014 x y = C_NAT_MUL x y`
    let pol_mul_eq_nat_mul = {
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
        let nz = mk_nat_zero(&mut a);
        let padd_c = a.mk_const0(C_POL_ADD);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, lemmas.pol_forall_eq)?;
        let pf_rel = tp.inst_type(pf_raw, vec![(0, rel_ty)]);
        let pf_nat = tp.inst_type(pf_raw, vec![(0, nat)]);
        let add_eq = ref_core(core, &mut tp, pol_add_eq_nat)?;
        let m0 = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;

        let u_mul = unfold_const_app(core, &mut tp, C_POL_MUL, &[], &[vx, vy])?;
        let (_, _, ch_tm) = dest_eq_res(&tp, u_mul.concl, "pmul ch")?;
        let (_, pred_raw) = dest_app_res(&tp, ch_tm, "pmul pred")?;

        let r_0_0 = mk_app2(tp.arena_mut(), vrel, nz, nz);
        let r_a_r = mk_app2(tp.arena_mut(), vrel, va, vr);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let add_rx = mk_app2(tp.arena_mut(), padd_c, vr, vx);
        let r_sa_add = mk_app2(tp.arena_mut(), vrel, sa, add_rx);
        let r_y_ro = mk_app2(tp.arena_mut(), vrel, vy, vr_o);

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
            let r_concl = tp.refl(r_y_ro);
            let imp = mk_comb2(&mut tp, pi, conj, r_concl);
            let abs_rel = tp.abs(4, rel_ty, imp);
            let fa_rel = tp.mk_comb(pf_rel, abs_rel);
            tp.trans(pred_ro, fa_rel)
        };
        let (_, _, p_std_ro) = dest_eq_res(&tp, eq_pred_ro.concl, "pmul p_std")?;
        let (_, body_rel) = dest_app_res(&tp, p_std_ro, "pmul fa")?;
        let bt_rel = tp.beta(body_rel, vrel);
        let (_, _, rel_imp) = dest_eq_res(&tp, bt_rel.concl, "pmul bt")?;
        let (imp_f, _) = dest_app_res(&tp, rel_imp, "pmul imp")?;
        let (_, hyp_rel) = dest_app_res(&tp, imp_f, "pmul hyp")?;

        // Existence: `vrel y (C_NAT_MUL y x)` by induction on `y`
        let a_hyp = tp.assume(hyp_rel);
        let h_base = tp.conj_l(l, a_hyp);
        let h_step = tp.conj_r(l, a_hyp);
        let mul_yx = mk_nat_mul(tp.arena_mut(), vy, vx);
        let ind_body = mk_app2(tp.arena_mut(), vrel, vy, mul_yx);
        let ind_pred = mk_lam(tp.arena_mut(), 1, nat, ind_body);
        let p0 = {
            let m0_x = tp.inst_term(m0, vec![(0, nat, vx)]);
            let m0_s = tp.sym(m0_x);
            let vrel_0 = tp.arena_mut().mk_app(vrel, nz);
            let rw = tp.app_eq(vrel_0, m0_s);
            let s = tp.eq_mp(rw, h_base);
            let bt = tp.beta(ind_pred, nz);
            tp.eq_mp_rev(bt, s)
        };
        let ps = {
            let vk = tp.arena_mut().mk_fvar(10, nat);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let ih_app = tp.arena_mut().mk_app(ind_pred, vk);
            let a_ih = tp.assume(ih_app);
            let bt_k = tp.beta(ind_pred, vk);
            let r_k = tp.eq_mp(bt_k, a_ih);
            let mul_kx = mk_nat_mul(tp.arena_mut(), vk, vx);
            let s1 = tp.forall_elim_many(l, h_step, &[vk, mul_kx]);
            let r_sk = tp.mp(l, s1, r_k);
            let ae = tp.inst_term(add_eq, vec![(0, nat, mul_kx), (1, nat, vx)]);
            let ac_i = tp.inst_term(ac, vec![(0, nat, mul_kx), (1, nat, vx)]);
            let ms_i = tp.inst_term(ms, vec![(0, nat, vk), (1, nat, vx)]);
            let ms_s = tp.sym(ms_i);
            let eq_val = tp.trans_chain(&[ae, ac_i, ms_s]);
            let vrel_sk = tp.arena_mut().mk_app(vrel, sk);
            let rw = tp.app_eq(vrel_sk, eq_val);
            let goal = tp.eq_mp(rw, r_sk);
            let bt_s = tp.beta(ind_pred, sk);
            let res = tp.eq_mp_rev(bt_s, goal);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 10, nat, d)
        };
        let all_y = nat_induction_step(&mut tp, nl, ind_pred, p0, ps);
        let r_y = tp.forall_elim(l, all_y, vy);
        let d_rel = tp.disch(l, hyp_rel, r_y);
        let p_std_val = tp.forall_intro(l, 4, rel_ty, d_rel);
        let eq_pred_val = tp.inst_term(eq_pred_ro, vec![(5, nat, mul_yx)]);
        let p_raw_val = tp.eq_mp_rev(eq_pred_val, p_std_val);

        // Uniqueness: `r_eq = \a r. r = C_NAT_MUL a x`
        let r_uniq = {
            let vn1 = tp.arena_mut().mk_fvar(11, nat);
            let vr1 = tp.arena_mut().mk_fvar(12, nat);
            let mn1x = mk_nat_mul(tp.arena_mut(), vn1, vx);
            let eq = tp.arena_mut().mk_eq_typed(nat, vr1, mn1x);
            mk_lam_many(tp.arena_mut(), &[(11, nat), (12, nat)], eq)
        };
        let pr_ro_tm = tp.arena_mut().mk_app(pred_raw, vr_o);
        let a_pr = tp.assume(pr_ro_tm);
        let std_ro = tp.eq_mp(eq_pred_ro, a_pr);
        let inst_rel = tp.forall_elim(l, std_ro, r_uniq);
        let base_u = {
            let m0_x = tp.inst_term(m0, vec![(0, nat, vx)]);
            let m0_s = tp.sym(m0_x);
            let bt = tp.beta_n(r_uniq, &[nz, nz]);
            tp.eq_mp_rev(bt, m0_s)
        };
        let step_u = {
            let vn1 = tp.arena_mut().mk_fvar(11, nat);
            let vr1 = tp.arena_mut().mk_fvar(12, nat);
            let h_tm = mk_app2(tp.arena_mut(), r_uniq, vn1, vr1);
            let a_h = tp.assume(h_tm);
            let bt1 = tp.beta_n(r_uniq, &[vn1, vr1]);
            let eq_r1 = tp.eq_mp(bt1, a_h);
            let ae = tp.inst_term(add_eq, vec![(0, nat, vr1), (1, nat, vx)]);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_vx = tp.refl(vx);
            let rw1 = tp.app2_eq(add_c, eq_r1, r_vx);
            let mn1x = mk_nat_mul(tp.arena_mut(), vn1, vx);
            let ac_i = tp.inst_term(ac, vec![(0, nat, mn1x), (1, nat, vx)]);
            let ms_i = tp.inst_term(ms, vec![(0, nat, vn1), (1, nat, vx)]);
            let ms_s = tp.sym(ms_i);
            let eq_f = tp.trans_chain(&[ae, rw1, ac_i, ms_s]);
            let sn1 = mk_nat_suc(tp.arena_mut(), vn1);
            let add_r1x = mk_app2(tp.arena_mut(), padd_c, vr1, vx);
            let bt2 = tp.beta_n(r_uniq, &[sn1, add_r1x]);
            let res = tp.eq_mp_rev(bt2, eq_f);
            let d = tp.disch(l, h_tm, res);
            tp.forall_intro_many(l, &[(11, nat), (12, nat)], d)
        };
        let cj_u = tp.conj(l, base_u, step_u);
        let r_u = tp.mp(l, inst_rel, cj_u);
        let bt_u = tp.beta_n(r_uniq, &[vy, vr_o]);
        let ro_eq = tp.eq_mp(bt_u, r_u);

        let ch_inst = tp.choice_inst(l, nat, pred_raw, mul_yx);
        let p_ch = tp.mp(l, ch_inst, p_raw_val);
        let d_ro = tp.disch(l, pr_ro_tm, ro_eq);
        let uniq_ch = tp.inst_term(d_ro, vec![(5, nat, ch_tm)]);
        let ch_eq = tp.mp(l, uniq_ch, p_ch);
        let _ = tp.trans(u_mul, ch_eq);
        admit_tp(core, &tp, "k_policy_mul_eq_nat_mul_rev")?
    };

    // 2. `pol_mul_suc`: `⊢ 0x301a0014 x (S y) = 0x301a0012 (0x301a0014 x y) x`
    let pol_mul_suc = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let sy = mk_nat_suc(&mut a, vy);
        let mut tp = TheoryProof::new(&mut a);
        let pm = ref_core(core, &mut tp, pol_mul_eq_nat_mul)?;
        let pa_eq = ref_core(core, &mut tp, pol_add_eq_nat)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let e1 = tp.inst_term(pm, vec![(0, nat, vx), (1, nat, sy)]);
        let e2 = tp.inst_term(ms, vec![(0, nat, vy), (1, nat, vx)]);
        let mul_yx = mk_nat_mul(tp.arena_mut(), vy, vx);
        let e3 = tp.inst_term(ac, vec![(0, nat, vx), (1, nat, mul_yx)]);
        let pm2 = tp.inst_term(pm, vec![(0, nat, vx), (1, nat, vy)]);
        let pm2_s = tp.sym(pm2);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let r_vx = tp.refl(vx);
        let e4 = tp.app2_eq(add_c, pm2_s, r_vx);
        let pmul_c = tp.arena_mut().mk_const0(C_POL_MUL);
        let pmul_xy = mk_app2(tp.arena_mut(), pmul_c, vx, vy);
        let e5 = tp.inst_term(pa_eq, vec![(0, nat, pmul_xy), (1, nat, vx)]);
        let e5_s = tp.sym(e5);
        let _ = tp.trans_chain(&[e1, e2, e3, e4, e5_s]);
        admit_tp(core, &tp, "k_policy_mul_suc")?
    };

    // 3. `pol_pow2_eq_nat_pow2`: `⊢ 0x301a0015 e = C_NAT_POW2 e`
    let pol_pow2_eq_nat_pow2 = {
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
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_suc(&mut a, nz);
        let padd_c = a.mk_const0(C_POL_ADD);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, lemmas.pol_forall_eq)?;
        let pf_rel = tp.inst_type(pf_raw, vec![(0, rel_ty)]);
        let pf_nat = tp.inst_type(pf_raw, vec![(0, nat)]);
        let add_eq = ref_core(core, &mut tp, pol_add_eq_nat)?;
        let p2_0 = ref_core(core, &mut tp, prov.nat_pow2_zero)?;
        let p2_s = ref_core(core, &mut tp, prov.nat_pow2_suc)?;

        let u_p2 = unfold_const_app(core, &mut tp, C_POL_POW2, &[], &[ve])?;
        let (_, _, ch_tm) = dest_eq_res(&tp, u_p2.concl, "pp2 ch")?;
        let (_, pred_raw) = dest_app_res(&tp, ch_tm, "pp2 pred")?;

        let r_0_1 = mk_app2(tp.arena_mut(), vrel, nz, n1);
        let r_a_r = mk_app2(tp.arena_mut(), vrel, va, vr);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let add_rr = mk_app2(tp.arena_mut(), padd_c, vr, vr);
        let r_sa_add = mk_app2(tp.arena_mut(), vrel, sa, add_rr);
        let r_e_ro = mk_app2(tp.arena_mut(), vrel, ve, vr_o);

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
            let r_base = tp.refl(r_0_1);
            let conj = mk_comb2(&mut tp, pa, r_base, fa_a);
            let r_concl = tp.refl(r_e_ro);
            let imp = mk_comb2(&mut tp, pi, conj, r_concl);
            let abs_rel = tp.abs(4, rel_ty, imp);
            let fa_rel = tp.mk_comb(pf_rel, abs_rel);
            tp.trans(pred_ro, fa_rel)
        };
        let (_, _, p_std_ro) = dest_eq_res(&tp, eq_pred_ro.concl, "pp2 p_std")?;
        let (_, body_rel) = dest_app_res(&tp, p_std_ro, "pp2 fa")?;
        let bt_rel = tp.beta(body_rel, vrel);
        let (_, _, rel_imp) = dest_eq_res(&tp, bt_rel.concl, "pp2 bt")?;
        let (imp_f, _) = dest_app_res(&tp, rel_imp, "pp2 imp")?;
        let (_, hyp_rel) = dest_app_res(&tp, imp_f, "pp2 hyp")?;

        let a_hyp = tp.assume(hyp_rel);
        let h_base = tp.conj_l(l, a_hyp);
        let h_step = tp.conj_r(l, a_hyp);
        let p2_e = mk_nat_pow2(tp.arena_mut(), ve);
        let ind_body = mk_app2(tp.arena_mut(), vrel, ve, p2_e);
        let ind_pred = mk_lam(tp.arena_mut(), 0, nat, ind_body);
        let p0 = {
            let p2_0s = tp.sym(p2_0);
            let vrel_0 = tp.arena_mut().mk_app(vrel, nz);
            let rw = tp.app_eq(vrel_0, p2_0s);
            let s = tp.eq_mp(rw, h_base);
            let bt = tp.beta(ind_pred, nz);
            tp.eq_mp_rev(bt, s)
        };
        let ps = {
            let vk = tp.arena_mut().mk_fvar(10, nat);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let ih_app = tp.arena_mut().mk_app(ind_pred, vk);
            let a_ih = tp.assume(ih_app);
            let bt_k = tp.beta(ind_pred, vk);
            let r_k = tp.eq_mp(bt_k, a_ih);
            let p2_k = mk_nat_pow2(tp.arena_mut(), vk);
            let s1 = tp.forall_elim_many(l, h_step, &[vk, p2_k]);
            let r_sk = tp.mp(l, s1, r_k);
            let ae = tp.inst_term(add_eq, vec![(0, nat, p2_k), (1, nat, p2_k)]);
            let p2_sk = tp.inst_term(p2_s, vec![(0, nat, vk)]);
            let p2_sk_s = tp.sym(p2_sk);
            let eq_val = tp.trans(ae, p2_sk_s);
            let vrel_sk = tp.arena_mut().mk_app(vrel, sk);
            let rw = tp.app_eq(vrel_sk, eq_val);
            let goal = tp.eq_mp(rw, r_sk);
            let bt_s = tp.beta(ind_pred, sk);
            let res = tp.eq_mp_rev(bt_s, goal);
            let d = tp.disch(l, ih_app, res);
            tp.forall_intro(l, 10, nat, d)
        };
        let all_e = nat_induction_step(&mut tp, nl, ind_pred, p0, ps);
        let r_e = tp.forall_elim(l, all_e, ve);
        let d_rel = tp.disch(l, hyp_rel, r_e);
        let p_std_val = tp.forall_intro(l, 4, rel_ty, d_rel);
        let eq_pred_val = tp.inst_term(eq_pred_ro, vec![(5, nat, p2_e)]);
        let p_raw_val = tp.eq_mp_rev(eq_pred_val, p_std_val);

        let r_uniq = {
            let vn1 = tp.arena_mut().mk_fvar(11, nat);
            let vr1 = tp.arena_mut().mk_fvar(12, nat);
            let p2n = mk_nat_pow2(tp.arena_mut(), vn1);
            let eq = tp.arena_mut().mk_eq_typed(nat, vr1, p2n);
            mk_lam_many(tp.arena_mut(), &[(11, nat), (12, nat)], eq)
        };
        let pr_ro_tm = tp.arena_mut().mk_app(pred_raw, vr_o);
        let a_pr = tp.assume(pr_ro_tm);
        let std_ro = tp.eq_mp(eq_pred_ro, a_pr);
        let inst_rel = tp.forall_elim(l, std_ro, r_uniq);
        let base_u = {
            let p2_0s = tp.sym(p2_0);
            let bt = tp.beta_n(r_uniq, &[nz, n1]);
            tp.eq_mp_rev(bt, p2_0s)
        };
        let step_u = {
            let vn1 = tp.arena_mut().mk_fvar(11, nat);
            let vr1 = tp.arena_mut().mk_fvar(12, nat);
            let h_tm = mk_app2(tp.arena_mut(), r_uniq, vn1, vr1);
            let a_h = tp.assume(h_tm);
            let bt1 = tp.beta_n(r_uniq, &[vn1, vr1]);
            let eq_r1 = tp.eq_mp(bt1, a_h);
            let ae = tp.inst_term(add_eq, vec![(0, nat, vr1), (1, nat, vr1)]);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let rw1 = tp.app2_eq(add_c, eq_r1, eq_r1);
            let p2_sn = tp.inst_term(p2_s, vec![(0, nat, vn1)]);
            let p2_sn_s = tp.sym(p2_sn);
            let eq_f = tp.trans_chain(&[ae, rw1, p2_sn_s]);
            let sn1 = mk_nat_suc(tp.arena_mut(), vn1);
            let add_r1 = mk_app2(tp.arena_mut(), padd_c, vr1, vr1);
            let bt2 = tp.beta_n(r_uniq, &[sn1, add_r1]);
            let res = tp.eq_mp_rev(bt2, eq_f);
            let d = tp.disch(l, h_tm, res);
            tp.forall_intro_many(l, &[(11, nat), (12, nat)], d)
        };
        let cj_u = tp.conj(l, base_u, step_u);
        let r_u = tp.mp(l, inst_rel, cj_u);
        let bt_u = tp.beta_n(r_uniq, &[ve, vr_o]);
        let ro_eq = tp.eq_mp(bt_u, r_u);

        let ch_inst = tp.choice_inst(l, nat, pred_raw, p2_e);
        let p_ch = tp.mp(l, ch_inst, p_raw_val);
        let d_ro = tp.disch(l, pr_ro_tm, ro_eq);
        let uniq_ch = tp.inst_term(d_ro, vec![(5, nat, ch_tm)]);
        let ch_eq = tp.mp(l, uniq_ch, p_ch);
        let _ = tp.trans(u_p2, ch_eq);
        admit_tp(core, &tp, "k_policy_pow2_eq_nat_pow2")?
    };

    // 4. `pol_pow2_zero`: `⊢ 0x301a0015 0 = S 0`
    let pol_pow2_zero = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let eq = ref_core(core, &mut tp, pol_pow2_eq_nat_pow2)?;
        let e1 = tp.inst_term(eq, vec![(0, nat, nz)]);
        let p2_0 = ref_core(core, &mut tp, prov.nat_pow2_zero)?;
        let _ = tp.trans(e1, p2_0);
        admit_tp(core, &tp, "k_policy_pow2_zero")?
    };

    // 5. `pol_pow2_suc`: `⊢ 0x301a0015 (S e) = 0x301a0012 (0x301a0015 e) (0x301a0015 e)`
    let pol_pow2_suc = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let ve = a.mk_fvar(0, nat);
        let se = mk_nat_suc(&mut a, ve);
        let mut tp = TheoryProof::new(&mut a);
        let eq = ref_core(core, &mut tp, pol_pow2_eq_nat_pow2)?;
        let pa_eq = ref_core(core, &mut tp, pol_add_eq_nat)?;
        let p2_s = ref_core(core, &mut tp, prov.nat_pow2_suc)?;
        let e1 = tp.inst_term(eq, vec![(0, nat, se)]);
        let e2 = tp.inst_term(p2_s, vec![(0, nat, ve)]);
        let e_eq = tp.inst_term(eq, vec![(0, nat, ve)]);
        let e_eq_s = tp.sym(e_eq);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let e3 = tp.app2_eq(add_c, e_eq_s, e_eq_s);
        let pp2_c = tp.arena_mut().mk_const0(C_POL_POW2);
        let pp2_e = tp.arena_mut().mk_app(pp2_c, ve);
        let pa_i = tp.inst_term(pa_eq, vec![(0, nat, pp2_e), (1, nat, pp2_e)]);
        let pa_s = tp.sym(pa_i);
        let _ = tp.trans_chain(&[e1, e2, e3, pa_s]);
        admit_tp(core, &tp, "k_policy_pow2_suc")?
    };

    // 6. `pol_le_eq_nat_le`: `⊢ 0x301a0010 a b = C_NAT_LE a b`
    let pol_le_eq_nat_le = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let pty = a.ty_fun(nat, b);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vp = a.mk_fvar(2, pty);
        let vk = a.mk_fvar(3, nat);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, lemmas.pol_forall_eq)?;
        let pf_p = tp.inst_type(pf_raw, vec![(0, pty)]);
        let pf_n = tp.inst_type(pf_raw, vec![(0, nat)]);

        let u_pol = unfold_const_app(core, &mut tp, C_POL_LE, &[], &[va, vb])?;
        let pa_tm = tp.arena_mut().mk_app(vp, va);
        let pk_tm = tp.arena_mut().mk_app(vp, vk);
        let sk_tm = mk_nat_suc(tp.arena_mut(), vk);
        let psk_tm = tp.arena_mut().mk_app(vp, sk_tm);
        let pb_tm = tp.arena_mut().mk_app(vp, vb);
        let r_pk = tp.refl(pk_tm);
        let r_psk = tp.refl(psk_tm);
        let i_step = mk_comb2(&mut tp, pi, r_pk, r_psk);
        let fa_k = {
            let abs_k = tp.abs(3, nat, i_step);
            tp.mk_comb(pf_n, abs_k)
        };
        let r_pa = tp.refl(pa_tm);
        let cj = mk_comb2(&mut tp, pa, r_pa, fa_k);
        let r_pb = tp.refl(pb_tm);
        let imp = mk_comb2(&mut tp, pi, cj, r_pb);
        let abs_p = tp.abs(2, pty, imp);
        let fa_p = tp.mk_comb(pf_p, abs_p);
        let eq_std = tp.trans(u_pol, fa_p);
        let (_, _, pol_std) = dest_eq_res(&tp, eq_std.concl, "ple std")?;

        let nat_le_ab = mk_nat_le(tp.arena_mut(), va, vb);
        let pol_le_ab = {
            let c = tp.arena_mut().mk_const0(C_POL_LE);
            mk_app2(tp.arena_mut(), c, va, vb)
        };
        // Forward: `pol_le_ab ==> nat_le_ab` (instantiate `P = \x. C_NAT_LE a x`)
        let fwd = {
            let a_pl = tp.assume(pol_le_ab);
            let std = tp.eq_mp(eq_std, a_pl);
            let vx = tp.arena_mut().mk_fvar(10, nat);
            let le_ax = mk_nat_le(tp.arena_mut(), va, vx);
            let p_le = mk_lam(tp.arena_mut(), 10, nat, le_ax);
            let inst = tp.forall_elim(l, std, p_le);
            let lr = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let lr_a = tp.inst_term(lr, vec![(0, nat, va)]);
            let bt_a = tp.beta(p_le, va);
            let base = tp.eq_mp_rev(bt_a, lr_a);
            let step = {
                let vn = tp.arena_mut().mk_fvar(11, nat);
                let sn = mk_nat_suc(tp.arena_mut(), vn);
                let h = tp.arena_mut().mk_app(p_le, vn);
                let a_h = tp.assume(h);
                let bt1 = tp.beta(p_le, vn);
                let le_an = tp.eq_mp(bt1, a_h);
                let ls = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
                let ls_i = tp.inst_term(ls, vec![(0, nat, va), (1, nat, vn)]);
                let le_asn = tp.mp(l, ls_i, le_an);
                let bt2 = tp.beta(p_le, sn);
                let res = tp.eq_mp_rev(bt2, le_asn);
                let d = tp.disch(l, h, res);
                tp.forall_intro(l, 11, nat, d)
            };
            let cj_p = tp.conj(l, base, step);
            let res_app = tp.mp(l, inst, cj_p);
            let bt_b = tp.beta(p_le, vb);
            tp.eq_mp(bt_b, res_app)
        };
        // Backward: `nat_le_ab ==> pol_le_ab` (since `C_NAT_LE a b <=> ∃ d. a + d = b`, induct on `d`)
        let bwd = {
            let a_nl = tp.assume(nat_le_ab);
            let u_nl = unfold_const_app(core, &mut tp, C_NAT_LE, &[], &[va, vb])?;
            let ex_d = tp.eq_mp(u_nl, a_nl);
            let vd = tp.arena_mut().mk_fvar(12, nat);
            let sum_ad = mk_nat_add(tp.arena_mut(), va, vd);
            let h_eq = tp.arena_mut().mk_eq_typed(nat, sum_ad, vb);
            let a_eq = tp.assume(h_eq);
            // Prove `∀ d. P (a + d)` from `P a /\ ∀ k. P k ==> P (S k)`
            let (_, fa_body) = dest_app_res(&tp, pol_std, "ple bwd fa")?;
            let bt_p = tp.beta(fa_body, vp);
            let (_, _, p_imp) = dest_eq_res(&tp, bt_p.concl, "ple bwd bt")?;
            let (p_imp_f, _) = dest_app_res(&tp, p_imp, "ple bwd imp")?;
            let (_, p_hyp) = dest_app_res(&tp, p_imp_f, "ple bwd hyp")?;
            let a_ph = tp.assume(p_hyp);
            let p_a = tp.conj_l(l, a_ph);
            let p_step = tp.conj_r(l, a_ph);
            let ind_body = tp.arena_mut().mk_app(vp, sum_ad);
            let ind_pred = mk_lam(tp.arena_mut(), 12, nat, ind_body);
            let nz = mk_nat_zero(tp.arena_mut());
            let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
            let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
            let nas = ref_core(core, &mut tp, prov.nat_add_suc)?;
            let p0 = {
                let ac_i = tp.inst_term(ac, vec![(0, nat, va), (1, nat, nz)]);
                let az_i = tp.inst_term(az, vec![(0, nat, va)]);
                let eq0 = tp.trans(ac_i, az_i);
                let rw = tp.app_eq(vp, eq0);
                let res = tp.eq_mp_rev(rw, p_a);
                let bt = tp.beta(ind_pred, nz);
                tp.eq_mp_rev(bt, res)
            };
            let ps = {
                let vn = tp.arena_mut().mk_fvar(13, nat);
                let sn = mk_nat_suc(tp.arena_mut(), vn);
                let ih_app = tp.arena_mut().mk_app(ind_pred, vn);
                let a_ih = tp.assume(ih_app);
                let bt1 = tp.beta(ind_pred, vn);
                let p_an = tp.eq_mp(bt1, a_ih);
                let an = mk_nat_add(tp.arena_mut(), va, vn);
                let st_i = tp.forall_elim(l, p_step, an);
                let p_san = tp.mp(l, st_i, p_an);
                // `a + S n = S (a + n)` via `comm` + `add_suc` + `comm`
                let ac1 = tp.inst_term(ac, vec![(0, nat, va), (1, nat, sn)]);
                let nas1 = tp.inst_term(nas, vec![(0, nat, vn), (1, nat, va)]);
                let ac2 = tp.inst_term(ac, vec![(0, nat, vn), (1, nat, va)]);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let s_ac2 = tp.app_eq(suc_c, ac2);
                let eq_asn = tp.trans_chain(&[ac1, nas1, s_ac2]);
                let rw = tp.app_eq(vp, eq_asn);
                let res = tp.eq_mp_rev(rw, p_san);
                let bt2 = tp.beta(ind_pred, sn);
                let res_b = tp.eq_mp_rev(bt2, res);
                let d = tp.disch(l, ih_app, res_b);
                tp.forall_intro(l, 13, nat, d)
            };
            let all_d = nat_induction_step(&mut tp, nl, ind_pred, p0, ps);
            let p_ad = tp.forall_elim(l, all_d, vd);
            let rw_b = tp.app_eq(vp, a_eq);
            let p_b = tp.eq_mp(rw_b, p_ad);
            let d_ph = tp.disch(l, p_hyp, p_b);
            let std_p = tp.forall_intro(l, 2, pty, d_ph);
            let pl_p = tp.eq_mp_rev(eq_std, std_p);
            tp.exists_elim(l, ex_d, 12, nat, pl_p)
        };
        let _ = tp.deduct(bwd, fwd);
        admit_tp(core, &tp, "k_policy_le_eq_nat_le")?
    };

    // 7. `pol_le_intro`: `⊢ 0x301a0010 a (0x301a0012 a d)`
    let pol_le_intro = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vd = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let le_eq = ref_core(core, &mut tp, pol_le_eq_nat_le)?;
        let add_eq = ref_core(core, &mut tp, pol_add_eq_nat)?;
        let lr = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let lar = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let le_aa = tp.inst_term(lr, vec![(0, nat, va)]);
        let lar_i = tp.inst_term(lar, vec![(0, nat, va), (1, nat, va), (2, nat, vd)]);
        let le_a_ad = tp.mp(l, lar_i, le_aa);
        let ae = tp.inst_term(add_eq, vec![(0, nat, va), (1, nat, vd)]);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let r_va = tp.refl(va);
        let rw1 = tp.app2_eq(le_c, r_va, ae);
        let p1 = tp.eq_mp_rev(rw1, le_a_ad);
        let padd_c = tp.arena_mut().mk_const0(C_POL_ADD);
        let padd_ad = mk_app2(tp.arena_mut(), padd_c, va, vd);
        let le_eq_i = tp.inst_term(le_eq, vec![(0, nat, va), (1, nat, padd_ad)]);
        let _ = tp.eq_mp_rev(le_eq_i, p1);
        admit_tp(core, &tp, "k_policy_le_intro")?
    };

    // 8. `pol_lt_eq_nat_lt`: `⊢ 0x301a0011 a b = C_NAT_LT a b`
    let pol_lt_eq_nat_lt = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let sa = mk_nat_suc(&mut a, va);
        let mut tp = TheoryProof::new(&mut a);
        let u_pol = unfold_const_app(core, &mut tp, C_POL_LT, &[], &[va, vb])?;
        let le_eq = ref_core(core, &mut tp, pol_le_eq_nat_le)?;
        let le_i = tp.inst_term(le_eq, vec![(0, nat, sa), (1, nat, vb)]);
        let u_nat = unfold_const_app(core, &mut tp, C_NAT_LT, &[], &[va, vb])?;
        let u_nat_s = tp.sym(u_nat);
        let _ = tp.trans_chain(&[u_pol, le_i, u_nat_s]);
        admit_tp(core, &tp, "k_policy_lt_eq_nat_lt")?
    };

    // 9. `pol_lt_intro`: `⊢ C_POL_IMP (0x301a0010 (S a) b) (0x301a0011 a b)`
    let pol_lt_intro = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let sa = mk_nat_suc(&mut a, va);
        let ple_c = a.mk_const0(C_POL_LE);
        let h_le = mk_app2(&mut a, ple_c, sa, vb);
        let mut tp = TheoryProof::new(&mut a);
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let u_lt = unfold_const_app(core, &mut tp, C_POL_LT, &[], &[va, vb])?;
        let a_le = tp.assume(h_le);
        let p_lt = tp.eq_mp_rev(u_lt, a_le);
        let d = tp.disch(l, h_le, p_lt);
        let _ = to_pol_imp(&mut tp, pi, d)?;
        admit_tp(core, &tp, "k_policy_lt_intro")?
    };

    Ok((
        pol_mul_eq_nat_mul,
        pol_mul_suc,
        pol_pow2_eq_nat_pow2,
        pol_pow2_zero,
        pol_pow2_suc,
        pol_le_eq_nat_le,
        pol_le_intro,
        pol_lt_eq_nat_lt,
        pol_lt_intro,
    ))
}

/// Proves `pol_not_all_zero_intro`, `pol_bytes_neq_intro`, `pol_byte_neq_intro`,
/// `pol_nat_neq_intro`, and `pol_nib_anchor` (ensuring all 16 `C_NIB_0..15` are in `sig`).
fn prove_pol_bytes_ctx_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
    pol_lt_eq_nat_lt: Hash,
) -> Result<(Hash, Hash, Hash, Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `pol_not_all_zero_intro`:
    // `⊢ C_POL_IMP (C_POL_NOT (b = 0x00)) (C_POL_NOT (C_POL_BALL_ZERO (C_POL_BAPP pre (C_BCONS b suf))))`
    let pol_not_all_zero_intro = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vpre = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, byte);
        let vsuf = a.mk_fvar(2, bytes);
        let b0 = mk_byte_lit(&mut a.arena, 0);
        let eq_b0 = a.mk_eq_typed(byte, vb, b0);
        let h_neq = mk_pol_not(&mut a, eq_b0);
        let bcons = a.mk_const0(C_BCONS);
        let bapp = a.mk_const0(C_POL_BAPP);
        let b_suf = mk_app2(&mut a, bcons, vb, vsuf);
        let full = mk_app2(&mut a, bapp, vpre, b_suf);
        let az_c = a.mk_const0(C_POL_BALL_ZERO);
        let az_full = a.mk_app(az_c, full);
        let mut tp = TheoryProof::new(&mut a);
        let pn = ref_core(core, &mut tp, lemmas.pol_not_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let pf_raw = ref_core(core, &mut tp, lemmas.pol_forall_eq)?;
        let pf_bytes = tp.inst_type(pf_raw, vec![(0, bytes)]);
        let pf_byte = tp.inst_type(pf_raw, vec![(0, byte)]);

        let a_neq = tp.assume(h_neq);
        let r_eqb0 = tp.refl(eq_b0);
        let rw_neq = tp.mk_comb(pn, r_eqb0);
        let c_neq = tp.eq_mp(rw_neq, a_neq);

        let a_az = tp.assume(az_full);
        let u_az = unfold_const_app(core, &mut tp, C_POL_BALL_ZERO, &[], &[full])?;
        let az_rhs = tp.eq_mp(u_az, a_az);
        // Unfold 3 `0x301a0005` + `0x301a0003`
        let (_, f_pre) = dest_app_res(&tp, az_rhs.concl, "naz pre")?;
        let rf_pre = tp.refl(f_pre);
        let rw_pre = tp.mk_comb(pf_bytes, rf_pre);
        let fa_pre = tp.eq_mp(rw_pre, az_rhs);
        let i_pre = tp.forall_elim(l, fa_pre, vpre);
        let (_, f_b) = dest_app_res(&tp, i_pre.concl, "naz b")?;
        let rf_b = tp.refl(f_b);
        let rw_b = tp.mk_comb(pf_byte, rf_b);
        let fa_b = tp.eq_mp(rw_b, i_pre);
        let i_b = tp.forall_elim(l, fa_b, vb);
        let (_, f_suf) = dest_app_res(&tp, i_b.concl, "naz suf")?;
        let rf_suf = tp.refl(f_suf);
        let rw_suf = tp.mk_comb(pf_bytes, rf_suf);
        let fa_suf = tp.eq_mp(rw_suf, i_b);
        let i_suf = tp.forall_elim(l, fa_suf, vsuf);
        let (imp_f, rhs_b0) = dest_app_res(&tp, i_suf.concl, "naz imp_r")?;
        let (_, lhs_eq) = dest_app_res(&tp, imp_f, "naz imp_l")?;
        let r_lhs = tp.refl(lhs_eq);
        let r_rhs = tp.refl(rhs_b0);
        let rw_i = mk_comb2(&mut tp, pi, r_lhs, r_rhs);
        let c_imp = tp.eq_mp(rw_i, i_suf);
        let r_full = tp.refl(full);
        let b_is_0 = tp.mp(l, c_imp, r_full);
        let fls = tp.not_elim(l, c_neq, b_is_0);
        let not_az = tp.not_intro(l, az_full, fls);
        let r_az = tp.refl(az_full);
        let rw_az = tp.mk_comb(pn, r_az);
        let p_not_az = tp.eq_mp_rev(rw_az, not_az);
        let d = tp.disch(l, h_neq, p_not_az);
        let _ = to_pol_imp(&mut tp, pi, d)?;
        admit_tp(core, &tp, "k_policy_not_all_zero_intro")?
    };

    // 2. `pol_bytes_neq_intro`:
    // `⊢ C_POL_IMP (C_POL_NOT (b1 = b2)) (C_POL_NOT (C_POL_BAPP pre (BCONS b1 s1) = C_POL_BAPP pre (BCONS b2 s2)))`
    let pol_bytes_neq_intro = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vpre = a.mk_fvar(0, bytes);
        let vb1 = a.mk_fvar(1, byte);
        let vb2 = a.mk_fvar(2, byte);
        let vs1 = a.mk_fvar(3, bytes);
        let vs2 = a.mk_fvar(4, bytes);
        let eq_b12 = a.mk_eq_typed(byte, vb1, vb2);
        let h_neq = mk_pol_not(&mut a, eq_b12);
        let bcons = a.mk_const0(C_BCONS);
        let bapp = a.mk_const0(C_POL_BAPP);
        let bc1 = mk_app2(&mut a, bcons, vb1, vs1);
        let bc2 = mk_app2(&mut a, bcons, vb2, vs2);
        let t1 = mk_app2(&mut a, bapp, vpre, bc1);
        let t2 = mk_app2(&mut a, bapp, vpre, bc2);
        let eq_t12 = a.mk_eq_typed(bytes, t1, t2);
        let mut tp = TheoryProof::new(&mut a);
        let pn = ref_core(core, &mut tp, lemmas.pol_not_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let ban = ref_core(core, &mut tp, lemmas.pol_bapp_nil)?;
        let bac = ref_core(core, &mut tp, lemmas.pol_bapp_cons)?;
        let u_bnil = unfold_const_app(core, &mut tp, C_BNIL, &[], &[])?;
        let u_bnil_s = tp.sym(u_bnil);

        // Induct on `vpre`: `C_POL_BAPP pre xs = C_POL_BAPP pre ys ==> xs = ys`
        let vxs = tp.arena_mut().mk_fvar(10, bytes);
        let vys = tp.arena_mut().mk_fvar(11, bytes);
        let bapp_px = mk_app2(tp.arena_mut(), bapp, vpre, vxs);
        let bapp_py = mk_app2(tp.arena_mut(), bapp, vpre, vys);
        let eq_p = tp.arena_mut().mk_eq_typed(bytes, bapp_px, bapp_py);
        let eq_xy = tp.arena_mut().mk_eq_typed(bytes, vxs, vys);
        let cancel_body = mk_c_imp(tp.arena_mut(), eq_p, eq_xy);
        let cancel_pred = mk_lam(tp.arena_mut(), 0, bytes, cancel_body);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let p0 = {
            let lhs0 = mk_app2(tp.arena_mut(), bapp, nil_b, vxs);
            let rhs0 = mk_app2(tp.arena_mut(), bapp, nil_b, vys);
            let h0 = tp.arena_mut().mk_eq_typed(bytes, lhs0, rhs0);
            let a0 = tp.assume(h0);
            let ap_n = tp.app_eq(bapp, u_bnil_s);
            let r_xs = tp.refl(vxs);
            let c1 = tp.mk_comb(ap_n, r_xs);
            let b1 = tp.inst_term(ban, vec![(1, bytes, vxs)]);
            let e1 = tp.trans(c1, b1);
            let r_ys = tp.refl(vys);
            let c2 = tp.mk_comb(ap_n, r_ys);
            let b2 = tp.inst_term(ban, vec![(1, bytes, vys)]);
            let e2 = tp.trans(c2, b2);
            let e1_s = tp.sym(e1);
            let res = tp.trans_chain(&[e1_s, a0, e2]);
            let d = tp.disch(l, h0, res);
            let bt = tp.beta(cancel_pred, nil_b);
            tp.eq_mp_rev(bt, d)
        };
        let ps = {
            let vh = tp.arena_mut().mk_fvar(12, byte);
            let vt = tp.arena_mut().mk_fvar(13, bytes);
            let ih_app = tp.arena_mut().mk_app(cancel_pred, vt);
            let a_ih = tp.assume(ih_app);
            let bt_t = tp.beta(cancel_pred, vt);
            let ih = tp.eq_mp(bt_t, a_ih);
            let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let lhs_s = mk_app2(tp.arena_mut(), bapp, c_ht, vxs);
            let rhs_s = mk_app2(tp.arena_mut(), bapp, c_ht, vys);
            let hs = tp.arena_mut().mk_eq_typed(bytes, lhs_s, rhs_s);
            let a_s = tp.assume(hs);
            let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, vt])?;
            let u_bc_s = tp.sym(u_bc);
            let ap_bc = tp.app_eq(bapp, u_bc_s);
            let r_xs = tp.refl(vxs);
            let cx = tp.mk_comb(ap_bc, r_xs);
            let bac_x = tp.inst_term(bac, vec![(2, byte, vh), (0, bytes, vt), (1, bytes, vxs)]);
            let ex = tp.trans(cx, bac_x);
            let r_ys = tp.refl(vys);
            let cy = tp.mk_comb(ap_bc, r_ys);
            let bac_y = tp.inst_term(bac, vec![(2, byte, vh), (0, bytes, vt), (1, bytes, vys)]);
            let ey = tp.trans(cy, bac_y);
            let ex_s = tp.sym(ex);
            let eq_bc = tp.trans_chain(&[ex_s, a_s, ey]);
            let bx = mk_app2(tp.arena_mut(), bapp, vt, vxs);
            let by = mk_app2(tp.arena_mut(), bapp, vt, vys);
            let u1 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, bx])?;
            let u2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vh, by])?;
            let u1_s = tp.sym(u1);
            let eq_cons = tp.trans_chain(&[u1_s, eq_bc, u2]);
            let cj = list_cons_inj_step(&mut tp, nl, byte, eq_cons);
            let eq_tail = tp.conj_r(l, cj);
            let res = tp.mp(l, ih, eq_tail);
            let d1 = tp.disch(l, hs, res);
            let bt = tp.beta(cancel_pred, c_ht);
            let p_c = tp.eq_mp_rev(bt, d1);
            let d2 = tp.disch(l, ih_app, p_c);
            tp.forall_intro_many(l, &[(12, byte), (13, bytes)], d2)
        };
        let all_pre = list_induction_step(&mut tp, nl, byte, cancel_pred, p0, ps);
        let cancel_pre = tp.forall_elim(l, all_pre, vpre);

        let a_neq = tp.assume(h_neq);
        let r_eb12 = tp.refl(eq_b12);
        let rw_eb12 = tp.mk_comb(pn, r_eb12);
        let c_neq = tp.eq_mp(rw_eb12, a_neq);
        let a_eq = tp.assume(eq_t12);
        let bs1 = mk_app2(tp.arena_mut(), bcons, vb1, vs1);
        let bs2 = mk_app2(tp.arena_mut(), bcons, vb2, vs2);
        let c_i = tp.inst_term(cancel_pre, vec![(10, bytes, bs1), (11, bytes, bs2)]);
        let eq_bs = tp.mp(l, c_i, a_eq);
        let u1 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vb1, vs1])?;
        let u2 = unfold_const_app(core, &mut tp, C_BCONS, &[], &[vb2, vs2])?;
        let u1_s = tp.sym(u1);
        let eq_c = tp.trans_chain(&[u1_s, eq_bs, u2]);
        let cj_b = list_cons_inj_step(&mut tp, nl, byte, eq_c);
        let eq_b = tp.conj_l(l, cj_b);
        let fls = tp.not_elim(l, c_neq, eq_b);
        let not_t = tp.not_intro(l, eq_t12, fls);
        let r_et12 = tp.refl(eq_t12);
        let rw_et12 = tp.mk_comb(pn, r_et12);
        let p_not_t = tp.eq_mp_rev(rw_et12, not_t);
        let d = tp.disch(l, h_neq, p_not_t);
        let _ = to_pol_imp(&mut tp, pi, d)?;
        admit_tp(core, &tp, "k_policy_bytes_neq_intro")?
    };

    // 3. `pol_nat_neq_intro`:
    // `⊢ C_POL_IMP (C_POL_OR (C_POL_LT a b) (C_POL_LT b a)) (C_POL_NOT (a = b))`
    let pol_nat_neq_intro = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let plt = a.mk_const0(C_POL_LT);
        let lt_ab = mk_app2(&mut a, plt, va, vb);
        let lt_ba = mk_app2(&mut a, plt, vb, va);
        let h_or = mk_pol_or(&mut a, lt_ab, lt_ba);
        let eq_ab = a.mk_eq_typed(nat, va, vb);
        let mut tp = TheoryProof::new(&mut a);
        let po = ref_core(core, &mut tp, lemmas.pol_or_eq)?;
        let pn = ref_core(core, &mut tp, lemmas.pol_not_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let lt_eq = ref_core(core, &mut tp, pol_lt_eq_nat_lt)?;
        let lt_neq = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;

        let a_or = tp.assume(h_or);
        let r_lt1 = tp.refl(lt_ab);
        let r_lt2 = tp.refl(lt_ba);
        let rw_or = mk_comb2(&mut tp, po, r_lt1, r_lt2);
        let c_or = tp.eq_mp(rw_or, a_or);
        let br1 = {
            let a1 = tp.assume(lt_ab);
            let lt_i = tp.inst_term(lt_eq, vec![(0, nat, va), (1, nat, vb)]);
            let n1 = tp.eq_mp(lt_i, a1);
            let lneq_i = tp.inst_term(lt_neq, vec![(0, nat, va), (1, nat, vb)]);
            let res = tp.mp(l, lneq_i, n1);
            tp.disch(l, lt_ab, res)
        };
        let br2 = {
            let a2 = tp.assume(lt_ba);
            let lt_i = tp.inst_term(lt_eq, vec![(0, nat, vb), (1, nat, va)]);
            let n2 = tp.eq_mp(lt_i, a2);
            let lneq_i = tp.inst_term(lt_neq, vec![(0, nat, vb), (1, nat, va)]);
            let neq_ba = tp.mp(l, lneq_i, n2);
            let a_eq = tp.assume(eq_ab);
            let a_eq_s = tp.sym(a_eq);
            let fls = tp.not_elim(l, neq_ba, a_eq_s);
            let res = tp.not_intro(l, eq_ab, fls);
            tp.disch(l, lt_ba, res)
        };
        let c_neq = tp.or_elim(l, c_or, br1, br2);
        let r_eab = tp.refl(eq_ab);
        let rw_eab = tp.mk_comb(pn, r_eab);
        let p_neq = tp.eq_mp_rev(rw_eab, c_neq);
        let d = tp.disch(l, h_or, p_neq);
        let _ = to_pol_imp(&mut tp, pi, d)?;
        admit_tp(core, &tp, "k_policy_nat_neq_intro")?
    };

    // 4. `pol_byte_neq_intro`:
    // `⊢ C_POL_IMP (C_POL_NOT (BYTE_TO_NAT b1 = BYTE_TO_NAT b2)) (C_POL_NOT (b1 = b2))`
    let pol_byte_neq_intro = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let vb1 = a.mk_fvar(0, byte);
        let vb2 = a.mk_fvar(1, byte);
        let n1 = mk_byte_to_nat(&mut a, vb1);
        let n2 = mk_byte_to_nat(&mut a, vb2);
        let eq_n = a.mk_eq_typed(nat, n1, n2);
        let h_neq = mk_pol_not(&mut a, eq_n);
        let eq_b = a.mk_eq_typed(byte, vb1, vb2);
        let mut tp = TheoryProof::new(&mut a);
        let pn = ref_core(core, &mut tp, lemmas.pol_not_eq)?;
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let a_neq = tp.assume(h_neq);
        let r_eqn = tp.refl(eq_n);
        let rw_eqn = tp.mk_comb(pn, r_eqn);
        let c_neq = tp.eq_mp(rw_eqn, a_neq);
        let a_eq = tp.assume(eq_b);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let eq_bn = tp.app_eq(btn_c, a_eq);
        let fls = tp.not_elim(l, c_neq, eq_bn);
        let not_b = tp.not_intro(l, eq_b, fls);
        let r_eqb = tp.refl(eq_b);
        let rw_eqb = tp.mk_comb(pn, r_eqb);
        let p_not_b = tp.eq_mp_rev(rw_eqb, not_b);
        let d = tp.disch(l, h_neq, p_not_b);
        let _ = to_pol_imp(&mut tp, pi, d)?;
        admit_tp(core, &tp, "k_policy_byte_neq_intro")?
    };

    // 5. `pol_nib_anchor`: `⊢ C_POL_AND (NIB0=NIB0) (C_POL_AND (NIB1=NIB1) ... (NIB15=NIB15))`
    // Ensures ALL 16 nibble constants `0x3011_0020..=0x3011_002f` appear in `sig` so `sig ++ ctx`
    // is 100% byte-invariant across all dynamic `(H_pol, H_con, S_cur, S_new)`!
    let pol_nib_anchor = {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let pa = ref_core(core, &mut tp, lemmas.pol_and_eq)?;
        let mut acc = {
            let c15 = tp.arena_mut().mk_const0(C_NIB_BASE + 15);
            tp.refl(c15)
        };
        for k in (0..15u32).rev() {
            let ck = tp.arena_mut().mk_const0(C_NIB_BASE + k);
            let rk = tp.refl(ck);
            let cj = tp.conj(l, rk, acc);
            let r_rk = tp.refl(rk.concl);
            let r_acc = tp.refl(acc.concl);
            let rw = mk_comb2(&mut tp, pa, r_rk, r_acc);
            acc = tp.eq_mp_rev(rw, cj);
        }
        let _ = acc;
        admit_tp(core, &tp, "k_policy_nib_anchor")?
    };

    Ok((
        pol_not_all_zero_intro,
        pol_bytes_neq_intro,
        pol_byte_neq_intro,
        pol_nat_neq_intro,
        pol_nib_anchor,
    ))
}

/// Proves the 7 genuine `0x07` clause-intro theorems `pol_c1_intro..pol_c7_intro` directly from
/// the REAL `0x301a0081..=0x301a0087` in `specs/policy/policy_laws.hol` (unfolding field accessors
/// `0x301a0040..=0x301a0074`, `0x301a0036`, and helper predicates `0x301a0022..=0x301a0027` so
/// ZERO field-accessor constants need to be separately unfolded inside `HOL_DERIVABLE`!).
fn prove_pol_clause_intros(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
) -> Result<[Hash; 7], String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let clause_specs: [(u32, usize, &str); 7] = [
        (C_POL_CLAUSE_1, 4, "k_policy_c1_intro"),
        (C_POL_CLAUSE_2, 2, "k_policy_c2_intro"),
        (C_POL_CLAUSE_3, 1, "k_policy_c3_intro"),
        (C_POL_CLAUSE_4, 1, "k_policy_c4_intro"),
        (C_POL_CLAUSE_5, 2, "k_policy_c5_intro"),
        (C_POL_CLAUSE_6, 1, "k_policy_c6_intro"),
        (C_POL_CLAUSE_7, 2, "k_policy_c7_intro"),
    ];
    let mut out = [Hash::default(); 7];

    for (idx, &(cid, arity, name)) in clause_specs.iter().enumerate() {
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let args: Vec<TermId> = (0..arity as u32).map(|i| a.mk_fvar(i, bytes)).collect();
        let mut tp = TheoryProof::new(&mut a);
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let u_clause = unfold_const_app(core, &mut tp, cid, &[], &args)?;
        let (_, _, mut rhs) = dest_eq_res(&tp, u_clause.concl, "clause rhs")?;
        let mut eq_cur = u_clause;

        // Pass 1: unfold helper predicates `0x301a0022..=0x301a0027`
        {
            let mut pairs = Vec::new();
            let mut stack = vec![rhs];
            let mut seen = std::collections::HashSet::new();
            while let Some(t) = stack.pop() {
                if !seen.insert(t) {
                    continue;
                }
                let mut head = t;
                let mut sargs = Vec::new();
                while let Ok((f, x)) = dest_app_res(&tp, head, "") {
                    sargs.push(x);
                    head = f;
                }
                sargs.reverse();
                if let Ok(holw_core::hol::TermKind::Const(c, _)) = tp.arena().terms.get(head) {
                    let c = *c;
                    let expected = match c {
                        C_POL_DYADIC_LE => 4,
                        C_POL_ROLLOUT_DOM | C_POL_METRIC_DOM => 5,
                        C_POL_DYADIC_ADD_EQ | C_POL_DYADIC_ADD_LE | C_POL_ROLLOUT_RATIO => 6,
                        _ => 0,
                    };
                    if expected > 0 && sargs.len() == expected {
                        let u = unfold_const_app(core, &mut tp, c, &[], &sargs)?;
                        pairs.push((t, u));
                        continue;
                    }
                }
                if let Ok(holw_core::hol::TermKind::App(f, x)) = tp.arena().terms.get(t) {
                    let (f, x) = (*f, *x);
                    stack.push(f);
                    stack.push(x);
                }
            }
            if !pairs.is_empty() {
                let rw = crate::proof_helpers::rewrite_subterms(&mut tp, rhs, &pairs)?;
                eq_cur = tp.trans(eq_cur, rw);
                let (_, _, nr) = dest_eq_res(&tp, eq_cur.concl, "clause p1")?;
                rhs = nr;
            }
        }

        // Pass 2: factorize every distinct field application `(0x301a0040..=0x301a0074 arg)` into
        // a single `Nat` (12B) or `Bytes` FVar + ONE equality hyp `unfolded_field = fvar_k`!
        let nat = ty_nat(tp.arena_mut());
        let mut field_hyps: Vec<TermId> = Vec::new();
        let mut field_rewrites: Vec<(TermId, Step)> = Vec::new();
        let mut field_seen: HashMap<TermId, TermId> = HashMap::new();
        {
            let mut stack = vec![rhs];
            let mut visited = std::collections::HashSet::new();
            let mut next_fv = 100u32;
            while let Some(t) = stack.pop() {
                if !visited.insert(t) {
                    continue;
                }
                if let Ok((hd, arg)) = dest_app_res(&tp, t, "") {
                    if let Ok(holw_core::hol::TermKind::Const(c, _)) = tp.arena().terms.get(hd) {
                        let c = *c;
                        if (0x301A_0040..=0x301A_0074).contains(&c) {
                            if let std::collections::hash_map::Entry::Vacant(entry) =
                                field_seen.entry(t)
                            {
                                let is_le64 = c >= 0x301A_0048;
                                let fv_ty = if is_le64 { nat } else { bytes };
                                let fv = tp.arena_mut().mk_fvar(next_fv, fv_ty);
                                next_fv += 1;
                                let u_f = unfold_const_app(core, &mut tp, c, &[], &[arg])?;
                                let u_f_full = if is_le64 {
                                    // Unfold `0x301a0036 arg off` -> `0x301a0035 (0x301a0033 arg off 0x1d)`
                                    let (_, _, ur) = dest_eq_res(&tp, u_f.concl, "uf le64")?;
                                    let (f36, off_tm) = dest_app_res(&tp, ur, "uf 36")?;
                                    let (_, s_tm) = dest_app_res(&tp, f36, "uf 36s")?;
                                    let u36 = unfold_const_app(core, &mut tp, C_POL_READ_LE64, &[], &[s_tm, off_tm])?;
                                    tp.trans(u_f, u36)
                                } else {
                                    u_f
                                };
                                let (_, _, unf_rhs) = dest_eq_res(&tp, u_f_full.concl, "uf rhs")?;
                                let eq_h = tp.arena_mut().mk_eq_typed(fv_ty, unf_rhs, fv);
                                let a_eq = tp.assume(eq_h);
                                let rw_t = tp.trans(u_f_full, a_eq);
                                field_hyps.push(eq_h);
                                field_rewrites.push((t, rw_t));
                                entry.insert(fv);
                            }
                            continue;
                        }
                    }
                }
                if let Ok(holw_core::hol::TermKind::App(f, x)) = tp.arena().terms.get(t) {
                    let (f, x) = (*f, *x);
                    stack.push(f);
                    stack.push(x);
                }
            }
        }
        if !field_rewrites.is_empty() {
            let rw = crate::proof_helpers::rewrite_subterms(&mut tp, rhs, &field_rewrites)?;
            eq_cur = tp.trans(eq_cur, rw);
            let (_, _, nr) = dest_eq_res(&tp, eq_cur.concl, "clause p2")?;
            rhs = nr;
        }

        // `⊢ C_POL_IMP eq_1 (... (C_POL_IMP body_with_fvars (0x301a008i args...)))`
        let a_body = tp.assume(rhs);
        let p_clause = tp.eq_mp_rev(eq_cur, a_body);
        let d_body = tp.disch(l, rhs, p_clause);
        let mut res = to_pol_imp(&mut tp, pi, d_body)?;
        for &fh in field_hyps.iter().rev() {
            let d = tp.disch(l, fh, res);
            res = to_pol_imp(&mut tp, pi, d)?;
        }
        let _ = res;
        out[idx] = admit_tp(core, &tp, name)?;
    }

    Ok(out)
}

/// Admits the complete genuine `0x07` `KPolicyCtx` bundle and computes the exact
/// byte-invariant `sig ++ ctx` prefix via `encode_pkg_from_arena`.
pub fn admit_k_policy_ctx(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lemmas: &PolicyLawsLemmas,
) -> Result<KPolicyCtx, String> {
    let pol_activate_intro = prove_pol_activate_intro(core, bundle, lemmas)?;
    let (
        pol_imp_elim,
        pol_and_intro,
        pol_or_intro_l,
        pol_or_intro_r,
        pol_imp_intro_triv,
        pol_imp_intro_contra,
    ) = prove_pol_logic_ctx_lemmas(core, bundle, lemmas)?;
    let (
        pol_mul_eq_nat_mul,
        pol_mul_suc,
        pol_pow2_eq_nat_pow2,
        pol_pow2_zero,
        pol_pow2_suc,
        pol_le_eq_nat_le,
        pol_le_intro,
        pol_lt_eq_nat_lt,
        pol_lt_intro,
    ) = prove_pol_arith_ctx_lemmas(core, bundle, lemmas)?;
    let (
        pol_not_all_zero_intro,
        pol_bytes_neq_intro,
        pol_byte_neq_intro,
        pol_nat_neq_intro,
        pol_nib_anchor,
    ) = prove_pol_bytes_ctx_lemmas(core, bundle, lemmas, pol_lt_eq_nat_lt)?;
    let pol_clause_intros = prove_pol_clause_intros(core, bundle, lemmas)?;

    // Convert `pol_bslice_intro`'s 3 `C_IMP`s to `C_POL_IMP` so `C_IMP` (`0x66`) is NOT in `sig`!
    let pol_bslice_intro_pol = {
        let l = &bundle.chkvm.prov_holw.nat_list.logic;
        let mut a = TheoryArena::new();
        register_policy_laws_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let pi = ref_core(core, &mut tp, lemmas.pol_imp_eq)?;
        let bs = ref_core(core, &mut tp, lemmas.pol_bslice_intro)?;
        let (f1, r1) = dest_app_res(&tp, bs.concl, "bs1")?;
        let (_, h1) = dest_app_res(&tp, f1, "bs1h")?;
        let (f2, r2) = dest_app_res(&tp, r1, "bs2")?;
        let (_, h2) = dest_app_res(&tp, f2, "bs2h")?;
        let (f3, _) = dest_app_res(&tp, r2, "bs3")?;
        let (_, h3) = dest_app_res(&tp, f3, "bs3h")?;
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let eq = tp.mp_many(l, bs, &[a1, a2, a3]);
        let d3 = tp.disch(l, h3, eq);
        let p3 = to_pol_imp(&mut tp, pi, d3)?;
        let d2 = tp.disch(l, h2, p3);
        let p2 = to_pol_imp(&mut tp, pi, d2)?;
        let d1 = tp.disch(l, h1, p2);
        let _ = to_pol_imp(&mut tp, pi, d1)?;
        admit_tp(core, &tp, "k_policy_bslice_intro_pol")?
    };

    let ctx_hashes = vec![
        pol_activate_intro,
        pol_imp_elim,
        pol_and_intro,
        pol_or_intro_l,
        pol_or_intro_r,
        pol_imp_intro_triv,
        pol_imp_intro_contra,
        pol_clause_intros[0],
        pol_clause_intros[1],
        pol_clause_intros[2],
        pol_clause_intros[3],
        pol_clause_intros[4],
        pol_clause_intros[5],
        pol_clause_intros[6],
        lemmas.pol_bapp_nil,
        lemmas.pol_bapp_cons,
        lemmas.pol_blen_nil,
        lemmas.pol_blen_cons,
        pol_bslice_intro_pol,
        lemmas.pol_add_zero,
        lemmas.pol_add_suc,
        lemmas.pol_mul_zero,
        pol_mul_suc,
        pol_pow2_zero,
        pol_pow2_suc,
        pol_le_intro,
        pol_lt_intro,
        lemmas.pol_le64_of_8_eq,
        pol_not_all_zero_intro,
        pol_bytes_neq_intro,
        pol_byte_neq_intro,
        pol_nat_neq_intro,
        pol_nib_anchor,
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
        pol_activate_intro,
        pol_imp_elim,
        pol_and_intro,
        pol_or_intro_l,
        pol_or_intro_r,
        pol_imp_intro_triv,
        pol_imp_intro_contra,
        pol_mul_eq_nat_mul,
        pol_mul_suc,
        pol_pow2_eq_nat_pow2,
        pol_pow2_zero,
        pol_pow2_suc,
        pol_le_eq_nat_le,
        pol_le_intro,
        pol_lt_eq_nat_lt,
        pol_lt_intro,
        pol_not_all_zero_intro,
        pol_bytes_neq_intro,
        pol_byte_neq_intro,
        pol_nat_neq_intro,
        pol_nib_anchor,
        pol_clause_intros,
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

/// Registers `0x301F_0001..=0x301F_0006` alongside `policy_laws.hol` and `cf_vm` signatures.
pub fn register_k_policy_all_sigs(a: &mut TheoryArena) {
    register_policy_laws_sigs(a);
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
        println!(
            "PASS: KPolicyCtx ({} genuine 0x07 thms, sig_ctx={} bytes) -> K_policy {} instrs!",
            kctx.ctx_hashes.len(),
            kctx.sig_ctx_bytes.len(),
            kp.compiled.n_instrs
        );
        let _ = std::fs::remove_dir_all(&cas);
    }
}
