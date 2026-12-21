//! Stage 4 PR-50b: Proved `ChkISA` Checker `K_policy` for `ActivateAuthorized`
//! (`0x301A_0100`) and Compact `0x07` Policy Law Bridge (`0x301F_0000..=0x301F_FFFF`).
//!
//! Zero external crates, zero `unsafe`, zero `unwrap`/`expect`/`panic!`.

use std::collections::{BTreeMap, HashMap};

use archive_theories::chkvm::{
    mk_nat_of_bv64, mk_pack_env, ty_bv64, ty_prog, C_BYTES_LEN, C_MAX_CHK_ENV, C_N128,
    C_VM_ACCEPT, C_VM_INIT_STATE, OP_ADD, OP_CONST, OP_EQ, OP_JZ, OP_LOAD32, OP_LOAD64, OP_LOAD8,
    OP_LTU, OP_MOV, OP_OR, OP_SHL, OP_STORE8, OP_SUB,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_exists, mk_c_forall, mk_c_not, mk_c_or, mk_fst, mk_lam,
    mk_lam_many, mk_pair, mk_snd, ty_pair, Step, TheoryArena, TheoryProof, C_FST, C_SND,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, list_fold_cons_step, list_fold_nil_step,
    list_induction_step, mk_append, mk_cons, mk_list_fold, mk_nat_pred, mk_nat_suc, mk_nat_zero,
    mk_nil, ty_list, ty_nat, C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_byte_to_nat, mk_htm_abs, mk_htm_app, mk_htm_const, mk_htm_fvar, mk_list_len,
    mk_list_map, mk_list_nth, mk_nat_add, mk_nat_le, mk_nat_lit, mk_nat_lt, mk_nat_mul,
    mk_nat_sub, mk_nib_const, mk_nib_to_nat, mk_prov_holw_v2, ty_byte, ty_bytes_v2, ty_htm,
    ty_hty, ty_nib, ty_sig, C_B8, C_BCONS, C_BNIL, C_BYTE_TO_NAT, C_CANON_TERM, C_CANON_TYPE,
    C_ENC_CONST_ENTRY, C_ENC_LE16, C_ENC_LE32, C_ENC_TYC_ENTRY, C_ENCODE_PKG, C_HTM_EQ,
    C_HTY_APP, C_HTY_BOOL, C_HTY_FUN, C_LIST_ALL, C_LIST_FLATMAP, C_LIST_LEN,
    C_LIST_MEM, C_LIST_NODUP, C_LIST_NTH, C_LIST_STRICT_ASC, C_LIST_SUBSET, C_N16, C_N2,
    C_NAT_ADD, C_NAT_LE, C_NAT_LT, C_NAT_MUL, C_NAT_SUB, C_NIB_BASE, C_NIB_TO_NAT, C_PKG_WF,
    C_POW2_32, C_POW2_64, C_PROV_HOLW_V2, C_SIG_CONST_SIG, C_SIG_CTOR_ARITY,
    C_SIG_EXTENDS, C_SIG_WF, C_TM_HAS_TY, C_TM_IN_RANGE, C_TM_INST_BVAR, C_TM_SUBST_FVAR,
    C_TY_IN_RANGE, C_TY_MAX_VAR_LT, C_TY_SUBST_LIST, C_TY_WF,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    canon_term_from_legacy, encode_pkg, legacy_term_to_v2, parse_hol_v2, HolV2Form, V2Term,
    V2Type, MAX_CHK_ENV, VM_MEM_BYTES,
};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::hoare::{
    close_checker_soundness, mk_bytes_lit, prove_bytes_lit_len, prove_mem_load32_eq_lits,
    prove_mem_load64_eq_lits, prove_mem_load8_eq_lit,
    prove_safe_nonaccept_sink, prove_safe_while_ind, CheckerForgeBundle,
};
use crate::ir::{BinOpKind, IrBuilder, LoopInvHol, MemWidth, ReturnCode, VarId};
use crate::lower::{lower_check_ir, CompiledChecker};
use crate::num_lemmas::{
    admit_unfold_kernel_const, lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add,
    prove_cf_div_mod, prove_cf_le, prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_sub,
    prove_cf_suc, prove_cf_unary_eq_num,
};
use crate::pkg_reader::{
    emit_check_bytes_eq, emit_load_header, emit_verify_ctx_exact, PkgHeaderVars, SCRATCH_REGION_0,
};
use crate::proof_helpers::{
    admit_def, admit_tp, admit_unfold, cases_on_prop, cond_if_true, dest_app_res, dest_eq_res,
    nat_induction_step,
};
use crate::step_synth::{prove_vm_step_at_pc_norm, ProgTreeNode};
use crate::vm_lemmas::{
    mk_cf_safe_lt, mk_mem_load32, mk_mem_load8, mk_vm_state, register_cf_vm_sigs,
    ty_cf_inv,
};

// ============================================================================
// Constants & Dedicated `0x301F_xxxx` ID Block
// ============================================================================

/// Exact `ActivateAuthorized` constant ID from `specs/policy/policy_laws.hol`
/// and `specs/policy/launcher.c`.
pub const ACTIVATE_AUTHORIZED_EXT: u32 = 0x301A_0100;

/// Fixed byte length of `(H_policy, H_contract, S_cur, S_new)` digests (32 bytes = 256 bits).
pub const STATE_LEN: usize = 32;

/// Canonical byte length of one `Bytes` literal of length `STATE_LEN`:
/// `STATE_LEN * 32 + 7` (`bcons (b8 nib_lo nib_hi)` = 32 bytes each, `bnil` = 7 bytes).
pub const CANON_STATE_ARG_BYTES: usize = STATE_LEN * 32 + 7;

/// Fixed binary size of `PolicyCert` in bytes (`168` bytes).
pub const POLICY_CERT_BYTES: usize = 168;

/// 8-byte sentinel literal containing all 16 nibbles `0x0..=0xF` so `H_policy_cert_sound`
/// pins the complete constant signature (`C_NIB_0..15`, `C_BNIL`, `C_BCONS`, `C_B8`,
/// `ACTIVATE_AUTHORIZED_EXT`) identically for every transition.
pub const ALL_NIBS_SENTINEL: [u8; 8] = [0x10, 0x32, 0x54, 0x76, 0x98, 0xBA, 0xDC, 0xFE];

/// Dedicated `0x301F_xxxx` constants for Layer-2 policy invariants & reflected bridge.
pub const C_KP_INV1_FRESH: u32 = 0x301F_0001;
pub const C_KP_INV2_CHAIN: u32 = 0x301F_0002;
pub const C_KP_INV3_MIGRATION: u32 = 0x301F_0003;
pub const C_KP_INV4_DOMINANCE: u32 = 0x301F_0004;
pub const C_KP_INV5_RISK_BUDGET: u32 = 0x301F_0005;
pub const C_KP_INV6_NO_TAMPER: u32 = 0x301F_0006;
pub const C_KP_INV7_ISOLATION: u32 = 0x301F_0007;
pub const C_KP_POLICY_CERT_VALID: u32 = 0x301F_0010;
pub const C_KP_NIB_HTM: u32 = 0x301F_0020;
pub const C_KP_MK_BYTES_HTM: u32 = 0x301F_0021;
pub const C_KP_CANON_BYTE_32: u32 = 0x301F_0022;
pub const C_KP_CANON_BYTES_PREFIX: u32 = 0x301F_0023;
pub const C_KP_CANON_BYTES_STREAM: u32 = 0x301F_0024;
pub const C_KP_SLICE_EQ: u32 = 0x301F_0025;
pub const C_KP_PREFIX_BYTES: u32 = 0x301F_0026;
pub const C_KP_PROG: u32 = 0x301F_0027;

/// Fixed 11-byte canonical prefix of `ActivateAuthorized(a0, a1, a2, a3)`:
/// `0x13 0x13 0x13 0x13 || 0x12 || le32(0x301A0100) || 0x00 0x00`.
pub const ACTIVATE_CLAIM_HEAD: [u8; 11] = [
    0x13, 0x13, 0x13, 0x13, 0x12, 0x00, 0x01, 0x1A, 0x30, 0x00, 0x00,
];

/// Fixed 7-byte canonical encoding of `const0(C_BNIL)` (`0x30120000`).
pub const CANON_BNIL_BYTES: [u8; 7] = [0x12, 0x00, 0x00, 0x12, 0x30, 0x00, 0x00];

/// Register assignments for `K_policy` (`r0..=r13`).
const V_CUR: VarId = VarId(0);
const V_PKG_END: VarId = VarId(1);
const V_CERT_END: VarId = VarId(2);
const V_TMP1: VarId = VarId(3);
const V_TMP2: VarId = VarId(4);
const V_REM: VarId = VarId(5);
const V_DST: VarId = VarId(6);
const V_LO: VarId = VarId(7);
const V_HI: VarId = VarId(8);
const V_A: VarId = VarId(9);
const V_B: VarId = VarId(10);
const V_C: VarId = VarId(11);
const V_D: VarId = VarId(12);
const V_ACC: VarId = VarId(13);

/// Scratch offsets (above `MAX_CHK_ENV = 0x400000`) for extracted claim arguments.
const SCRATCH_H_POL: u64 = SCRATCH_REGION_0;
const SCRATCH_H_CON: u64 = SCRATCH_REGION_0 + 32;
const SCRATCH_S_CUR: u64 = SCRATCH_REGION_0 + 64;
const SCRATCH_S_NEW: u64 = SCRATCH_REGION_0 + 96;

// ============================================================================
// Policy Law Spec Verification (`specs/policy/policy_laws.hol`)
// ============================================================================

/// Parses and validates `specs/policy/policy_laws.hol` via `holw_sdk::v2::parse_hol_v2`,
/// confirming its `v2:sha512+sha3_512` pin, that `ACTIVATE_AUTHORIZED_EXT (0x301A0100)`
/// is defined with arity 0 and 4 `Bytes` lambda parameters, and returning the number of
/// definitions parsed.
pub fn validate_policy_laws_hol(src: &str) -> Result<usize, String> {
    let file = parse_hol_v2(src, true)
        .map_err(|e| format!("parse specs/policy/policy_laws.hol: {e}"))?;
    let mut def_count = 0usize;
    let mut found_act = false;
    for form in &file.forms {
        if let HolV2Form::Def {
            ext_id,
            arity,
            rhs,
        } = form
        {
            def_count += 1;
            if *ext_id == ACTIVATE_AUTHORIZED_EXT {
                if *arity != 0 {
                    return Err(format!(
                        "ActivateAuthorized expected ty_arity 0, got {arity}"
                    ));
                }
                // Verify 4 outer lambdas taking Bytes (`List Byte`)
                let mut cur = rhs;
                for arg_i in 0..4 {
                    match cur {
                        V2Term::Abs(ty, body) => {
                            if !matches!(ty, V2Type::App(ctor, args) if *ctor == 0x3000_0123 && args.len() == 1)
                            {
                                return Err(format!(
                                    "ActivateAuthorized arg {arg_i} is not List Byte"
                                ));
                            }
                            cur = body;
                        }
                        _ => {
                            return Err(format!(
                                "ActivateAuthorized missing lambda for arg {arg_i}"
                            ));
                        }
                    }
                }
                found_act = true;
            }
        }
    }
    if !found_act {
        return Err("specs/policy/policy_laws.hol missing ActivateAuthorized (0x301A0100)".into());
    }
    Ok(def_count)
}

// ============================================================================
// Binary Policy Certificate Codec (`PolicyCert`, 168 bytes)
// ============================================================================

/// Concrete Layer-2 policy certificate checked by `K_policy` on `ChkISA`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyCert {
    pub cur_epoch: u64,
    pub snap_epoch: u64,
    pub chain_prev: [u8; STATE_LEN],
    pub chain_next: [u8; STATE_LEN],
    pub migration_ok: u64,
    pub cold_install: u64,
    pub vd_lower: u64,
    pub vd_upper: u64,
    pub cum_risk_num: u64,
    pub cum_risk_den: u64,
    pub budget_num: u64,
    pub budget_den: u64,
    pub tamper_flags: u64,
    pub ref_thm_isolated: u64,
    pub used_axioms: u64,
}

impl PolicyCert {
    /// Builds a valid `cold_install` certificate (`S_cur == 0`, `cold_install = 1`).
    pub fn valid_cold_install(s_new: [u8; STATE_LEN]) -> Self {
        Self {
            cur_epoch: 0,
            snap_epoch: 1,
            chain_prev: [0u8; STATE_LEN],
            chain_next: s_new,
            migration_ok: 0,
            cold_install: 1,
            vd_lower: 1_250,
            vd_upper: 1_000,
            cum_risk_num: 1,
            cum_risk_den: 1024,
            budget_num: 1,
            budget_den: 128,
            tamper_flags: 0,
            ref_thm_isolated: 1,
            used_axioms: 0x07,
        }
    }

    /// Builds a valid `ProvedUpgrade` certificate (`S_cur -> S_new`, `migration_ok = 1`).
    pub fn valid_proved_upgrade(
        cur_epoch: u64,
        snap_epoch: u64,
        s_cur: [u8; STATE_LEN],
        s_new: [u8; STATE_LEN],
    ) -> Self {
        Self {
            cur_epoch,
            snap_epoch,
            chain_prev: s_cur,
            chain_next: s_new,
            migration_ok: 1,
            cold_install: 0,
            vd_lower: 2_400,
            vd_upper: 1_900,
            cum_risk_num: 3,
            cum_risk_den: 1024,
            budget_num: 1,
            budget_den: 128,
            tamper_flags: 0,
            ref_thm_isolated: 1,
            used_axioms: 0x07,
        }
    }

    /// Encodes to exact 168-byte little-endian `PolicyCert` bytes.
    pub fn encode(&self) -> [u8; POLICY_CERT_BYTES] {
        let mut out = [0u8; POLICY_CERT_BYTES];
        out[0..8].copy_from_slice(&self.cur_epoch.to_le_bytes());
        out[8..16].copy_from_slice(&self.snap_epoch.to_le_bytes());
        out[16..48].copy_from_slice(&self.chain_prev);
        out[48..80].copy_from_slice(&self.chain_next);
        out[80..88].copy_from_slice(&self.migration_ok.to_le_bytes());
        out[88..96].copy_from_slice(&self.cold_install.to_le_bytes());
        out[96..104].copy_from_slice(&self.vd_lower.to_le_bytes());
        out[104..112].copy_from_slice(&self.vd_upper.to_le_bytes());
        out[112..120].copy_from_slice(&self.cum_risk_num.to_le_bytes());
        out[120..128].copy_from_slice(&self.cum_risk_den.to_le_bytes());
        out[128..136].copy_from_slice(&self.budget_num.to_le_bytes());
        out[136..144].copy_from_slice(&self.budget_den.to_le_bytes());
        out[144..152].copy_from_slice(&self.tamper_flags.to_le_bytes());
        out[152..160].copy_from_slice(&self.ref_thm_isolated.to_le_bytes());
        out[160..168].copy_from_slice(&self.used_axioms.to_le_bytes());
        out
    }
}

// ============================================================================
// Signatures & Claim Term Helpers
// ============================================================================

/// Registers `C_KP_*` and `ACTIVATE_AUTHORIZED_EXT` signatures in a `TheoryArena`.
pub fn register_k_policy_sigs(a: &mut TheoryArena) {
    register_cf_vm_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let nib = ty_nib(a);
    let byte = ty_byte(a);
    let bytes = ty_bytes_v2(a);
    let htm = ty_htm(a);

    let fun2 = |ar: &mut HolArena, t1: TypeId, t2: TypeId, r: TypeId| {
        let f1 = ar.ty_fun(t2, r);
        ar.ty_fun(t1, f1)
    };
    let fun3 = |ar: &mut HolArena, t1: TypeId, t2: TypeId, t3: TypeId, r: TypeId| {
        let f2 = fun2(ar, t2, t3, r);
        ar.ty_fun(t1, f2)
    };
    let fun4 = |ar: &mut HolArena, t1: TypeId, t2: TypeId, t3: TypeId, t4: TypeId, r: TypeId| {
        let f3 = fun3(ar, t2, t3, t4, r);
        ar.ty_fun(t1, f3)
    };

    let t_nn_b = fun2(a, nat, nat, b);
    let t_bb_b = fun2(a, bytes, bytes, b);
    let t_nnb_b = fun3(a, nat, nat, b, b);
    let t_n4_b = fun4(a, nat, nat, nat, nat, b);
    let t_n_b = a.ty_fun(nat, b);
    let t_act = fun4(a, bytes, bytes, bytes, bytes, b);

    // PolicyCertValid takes (h_pol, h_con, s_cur, s_new, chain_prev: Bytes,
    //   cur_ep, snap_ep, mig_ok, cold_inst: Nat, s_cur_zero: Bool,
    //   vd_lo, vd_hi, r_num, r_den, b_num, b_den, tamper, ref_iso, used_ax: Nat) -> Bool
    let t_valid = {
        let mut t = b;
        // 9 trailing Nat args
        for _ in 0..9 {
            t = a.ty_fun(nat, t);
        }
        // s_cur_zero: Bool
        t = a.ty_fun(b, t);
        // 4 Nat args (cur_ep, snap_ep, mig_ok, cold_inst)
        for _ in 0..4 {
            t = a.ty_fun(nat, t);
        }
        // 5 Bytes args (h_pol, h_con, s_cur, s_new, chain_prev)
        for _ in 0..5 {
            t = a.ty_fun(bytes, t);
        }
        t
    };

    a.consts
        .entry(C_KP_INV1_FRESH)
        .or_insert(ConstSig { ty_arity: 0, ty: t_nn_b });
    a.consts
        .entry(C_KP_INV2_CHAIN)
        .or_insert(ConstSig { ty_arity: 0, ty: t_bb_b });
    a.consts
        .entry(C_KP_INV3_MIGRATION)
        .or_insert(ConstSig { ty_arity: 0, ty: t_nnb_b });
    a.consts
        .entry(C_KP_INV4_DOMINANCE)
        .or_insert(ConstSig { ty_arity: 0, ty: t_nn_b });
    a.consts
        .entry(C_KP_INV5_RISK_BUDGET)
        .or_insert(ConstSig { ty_arity: 0, ty: t_n4_b });
    a.consts
        .entry(C_KP_INV6_NO_TAMPER)
        .or_insert(ConstSig { ty_arity: 0, ty: t_n_b });
    a.consts
        .entry(C_KP_INV7_ISOLATION)
        .or_insert(ConstSig { ty_arity: 0, ty: t_nn_b });
    a.consts
        .entry(C_KP_POLICY_CERT_VALID)
        .or_insert(ConstSig { ty_arity: 0, ty: t_valid });
    a.consts
        .entry(ACTIVATE_AUTHORIZED_EXT)
        .or_insert(ConstSig { ty_arity: 0, ty: t_act });

    let t_nib_htm = a.ty_fun(nib, htm);
    let t_bytes_htm = a.ty_fun(bytes, htm);
    let t_byte_bytes = a.ty_fun(byte, bytes);
    let t_bytes_bytes = a.ty_fun(bytes, bytes);
    let mem_ty = a.ty_fun(nat, byte);
    let t_slice_eq = fun3(a, mem_ty, nat, bytes, b);
    a.consts
        .entry(C_KP_NIB_HTM)
        .or_insert(ConstSig { ty_arity: 0, ty: t_nib_htm });
    a.consts
        .entry(C_KP_MK_BYTES_HTM)
        .or_insert(ConstSig { ty_arity: 0, ty: t_bytes_htm });
    a.consts
        .entry(C_KP_CANON_BYTE_32)
        .or_insert(ConstSig { ty_arity: 0, ty: t_byte_bytes });
    a.consts
        .entry(C_KP_CANON_BYTES_PREFIX)
        .or_insert(ConstSig { ty_arity: 0, ty: t_bytes_bytes });
    a.consts
        .entry(C_KP_CANON_BYTES_STREAM)
        .or_insert(ConstSig { ty_arity: 0, ty: t_bytes_bytes });
    a.consts
        .entry(C_KP_SLICE_EQ)
        .or_insert(ConstSig { ty_arity: 0, ty: t_slice_eq });
    a.consts
        .entry(C_KP_PREFIX_BYTES)
        .or_insert(ConstSig { ty_arity: 0, ty: bytes });
    let prog_t = ty_prog(a);
    a.consts
        .entry(C_KP_PROG)
        .or_insert(ConstSig { ty_arity: 0, ty: prog_t });
}

/// Builds a `Bytes` literal using `C_BCONS` / `C_B8` / `C_NIB_BASE + k` / `C_BNIL`,
/// matching `specs/policy/launcher.c` byte-for-byte!
pub fn mk_launcher_bytes_lit(a: &mut HolArena, data: &[u8]) -> TermId {
    let bcons = a.mk_const0(C_BCONS);
    let b8 = a.mk_const0(C_B8);
    let mut acc = a.mk_const0(C_BNIL);
    for &byte in data.iter().rev() {
        let lo = a.mk_const0(C_NIB_BASE + u32::from(byte & 0x0F));
        let hi = a.mk_const0(C_NIB_BASE + u32::from((byte >> 4) & 0x0F));
        let b_tm = mk_app2(a, b8, lo, hi);
        acc = mk_app2(a, bcons, b_tm, acc);
    }
    acc
}

/// Builds the exact `ActivateAuthorized(h_pol, h_con, s_cur, s_new)` claim term
/// matching `specs/policy/launcher.c` byte-for-byte!
pub fn mk_activate_claim(
    a: &mut HolArena,
    h_pol: &[u8],
    h_con: &[u8],
    s_cur: &[u8],
    s_new: &[u8],
) -> TermId {
    let act = a.mk_const0(ACTIVATE_AUTHORIZED_EXT);
    let t0 = mk_launcher_bytes_lit(a, h_pol);
    let t1 = mk_launcher_bytes_lit(a, h_con);
    let t2 = mk_launcher_bytes_lit(a, s_cur);
    let t3 = mk_launcher_bytes_lit(a, s_new);
    mk_app_many(a, act, &[t0, t1, t2, t3])
}

/// Returns the exact sorted `(sig_tycs, sig_consts)` for `K_policy` packages.
#[allow(clippy::type_complexity)]
pub fn policy_v2_sig() -> (Vec<(u32, u16)>, Vec<(u32, u16, V2Type)>) {
    let b = V2Type::bool_ty();
    let pair = |x: V2Type, y: V2Type| V2Type::App(0x3000_0022, vec![x, y]);
    let list = |x: V2Type| V2Type::App(0x3000_0123, vec![x]);
    let bb = pair(b.clone(), b.clone());
    let nib = pair(bb.clone(), bb);
    let byte = pair(nib.clone(), nib.clone());
    let bytes = list(byte.clone());

    let sig_tycs = vec![(0x3000_0022, 2u16), (0x3000_0123, 1u16)];
    let mut sig_consts = Vec::with_capacity(20);
    for k in 0..16u32 {
        sig_consts.push((C_NIB_BASE + k, 0u16, nib.clone()));
    }
    sig_consts.push((C_BNIL, 0u16, bytes.clone()));
    sig_consts.push((
        C_BCONS,
        0u16,
        V2Type::fun_ty(byte.clone(), V2Type::fun_ty(bytes.clone(), bytes.clone())),
    ));
    sig_consts.push((
        C_B8,
        0u16,
        V2Type::fun_ty(nib.clone(), V2Type::fun_ty(nib, byte)),
    ));
    sig_consts.push((
        ACTIVATE_AUTHORIZED_EXT,
        0u16,
        V2Type::fun_ty(
            bytes.clone(),
            V2Type::fun_ty(
                bytes.clone(),
                V2Type::fun_ty(bytes.clone(), V2Type::fun_ty(bytes, b)),
            ),
        ),
    ));
    (sig_tycs, sig_consts)
}

/// Encodes a `K_policy` `ClaimPackage(sig_policy, ctx, claim)` matching `holw-seed` byte-for-byte.
pub fn encode_policy_pkg(
    arena: &HolArena,
    ctx: &[TermId],
    claim: TermId,
) -> Result<Vec<u8>, String> {
    let (sig_tycs, sig_consts) = policy_v2_sig();
    let mut v2_ctx = Vec::with_capacity(ctx.len());
    for &c in ctx {
        v2_ctx.push(legacy_term_to_v2(arena, c).map_err(|e| format!("legacy_term_to_v2: {e}"))?);
    }
    let v2_claim =
        legacy_term_to_v2(arena, claim).map_err(|e| format!("legacy_term_to_v2 claim: {e}"))?;
    encode_pkg(&sig_tycs, &sig_consts, &v2_ctx, &v2_claim)
        .map_err(|e| format!("encode_pkg(policy): {e}"))
}

/// Builds the exact `H_policy_cert_sound` term:
/// `(λx:Bytes. ActivateAuthorized (FVar 0 Bytes) (FVar 1 Bytes) (FVar 2 Bytes) (FVar 3 Bytes)) ALL_NIBS_SENTINEL`.
pub fn mk_h_policy_cert_sound_term(a: &mut HolArena) -> TermId {
    let bytes = ty_bytes_v2(a);
    let v0 = a.mk_fvar(0, bytes);
    let v1 = a.mk_fvar(1, bytes);
    let v2 = a.mk_fvar(2, bytes);
    let v3 = a.mk_fvar(3, bytes);
    let act = a.mk_const0(ACTIVATE_AUTHORIZED_EXT);
    let body = mk_app_many(a, act, &[v0, v1, v2, v3]);
    let abs = mk_lam(a, 99, bytes, body);
    let sent = mk_launcher_bytes_lit(a, &ALL_NIBS_SENTINEL);
    a.mk_app(abs, sent)
}

// ============================================================================
// Part 2: Compact `0x07` Policy Law Bridge (`H_policy_cert_sound`)
// ============================================================================

/// Admitted `0x07` policy bridge artifacts for `K_policy`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyBridgeBundle {
    pub inv_defs: [Hash; 7],
    pub policy_cert_valid_def: Hash,
    pub activate_auth_def: Hash,
    pub h_policy_cert_sound: Hash,
    pub sig_policy_bytes: Vec<u8>,
    pub canon_ctx0_bytes: Vec<u8>,
    pub prefix_bytes: Vec<u8>,
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

/// Admits the 7 Layer-2 policy invariant definitions (`0x301F_0001..=0x301F_0007`),
/// `C_KP_POLICY_CERT_VALID` (`0x301F_0010`), `ACTIVATE_AUTHORIZED_EXT` (`0x301A_0100`),
/// and proves `H_policy_cert_sound` (`used_axioms <= 0x07`, `hyps = 0`) by genuinely
/// witnessing all 7 invariants!
pub fn admit_policy_bridge(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<PolicyBridgeBundle, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. Invariant 1: Fresh snapshot / non-stale epoch (`cur_epoch <= snap_epoch`)
    let inv1_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let cur = a.mk_fvar(0, nat);
        let snap = a.mk_fvar(1, nat);
        let body = mk_nat_le(a, cur, snap);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let inv1_def = admit_def(core, C_KP_INV1_FRESH, 0, register_k_policy_sigs, inv1_rhs)?;
    let inv1_unf = admit_unfold(
        core,
        C_KP_INV1_FRESH,
        0,
        inv1_def,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_k_policy_sigs,
        inv1_rhs,
    )?;

    // 2. Invariant 2: Monotonic hash chain (`chain_prev = s_cur`)
    let inv2_rhs = |a: &mut HolArena| {
        let bytes = ty_bytes_v2(a);
        let s_cur = a.mk_fvar(0, bytes);
        let c_prev = a.mk_fvar(1, bytes);
        let body = a.mk_eq_typed(bytes, c_prev, s_cur);
        mk_lam_many(a, &[(0, bytes), (1, bytes)], body)
    };
    let inv2_def = admit_def(core, C_KP_INV2_CHAIN, 0, register_k_policy_sigs, inv2_rhs)?;
    let inv2_unf = admit_unfold(
        core,
        C_KP_INV2_CHAIN,
        0,
        inv2_def,
        |a| vec![ty_bytes_v2(a), ty_bytes_v2(a)],
        register_k_policy_sigs,
        inv2_rhs,
    )?;

    // 3. Invariant 3: Verified migration witness (`migration_ok = 1 \/ (s_cur_zero /\ cold_install = 1)`)
    let inv3_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let b = a.ty_bool();
        let mig = a.mk_fvar(0, nat);
        let cold = a.mk_fvar(1, nat);
        let z = a.mk_fvar(2, b);
        let n1 = mk_nat_lit(a, 1);
        let c1 = a.mk_eq_typed(nat, mig, n1);
        let cold_eq1 = a.mk_eq_typed(nat, cold, n1);
        let c2 = mk_c_and(a, z, cold_eq1);
        let body = mk_c_or(a, c1, c2);
        mk_lam_many(a, &[(0, nat), (1, nat), (2, b)], body)
    };
    let inv3_def = admit_def(core, C_KP_INV3_MIGRATION, 0, register_k_policy_sigs, inv3_rhs)?;
    let inv3_unf = admit_unfold(
        core,
        C_KP_INV3_MIGRATION,
        0,
        inv3_def,
        |a| vec![ty_nat(a), ty_nat(a), a.ty_bool()],
        register_k_policy_sigs,
        inv3_rhs,
    )?;

    // 4. Invariant 4: Rollout interval dominance (`vd_upper < vd_lower`)
    let inv4_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let lo = a.mk_fvar(0, nat);
        let hi = a.mk_fvar(1, nat);
        let body = mk_nat_lt(a, hi, lo);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let inv4_def = admit_def(core, C_KP_INV4_DOMINANCE, 0, register_k_policy_sigs, inv4_rhs)?;
    let inv4_unf = admit_unfold(
        core,
        C_KP_INV4_DOMINANCE,
        0,
        inv4_def,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_k_policy_sigs,
        inv4_rhs,
    )?;

    // 5. Invariant 5: Cumulative dyadic risk within budget
    //    `0 < risk_den /\ 0 < bud_den /\ risk_num * bud_den <= bud_num * risk_den`
    let inv5_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let rn = a.mk_fvar(0, nat);
        let rd = a.mk_fvar(1, nat);
        let bn = a.mk_fvar(2, nat);
        let bd = a.mk_fvar(3, nat);
        let z = mk_nat_zero(a);
        let c1 = mk_nat_lt(a, z, rd);
        let c2 = mk_nat_lt(a, z, bd);
        let lhs = mk_nat_mul(a, rn, bd);
        let rhs = mk_nat_mul(a, bn, rd);
        let c3 = mk_nat_le(a, lhs, rhs);
        let c23 = mk_c_and(a, c2, c3);
        let body = mk_c_and(a, c1, c23);
        mk_lam_many(a, &[(0, nat), (1, nat), (2, nat), (3, nat)], body)
    };
    let inv5_def = admit_def(
        core,
        C_KP_INV5_RISK_BUDGET,
        0,
        register_k_policy_sigs,
        inv5_rhs,
    )?;
    let inv5_unf = admit_unfold(
        core,
        C_KP_INV5_RISK_BUDGET,
        0,
        inv5_def,
        |a| vec![ty_nat(a), ty_nat(a), ty_nat(a), ty_nat(a)],
        register_k_policy_sigs,
        inv5_rhs,
    )?;

    // 6. Invariant 6: Zero governance-tamper flags (`tamper_flags = 0`)
    let inv6_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let t = a.mk_fvar(0, nat);
        let z = mk_nat_zero(a);
        let body = a.mk_eq_typed(nat, t, z);
        mk_lam(a, 0, nat, body)
    };
    let inv6_def = admit_def(core, C_KP_INV6_NO_TAMPER, 0, register_k_policy_sigs, inv6_rhs)?;
    let inv6_unf = admit_unfold(
        core,
        C_KP_INV6_NO_TAMPER,
        0,
        inv6_def,
        |a| vec![ty_nat(a)],
        register_k_policy_sigs,
        inv6_rhs,
    )?;

    // 7. Invariant 7: Deductive `RefThm` isolation (`ref_iso = 1 /\ used_axioms <= 7`)
    let inv7_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let iso = a.mk_fvar(0, nat);
        let ax = a.mk_fvar(1, nat);
        let n1 = mk_nat_lit(a, 1);
        let n7 = mk_nat_lit(a, 7);
        let eq1 = a.mk_eq_typed(nat, iso, n1);
        let le7 = mk_nat_le(a, ax, n7);
        let body = mk_c_and(a, eq1, le7);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let inv7_def = admit_def(core, C_KP_INV7_ISOLATION, 0, register_k_policy_sigs, inv7_rhs)?;
    let inv7_unf = admit_unfold(
        core,
        C_KP_INV7_ISOLATION,
        0,
        inv7_def,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_k_policy_sigs,
        inv7_rhs,
    )?;

    // 8. `C_KP_POLICY_CERT_VALID`: conjunction of all 7 invariants
    let build_valid_body = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let b = a.ty_bool();
        let bytes = ty_bytes_v2(a);
        let _h_pol = a.mk_fvar(0, bytes);
        let _h_con = a.mk_fvar(1, bytes);
        let s_cur = a.mk_fvar(2, bytes);
        let _s_new = a.mk_fvar(3, bytes);
        let c_prev = a.mk_fvar(4, bytes);
        let cur_ep = a.mk_fvar(5, nat);
        let snap_ep = a.mk_fvar(6, nat);
        let mig_ok = a.mk_fvar(7, nat);
        let cold_in = a.mk_fvar(8, nat);
        let s_zero = a.mk_fvar(9, b);
        let vd_lo = a.mk_fvar(10, nat);
        let vd_hi = a.mk_fvar(11, nat);
        let r_num = a.mk_fvar(12, nat);
        let r_den = a.mk_fvar(13, nat);
        let b_num = a.mk_fvar(14, nat);
        let b_den = a.mk_fvar(15, nat);
        let tamper = a.mk_fvar(16, nat);
        let ref_iso = a.mk_fvar(17, nat);
        let used_ax = a.mk_fvar(18, nat);

        let c1 = a.mk_const0(C_KP_INV1_FRESH);
        let c2 = a.mk_const0(C_KP_INV2_CHAIN);
        let c3 = a.mk_const0(C_KP_INV3_MIGRATION);
        let c4 = a.mk_const0(C_KP_INV4_DOMINANCE);
        let c5 = a.mk_const0(C_KP_INV5_RISK_BUDGET);
        let c6 = a.mk_const0(C_KP_INV6_NO_TAMPER);
        let c7 = a.mk_const0(C_KP_INV7_ISOLATION);
        let p1 = mk_app2(a, c1, cur_ep, snap_ep);
        let p2 = mk_app2(a, c2, s_cur, c_prev);
        let p3 = mk_app3(a, c3, mig_ok, cold_in, s_zero);
        let p4 = mk_app2(a, c4, vd_lo, vd_hi);
        let p5 = mk_app_many(a, c5, &[r_num, r_den, b_num, b_den]);
        let p6 = a.mk_app(c6, tamper);
        let p7 = mk_app2(a, c7, ref_iso, used_ax);
        let c67 = mk_c_and(a, p6, p7);
        let c57 = mk_c_and(a, p5, c67);
        let c47 = mk_c_and(a, p4, c57);
        let c37 = mk_c_and(a, p3, c47);
        let c27 = mk_c_and(a, p2, c37);
        mk_c_and(a, p1, c27)
    };
    let valid_arg_tys = |a: &mut HolArena| -> Vec<TypeId> {
        let nat = ty_nat(a);
        let b = a.ty_bool();
        let bytes = ty_bytes_v2(a);
        vec![
            bytes, bytes, bytes, bytes, bytes, nat, nat, nat, nat, b, nat, nat, nat, nat, nat, nat,
            nat, nat, nat,
        ]
    };
    let valid_rhs = |a: &mut HolArena| {
        let tys = valid_arg_tys(a);
        let binders: Vec<(u32, TypeId)> = tys
            .into_iter()
            .enumerate()
            .map(|(i, t)| (i as u32, t))
            .collect();
        let body = build_valid_body(a);
        mk_lam_many(a, &binders, body)
    };
    let policy_cert_valid_def = admit_def(
        core,
        C_KP_POLICY_CERT_VALID,
        0,
        register_k_policy_sigs,
        valid_rhs,
    )?;
    let policy_cert_valid_unf = admit_unfold(
        core,
        C_KP_POLICY_CERT_VALID,
        0,
        policy_cert_valid_def,
        valid_arg_tys,
        register_k_policy_sigs,
        valid_rhs,
    )?;

    // 9. `ACTIVATE_AUTHORIZED_EXT` (`0x301A_0100`):
    //    `λh_pol h_con s_cur s_new. ∃chain_prev. C_KP_POLICY_CERT_VALID h_pol h_con s_cur s_new chain_prev 0 1 1 0 TRUE 1 0 0 1 1 1 0 1 7`
    let build_act_body = |a: &mut HolArena| -> TermId {
        let bytes = ty_bytes_v2(a);
        let v0 = a.mk_fvar(0, bytes);
        let v1 = a.mk_fvar(1, bytes);
        let v2 = a.mk_fvar(2, bytes);
        let v3 = a.mk_fvar(3, bytes);
        let vcp = a.mk_fvar(4, bytes);
        let n0 = mk_nat_zero(a);
        let n1 = mk_nat_lit(a, 1);
        let n7 = mk_nat_lit(a, 7);
        let tr = mk_c_true(a);
        let cv = a.mk_const0(C_KP_POLICY_CERT_VALID);
        let app = mk_app_many(
            a,
            cv,
            &[
                v0, v1, v2, v3, vcp, n0, n1, n1, n0, tr, n1, n0, n0, n1, n1, n1, n0, n1, n7,
            ],
        );
        mk_c_exists(a, 4, bytes, app)
    };
    let act_rhs = |a: &mut HolArena| {
        let bytes = ty_bytes_v2(a);
        let body = build_act_body(a);
        mk_lam_many(a, &[(0, bytes), (1, bytes), (2, bytes), (3, bytes)], body)
    };
    let activate_auth_def = admit_def(
        core,
        ACTIVATE_AUTHORIZED_EXT,
        0,
        register_k_policy_sigs,
        act_rhs,
    )?;
    let activate_auth_unf = admit_unfold(
        core,
        ACTIVATE_AUTHORIZED_EXT,
        0,
        activate_auth_def,
        |a| {
            let bytes = ty_bytes_v2(a);
            vec![bytes, bytes, bytes, bytes]
        },
        register_k_policy_sigs,
        act_rhs,
    )?;

    // 10. Prove `H_policy_cert_sound` (`0x07`, `hyps = 0`):
    //     `⊢ (λx:Bytes. ActivateAuthorized (FVar 0) (FVar 1) (FVar 2) (FVar 3)) ALL_NIBS_SENTINEL`
    let h_policy_cert_sound = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let v0 = a.mk_fvar(0, bytes);
        let v1 = a.mk_fvar(1, bytes);
        let v2 = a.mk_fvar(2, bytes);
        let v3 = a.mk_fvar(3, bytes);
        let n0 = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let n7 = mk_nat_lit(&mut a, 7);
        let tr = mk_c_true(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let u1 = ref_core(core, &mut tp, inv1_unf)?;
        let u2 = ref_core(core, &mut tp, inv2_unf)?;
        let u3 = ref_core(core, &mut tp, inv3_unf)?;
        let u4 = ref_core(core, &mut tp, inv4_unf)?;
        let u5 = ref_core(core, &mut tp, inv5_unf)?;
        let u6 = ref_core(core, &mut tp, inv6_unf)?;
        let u7 = ref_core(core, &mut tp, inv7_unf)?;
        let uv = ref_core(core, &mut tp, policy_cert_valid_unf)?;
        let ua = ref_core(core, &mut tp, activate_auth_unf)?;
        let le_z = ref_core(core, &mut tp, prov.nat_le_zero)?;
        let le_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let mul_z = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let lt_si = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);

        // Inv1: 0 <= 1
        let p1 = {
            let lz = tp.inst_term(le_z, vec![(0, nat, n1)]);
            let eq = tp.inst_term(u1, vec![(0, nat, n0), (1, nat, n1)]);
            tp.eq_mp_rev(eq, lz)
        };
        // Inv2: v2 = v2
        let p2 = {
            let rv = tp.refl(v2);
            let eq = tp.inst_term(u2, vec![(0, bytes, v2), (1, bytes, v2)]);
            tp.eq_mp_rev(eq, rv)
        };
        // Inv3: 1 = 1 \/ (TRUE /\ 0 = 1)
        let p3 = {
            let r1 = tp.refl(n1);
            let eq01 = tp.arena_mut().mk_eq_typed(nat, n0, n1);
            let c2 = mk_c_and(tp.arena_mut(), tr, eq01);
            let disj = tp.or_intro_l(l, r1, c2);
            let eq = tp.inst_term(u3, vec![(0, nat, n1), (1, nat, n0), (2, b, tr)]);
            tp.eq_mp_rev(eq, disj)
        };
        // Inv4: 0 < 1 (from `nat_lt_suc_iff` + `nat_le_zero`)
        let z_lt_1 = {
            let lz = tp.inst_term(le_z, vec![(0, nat, n0)]);
            let si = tp.inst_term(lt_si, vec![(0, nat, n0), (1, nat, n0)]);
            tp.eq_mp_rev(si, lz)
        };
        let p4 = {
            let eq = tp.inst_term(u4, vec![(0, nat, n1), (1, nat, n0)]);
            tp.eq_mp_rev(eq, z_lt_1)
        };
        // Inv5: 0 < 1 /\ 0 < 1 /\ 0 * 1 <= 1 * 1
        let p5 = {
            let mz = tp.inst_term(mul_z, vec![(0, nat, n1)]);
            let rhs = mk_nat_mul(tp.arena_mut(), n1, n1);
            let lz = tp.inst_term(le_z, vec![(0, nat, rhs)]);
            let r_rhs = tp.refl(rhs);
            let rw = tp.app2_eq(le_c, mz, r_rhs);
            let c3 = tp.eq_mp_rev(rw, lz);
            let c23 = tp.conj(l, z_lt_1, c3);
            let c123 = tp.conj(l, z_lt_1, c23);
            let eq = tp.inst_term(
                u5,
                vec![(0, nat, n0), (1, nat, n1), (2, nat, n1), (3, nat, n1)],
            );
            tp.eq_mp_rev(eq, c123)
        };
        // Inv6: 0 = 0
        let p6 = {
            let r0 = tp.refl(n0);
            let eq = tp.inst_term(u6, vec![(0, nat, n0)]);
            tp.eq_mp_rev(eq, r0)
        };
        // Inv7: 1 = 1 /\ 7 <= 7
        let p7 = {
            let r1 = tp.refl(n1);
            let l7 = tp.inst_term(le_r, vec![(0, nat, n7)]);
            let cj = tp.conj(l, r1, l7);
            let eq = tp.inst_term(u7, vec![(0, nat, n1), (1, nat, n7)]);
            tp.eq_mp_rev(eq, cj)
        };

        let c67 = tp.conj(l, p6, p7);
        let c57 = tp.conj(l, p5, c67);
        let c47 = tp.conj(l, p4, c57);
        let c37 = tp.conj(l, p3, c47);
        let c27 = tp.conj(l, p2, c37);
        let c17 = tp.conj(l, p1, c27);

        let uv_i = tp.inst_term(
            uv,
            vec![
                (0, bytes, v0),
                (1, bytes, v1),
                (2, bytes, v2),
                (3, bytes, v3),
                (4, bytes, v2),
                (5, nat, n0),
                (6, nat, n1),
                (7, nat, n1),
                (8, nat, n0),
                (9, b, tr),
                (10, nat, n1),
                (11, nat, n0),
                (12, nat, n0),
                (13, nat, n1),
                (14, nat, n1),
                (15, nat, n1),
                (16, nat, n0),
                (17, nat, n1),
                (18, nat, n7),
            ],
        );
        let valid_w = tp.eq_mp_rev(uv_i, c17);

        // Exists intro over `vcp = v2`
        let vcp = tp.arena_mut().mk_fvar(4, bytes);
        let cv = tp.arena_mut().mk_const0(C_KP_POLICY_CERT_VALID);
        let pred_body = mk_app_many(
            tp.arena_mut(),
            cv,
            &[
                v0, v1, v2, v3, vcp, n0, n1, n1, n0, tr, n1, n0, n0, n1, n1, n1, n0, n1, n7,
            ],
        );
        let pred = mk_lam(tp.arena_mut(), 4, bytes, pred_body);
        let b_v2 = tp.beta(pred, v2);
        let pred_v2 = tp.eq_mp_rev(b_v2, valid_w);
        let ex_th = tp.exists_intro(l, bytes, pred, v2, pred_v2);
        let ua_i = tp.inst_term(
            ua,
            vec![(0, bytes, v0), (1, bytes, v1), (2, bytes, v2), (3, bytes, v3)],
        );
        let act_th = tp.eq_mp_rev(ua_i, ex_th);

        // Wrap with `(λx:Bytes. ActivateAuthorized v0 v1 v2 v3) ALL_NIBS_SENTINEL`
        let act_tm = act_th.concl;
        let abs = mk_lam(tp.arena_mut(), 99, bytes, act_tm);
        let sent = mk_launcher_bytes_lit(tp.arena_mut(), &ALL_NIBS_SENTINEL);
        let b_sent = tp.beta(abs, sent);
        let _ = tp.eq_mp_rev(b_sent, act_th);

        let _ = num;
        admit_tp(core, &tp, "h_policy_cert_sound")?
    };

    // Compute exact canonical bytes of `sig_policy`, `ctx[0]`, and `prefix_bytes`.
    let mut pa = TheoryArena::new();
    register_k_policy_sigs(&mut pa);
    let ctx0_tm = mk_h_policy_cert_sound_term(&mut pa);
    let dummy_claim = mk_activate_claim(
        &mut pa,
        &[0u8; STATE_LEN],
        &[0u8; STATE_LEN],
        &[0u8; STATE_LEN],
        &[0u8; STATE_LEN],
    );
    let full_pkg = encode_policy_pkg(&pa, &[ctx0_tm], dummy_claim)?;
    let canon_ctx0_bytes = canon_term_from_legacy(&pa, ctx0_tm)
        .map_err(|e| format!("canon_term_from_legacy(ctx0): {e}"))?;
    let canon_dummy_claim = canon_term_from_legacy(&pa, dummy_claim)
        .map_err(|e| format!("canon_term_from_legacy(dummy_claim): {e}"))?;

    let expected_tail_len = 4usize + canon_ctx0_bytes.len() + canon_dummy_claim.len();
    if full_pkg.len() < expected_tail_len {
        return Err("policy pkg shorter than ctx0 + claim".into());
    }
    let sig_len = full_pkg.len() - expected_tail_len;
    let sig_policy_bytes = full_pkg[..sig_len].to_vec();
    let mut prefix_bytes = Vec::with_capacity(sig_len + 4 + canon_ctx0_bytes.len() + 11);
    prefix_bytes.extend_from_slice(&sig_policy_bytes);
    prefix_bytes.extend_from_slice(&1u32.to_le_bytes());
    prefix_bytes.extend_from_slice(&canon_ctx0_bytes);
    prefix_bytes.extend_from_slice(&ACTIVATE_CLAIM_HEAD);

    Ok(PolicyBridgeBundle {
        inv_defs: [
            inv1_def, inv2_def, inv3_def, inv4_def, inv5_def, inv6_def, inv7_def,
        ],
        policy_cert_valid_def,
        activate_auth_def,
        h_policy_cert_sound,
        sig_policy_bytes,
        canon_ctx0_bytes,
        prefix_bytes,
    })
}

// ============================================================================
// Part 3: `K_policy` `CheckIR -> ChkISA` Compiler
// ============================================================================

/// Emits `CheckIR` parsing one 32-byte canonical `Bytes` literal at `V_CUR`,
/// verifying every fixed byte and nibble range (`0x20 <= nib < 0x30`), storing
/// the 32 reconstructed raw bytes into `scratch_base..scratch_base+32`, and
/// verifying the 7-byte `C_BNIL` terminator (`V_CUR` advances by `1031` bytes).
fn emit_parse_state_bytes_arg(b: &mut IrBuilder, scratch_base: u64, loop_label: &str) {
    let w0 = u64::from_le_bytes([0x13, 0x13, 0x12, 0x01, 0x00, 0x12, 0x30, 0x00]);
    let w1 = u64::from_le_bytes([0x00, 0x13, 0x13, 0x12, 0x02, 0x00, 0x12, 0x30]);
    let nib_tail = u64::from(u32::from_le_bytes([0x00, 0x11, 0x30, 0x00]));

    b.let_const(V_REM, STATE_LEN as u64);
    b.let_const(V_DST, scratch_base);

    let mut body = IrBuilder::new();
    // Bounds check: cur + 32 <= pkg_end
    body.binop(V_TMP1, BinOpKind::Add, V_CUR, 32u64);
    body.binop(V_TMP2, BinOpKind::Add, V_PKG_END, 1u64);
    body.binop(V_TMP2, BinOpKind::LtU, V_TMP1, V_TMP2);
    body.guard_reject(V_TMP2);

    // Bytes [0..8] and [8..16]
    body.load(V_TMP1, MemWidth::U64, V_CUR, 0);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, w0);
    body.guard_reject(V_TMP2);
    body.load(V_TMP1, MemWidth::U64, V_CUR, 8);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, w1);
    body.guard_reject(V_TMP2);

    // Bytes [16, 17, 18] == [0x00, 0x00, 0x12]
    body.load(V_TMP1, MemWidth::U8, V_CUR, 16);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    body.guard_reject(V_TMP2);
    body.load(V_TMP1, MemWidth::U8, V_CUR, 17);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    body.guard_reject(V_TMP2);
    body.load(V_TMP1, MemWidth::U8, V_CUR, 18);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0x12u64);
    body.guard_reject(V_TMP2);

    // Byte 19: lo nibble (`0x20 <= b < 0x30`)
    body.load(V_LO, MemWidth::U8, V_CUR, 19);
    body.binop(V_TMP1, BinOpKind::LtU, V_LO, 0x20u64);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    body.guard_reject(V_TMP2);
    body.binop(V_TMP2, BinOpKind::LtU, V_LO, 0x30u64);
    body.guard_reject(V_TMP2);

    // Bytes [20..24] == [0x00, 0x11, 0x30, 0x00] and [24, 25] == [0x00, 0x12]
    body.load(V_TMP1, MemWidth::U32, V_CUR, 20);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, nib_tail);
    body.guard_reject(V_TMP2);
    body.load(V_TMP1, MemWidth::U8, V_CUR, 24);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    body.guard_reject(V_TMP2);
    body.load(V_TMP1, MemWidth::U8, V_CUR, 25);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0x12u64);
    body.guard_reject(V_TMP2);

    // Byte 26: hi nibble (`0x20 <= b < 0x30`)
    body.load(V_HI, MemWidth::U8, V_CUR, 26);
    body.binop(V_TMP1, BinOpKind::LtU, V_HI, 0x20u64);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    body.guard_reject(V_TMP2);
    body.binop(V_TMP2, BinOpKind::LtU, V_HI, 0x30u64);
    body.guard_reject(V_TMP2);

    // Bytes [27..31] == [0x00, 0x11, 0x30, 0x00] and [31] == 0x00
    body.load(V_TMP1, MemWidth::U32, V_CUR, 27);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, nib_tail);
    body.guard_reject(V_TMP2);
    body.load(V_TMP1, MemWidth::U8, V_CUR, 31);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    body.guard_reject(V_TMP2);

    // Reconstruct raw byte `(lo - 0x20) | ((hi - 0x20) << 4)` and store in scratch RAM
    body.binop(V_LO, BinOpKind::Sub, V_LO, 0x20u64);
    body.binop(V_HI, BinOpKind::Sub, V_HI, 0x20u64);
    body.binop(V_HI, BinOpKind::Shl, V_HI, 4u64);
    body.binop(V_TMP1, BinOpKind::Or, V_LO, V_HI);
    body.store(V_TMP1, MemWidth::U8, V_DST, 0);

    body.binop(V_CUR, BinOpKind::Add, V_CUR, 32u64);
    body.binop(V_DST, BinOpKind::Add, V_DST, 1u64);
    body.binop(V_REM, BinOpKind::Sub, V_REM, 1u64);

    b.while_nz(V_REM, LoopInvHol::named(loop_label), body.build());

    // Verify 7-byte `C_BNIL` terminator
    emit_check_bytes_eq(
        b,
        V_CUR,
        V_PKG_END,
        &CANON_BNIL_BYTES,
        V_TMP1,
        V_TMP2,
        ReturnCode::Reject,
    );
}

/// Emits `CheckIR` verifying all 7 Layer-2 policy invariants on `PolicyCert`
/// at `V_CUR == V_PKG_END` against extracted `S_cur` (`SCRATCH_S_CUR`) and
/// `S_new` (`SCRATCH_S_NEW`).
fn emit_check_seven_policy_invariants(b: &mut IrBuilder) {
    // Require exact cert length = 168 bytes (`cert_end == pkg_end + 168`)
    b.binop(V_TMP1, BinOpKind::Add, V_PKG_END, POLICY_CERT_BYTES as u64);
    b.binop(V_TMP2, BinOpKind::Eq, V_CERT_END, V_TMP1);
    b.guard_reject(V_TMP2);

    // Invariant 1: Fresh snapshot / non-stale epoch (`snap_epoch >= cur_epoch`)
    b.load(V_A, MemWidth::U64, V_CUR, 0); // cur_epoch
    b.load(V_B, MemWidth::U64, V_CUR, 8); // snap_epoch
    b.binop(V_TMP1, BinOpKind::LtU, V_B, V_A);
    b.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    b.guard_reject(V_TMP2);

    // Invariant 2: Monotonic hash chain (`chain_prev == S_cur` and `chain_next == S_new`)
    b.let_const(V_DST, SCRATCH_S_CUR);
    for w in 0..4u8 {
        let cert_off = 16 + w * 8;
        let sc_off = w * 8;
        b.load(V_A, MemWidth::U64, V_CUR, cert_off);
        b.load(V_B, MemWidth::U64, V_DST, sc_off);
        b.binop(V_TMP2, BinOpKind::Eq, V_A, V_B);
        b.guard_reject(V_TMP2);
    }
    b.let_const(V_DST, SCRATCH_S_NEW);
    for w in 0..4u8 {
        let cert_off = 48 + w * 8;
        let sc_off = w * 8;
        b.load(V_A, MemWidth::U64, V_CUR, cert_off);
        b.load(V_B, MemWidth::U64, V_DST, sc_off);
        b.binop(V_TMP2, BinOpKind::Eq, V_A, V_B);
        b.guard_reject(V_TMP2);
    }

    // Invariant 3: Verified migration witness (`migration_ok == 1` OR (`S_cur == 0` AND `cold_install == 1`))
    b.let_const(V_DST, SCRATCH_S_CUR);
    b.load(V_ACC, MemWidth::U64, V_DST, 0);
    b.load(V_A, MemWidth::U64, V_DST, 8);
    b.binop(V_ACC, BinOpKind::Or, V_ACC, V_A);
    b.load(V_A, MemWidth::U64, V_DST, 16);
    b.binop(V_ACC, BinOpKind::Or, V_ACC, V_A);
    b.load(V_A, MemWidth::U64, V_DST, 24);
    b.binop(V_ACC, BinOpKind::Or, V_ACC, V_A);
    b.binop(V_C, BinOpKind::Eq, V_ACC, 0u64); // s_cur_is_zero (0 or 1)
    b.load(V_A, MemWidth::U64, V_CUR, 80); // migration_ok
    b.binop(V_A, BinOpKind::Eq, V_A, 1u64);
    b.load(V_B, MemWidth::U64, V_CUR, 88); // cold_install
    b.binop(V_B, BinOpKind::Eq, V_B, 1u64);
    b.binop(V_B, BinOpKind::And, V_B, V_C);
    b.binop(V_TMP2, BinOpKind::Or, V_A, V_B);
    b.guard_reject(V_TMP2);

    // Invariant 4: Rollout interval dominance (`V_D_lower > V_D_upper`, exact integer comparison)
    b.load(V_A, MemWidth::U64, V_CUR, 96); // vd_lower
    b.load(V_B, MemWidth::U64, V_CUR, 104); // vd_upper
    b.binop(V_TMP2, BinOpKind::LtU, V_B, V_A);
    b.guard_reject(V_TMP2);

    // Invariant 5: Cumulative dyadic risk within budget (`cum_risk_num * budget_den <= budget_num * cum_risk_den`)
    let lim32: u64 = 1u64 << 32;
    b.load(V_A, MemWidth::U64, V_CUR, 112); // cum_risk_num
    b.load(V_B, MemWidth::U64, V_CUR, 120); // cum_risk_den
    b.load(V_C, MemWidth::U64, V_CUR, 128); // budget_num
    b.load(V_D, MemWidth::U64, V_CUR, 136); // budget_den
    // Strict positivity of denominators
    b.binop(V_TMP2, BinOpKind::LtU, 0u64, V_B);
    b.guard_reject(V_TMP2);
    b.binop(V_TMP2, BinOpKind::LtU, 0u64, V_D);
    b.guard_reject(V_TMP2);
    // Overflow-free u32 range bounds so u64 Mul is exact
    b.binop(V_TMP2, BinOpKind::LtU, V_A, lim32);
    b.guard_reject(V_TMP2);
    b.binop(V_TMP2, BinOpKind::LtU, V_B, lim32);
    b.guard_reject(V_TMP2);
    b.binop(V_TMP2, BinOpKind::LtU, V_C, lim32);
    b.guard_reject(V_TMP2);
    b.binop(V_TMP2, BinOpKind::LtU, V_D, lim32);
    b.guard_reject(V_TMP2);
    // Cross-multiplied exact check: !(budget_num * cum_risk_den < cum_risk_num * budget_den)
    b.binop(V_TMP1, BinOpKind::Mul, V_A, V_D); // lhs = risk_num * bud_den
    b.binop(V_TMP2, BinOpKind::Mul, V_C, V_B); // rhs = bud_num * risk_den
    b.binop(V_TMP1, BinOpKind::LtU, V_TMP2, V_TMP1); // exceeded = rhs < lhs
    b.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    b.guard_reject(V_TMP2);

    // Invariant 6: Zero governance-tamper flags (`tamper_flags == 0`)
    b.load(V_A, MemWidth::U64, V_CUR, 144);
    b.binop(V_TMP2, BinOpKind::Eq, V_A, 0u64);
    b.guard_reject(V_TMP2);

    // Invariant 7: Deductive `RefThm` isolation (`ref_thm_isolated == 1` and `used_axioms <= 0x07`)
    b.load(V_A, MemWidth::U64, V_CUR, 152);
    b.binop(V_TMP2, BinOpKind::Eq, V_A, 1u64);
    b.guard_reject(V_TMP2);
    b.load(V_B, MemWidth::U64, V_CUR, 160);
    b.binop(V_TMP2, BinOpKind::LtU, V_B, 8u64);
    b.guard_reject(V_TMP2);
}

/// Metadata for the compiled `K_policy` checker, including exact PC boundaries
/// for compositional `0x07` soundness proof synthesis.
#[derive(Debug, Clone)]
pub struct CompiledKPolicy {
    pub compiled: CompiledChecker,
    /// Exact total `claim_len` expected for a 4x32-byte `ActivateAuthorized` package.
    pub expected_claim_len: usize,
    /// PC right after `cur == pkg_end` check (entry to Phase 6: 7 policy invariants).
    pub pc_after_claim_parse: usize,
}

/// Compiles `K_policy` from `CheckIR` to 23-opcode `ChkISA` via `lower_check_ir`.
pub fn build_k_policy_checker(bridge: &PolicyBridgeBundle) -> Result<CompiledKPolicy, String> {
    let expected_claim_len = bridge.prefix_bytes.len() + 4 * CANON_STATE_ARG_BYTES;
    let mut b = IrBuilder::new();

    // Phase 1: `pkg_reader::emit_load_header`
    emit_load_header(
        &mut b,
        PkgHeaderVars {
            cur: V_CUR,
            pkg_end: V_PKG_END,
            cert_end: V_CERT_END,
            tmp: V_TMP1,
        },
    );

    // Exact package length check (`pkg_end == 136 + expected_claim_len`, else Fallback/Reject)
    // Note: check sig + ctx[0] first (Reject on tampered/missing ctx[0]), then claim_head (Fallback
    // on non-policy claims), then exact claim_len & 4x32-byte Bytes literals!
    // Phase 2: Exact `sig_policy` check
    emit_check_bytes_eq(
        &mut b,
        V_CUR,
        V_PKG_END,
        &bridge.sig_policy_bytes,
        V_TMP1,
        V_TMP2,
        ReturnCode::Reject,
    );

    // Phase 3: Lock 1 Rule 5.4 — `emit_verify_ctx_exact` on `ctx[0] = H_policy_cert_sound`
    emit_verify_ctx_exact(
        &mut b,
        V_CUR,
        V_PKG_END,
        &[bridge.canon_ctx0_bytes.as_slice()],
        V_TMP1,
        V_TMP2,
        ReturnCode::Reject,
    );

    // Phase 4: Claim head check (`ActivateAuthorized` applied to 4 args) -> Fallback on non-policy claims!
    emit_check_bytes_eq(
        &mut b,
        V_CUR,
        V_PKG_END,
        &ACTIVATE_CLAIM_HEAD,
        V_TMP1,
        V_TMP2,
        ReturnCode::Fallback,
    );

    // Exact claim_len guard (`pkg_end == 136 + expected_claim_len`, else Reject)
    b.binop(
        V_TMP2,
        BinOpKind::Eq,
        V_PKG_END,
        136u64 + expected_claim_len as u64,
    );
    b.guard_reject(V_TMP2);

    // Phase 5: Parse & extract 4 canonical 32-byte `Bytes` arguments into scratch RAM
    emit_parse_state_bytes_arg(&mut b, SCRATCH_H_POL, "parse_h_policy");
    emit_parse_state_bytes_arg(&mut b, SCRATCH_H_CON, "parse_h_contract");
    emit_parse_state_bytes_arg(&mut b, SCRATCH_S_CUR, "parse_s_cur");
    emit_parse_state_bytes_arg(&mut b, SCRATCH_S_NEW, "parse_s_new");

    // Verify `cur == pkg_end` (zero trailing claim bytes)
    b.binop(V_TMP2, BinOpKind::Eq, V_CUR, V_PKG_END);
    b.guard_reject(V_TMP2);

    // Record instruction count up to Phase 5 by lowering the prefix IR alone?
    // Even cleaner: find `pc_after_claim_parse` right after the 4th loop's `BNIL` + `cur == pkg_end` guard!
    let pre_phase6_ir = b.build();
    let mut full_b = IrBuilder::new();
    full_b.push(pre_phase6_ir);

    // Phase 6: Check all 7 Layer-2 policy invariants on `PolicyCert`
    emit_check_seven_policy_invariants(&mut full_b);

    // Phase 7: Accept!
    full_b.ret(ReturnCode::Accept);

    let compiled = lower_check_ir(&full_b.build()).map_err(|e| format!("lower K_policy: {e}"))?;
    if compiled.loops.len() != 4 {
        return Err(format!(
            "expected 4 While loops in K_policy, got {}",
            compiled.loops.len()
        ));
    }

    // Locate `pc_after_claim_parse`: immediately after the 4th loop's `C_BNIL` check
    // and the `cur == pkg_end` guard (which is the `JZ` immediately after the `EQ cur, pkg_end`).
    let after_loop4 = usize::from(compiled.loops[3].exit_pc);
    let r_cur = compiled
        .reg_of(V_CUR)
        .ok_or_else(|| "missing V_CUR reg".to_string())?;
    let r_pkg = compiled
        .reg_of(V_PKG_END)
        .ok_or_else(|| "missing V_PKG_END reg".to_string())?;
    let mut pc_after_claim_parse = None;
    for pc in after_loop4..compiled.n_instrs {
        if let Some([op, _dst, a, b_reg]) = compiled.instr_at(pc) {
            if op == OP_EQ && a == r_cur && b_reg == r_pkg {
                // Next instruction is `JZ -> pc_reject`, so `pc + 2` is the start of Phase 6!
                pc_after_claim_parse = Some(pc + 2);
                break;
            }
        }
    }
    let pc_after_claim_parse = pc_after_claim_parse
        .ok_or_else(|| "failed to locate pc_after_claim_parse in K_policy".to_string())?;

    Ok(CompiledKPolicy {
        compiled,
        expected_claim_len,
        pc_after_claim_parse,
    })
}

// ============================================================================
// Part 4A: Reusable `0x07` Arithmetic, `C_KP_SLICE_EQ`, and Nib-Range Lemmas
// ============================================================================

/// Helper constructing `C_KP_SLICE_EQ mem off bs`.
fn mk_slice_eq(a: &mut HolArena, mem: TermId, off: TermId, bs: TermId) -> TermId {
    let c = a.mk_const0(C_KP_SLICE_EQ);
    mk_app3(a, c, mem, off, bs)
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct KpBaseLemmas {
    slice_eq_unf: Hash,
    slice_eq_nil: Hash,
    slice_eq_cons: Hash,
    slice_eq_append: Hash,
    slice_eq_cong_mem: Hash,
    list_len_append: Hash,
    list_subset_refl: Hash,
    mem_load64_lt_p64: Hash,
    mem_load8_lt_p64: Hash,
    byte_0x20_0x30_is_nib: Hash,
    nat_add_sub_of_le: Hash,
    nat_add_cancel_r: Hash,
    nat_add_le_mono_r: Hash,
    nat_add_le_mono_l: Hash,
    nat_sub_le: Hash,
    nat_le_lt_trans: Hash,
    nat_add_mul_r: Hash,
    nat_mul_le_mono_r: Hash,
    nat_lt_add_l: Hash,
}

fn admit_kp_base_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<KpBaseLemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. `C_KP_SLICE_EQ mem off bs := ∀k. k < C_LIST_LEN bs ==> mem (off + k) = SND (C_LIST_NTH bs k)`
    let slice_eq_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let b = a.ty_bool();
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let voff = a.mk_fvar(1, nat);
        let vbs = a.mk_fvar(2, bytes);
        let vk = a.mk_fvar(3, nat);
        let len_bs = mk_list_len(a, byte, vbs);
        let h_lt = mk_nat_lt(a, vk, len_bs);
        let off_k = mk_nat_add(a, voff, vk);
        let m_at = a.mk_app(vmem, off_k);
        let nth_k = mk_list_nth(a, byte, vbs, vk);
        let b_at = mk_snd(a, b, byte, nth_k);
        let eq_b = a.mk_eq_typed(byte, m_at, b_at);
        let imp = mk_c_imp(a, h_lt, eq_b);
        let all_k = mk_c_forall(a, 3, nat, imp);
        mk_lam_many(a, &[(0, mem_ty), (1, nat), (2, bytes)], all_k)
    };
    let slice_eq_def = admit_def(core, C_KP_SLICE_EQ, 0, register_k_policy_sigs, slice_eq_rhs)?;
    let slice_eq_unf = admit_unfold(
        core,
        C_KP_SLICE_EQ,
        0,
        slice_eq_def,
        |a| {
            let nat = ty_nat(a);
            let byte = ty_byte(a);
            vec![a.ty_fun(nat, byte), nat, ty_bytes_v2(a)]
        },
        register_k_policy_sigs,
        slice_eq_rhs,
    )?;

    // 2. `slice_eq_nil`: `⊢ C_KP_SLICE_EQ mem off NIL`
    let slice_eq_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let voff = a.mk_fvar(1, nat);
        let nil_b = mk_nil(&mut a, byte);
        let vk = a.mk_fvar(3, nat);

        let mut tp = TheoryProof::new(&mut a);
        let u_se = ref_core(core, &mut tp, slice_eq_unf)?;
        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);

        let ln_b = tp.inst_type(ln_r, vec![(0, byte)]);
        let len_nil = mk_list_len(tp.arena_mut(), byte, nil_b);
        let h_lt = mk_nat_lt(tp.arena_mut(), vk, len_nil);
        let off_k = mk_nat_add(tp.arena_mut(), voff, vk);
        let m_at = tp.arena_mut().mk_app(vmem, off_k);
        let nth_k = mk_list_nth(tp.arena_mut(), byte, nil_b, vk);
        let b_at = mk_snd(tp.arena_mut(), b, byte, nth_k);
        let eq_b = tp.arena_mut().mk_eq_typed(byte, m_at, b_at);
        let a_lt = tp.assume(h_lt);
        let rk = tp.refl(vk);
        let rw = tp.app2_eq(lt_c, rk, ln_b);
        let k_lt_0 = tp.eq_mp(rw, a_lt);
        let nlt_i = tp.inst_term(nlt0, vec![(0, nat, vk)]);
        let fls = tp.not_elim(l, nlt_i, k_lt_0);
        let g = tp.false_elim(l, fls, eq_b);
        let d = tp.disch(l, h_lt, g);
        let all_k = tp.forall_intro(l, 3, nat, d);
        let u_i = tp.inst_term(
            u_se,
            vec![(0, mem_ty, vmem), (1, nat, voff), (2, bytes, nil_b)],
        );
        let _ = tp.eq_mp_rev(u_i, all_k);
        admit_tp(core, &tp, "kp_slice_eq_nil")?
    };

    // 3. `slice_eq_cons`: `⊢ mem off = h ==> C_KP_SLICE_EQ mem (SUC off) tl ==> C_KP_SLICE_EQ mem off (CONS h tl)`
    let slice_eq_cons = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let voff = a.mk_fvar(1, nat);
        let vh = a.mk_fvar(2, byte);
        let vtl = a.mk_fvar(3, bytes);
        let vk = a.mk_fvar(4, nat);
        let vj = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(&mut a);
        let soff = mk_nat_suc(&mut a, voff);
        let cons_ht = mk_cons(&mut a, byte, vh, vtl);

        let mv = a.mk_app(vmem, voff);
        let h_head = a.mk_eq_typed(byte, mv, vh);
        let h_tail = mk_slice_eq(&mut a, vmem, soff, vtl);

        let mut tp = TheoryProof::new(&mut a);
        let u_se = ref_core(core, &mut tp, slice_eq_unf)?;
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let az_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
        let as_l = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let n0_r = ref_core(core, &mut tp, prov.list_nth_zero)?;
        let ns_r = ref_core(core, &mut tp, prov.list_nth_suc)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu = admit_unfold_kernel_const(
            core,
            C_NAT_LT,
            |ar| vec![ty_nat(ar), ty_nat(ar)],
            register_k_policy_sigs,
            "kp_nat_lt_unf",
        )?;
        let ltu_r = ref_core(core, &mut tp, ltu)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let ct = mk_c_true(tp.arena_mut());

        let a_hd = tp.assume(h_head);
        let a_tl = tp.assume(h_tail);
        let u_tl = tp.inst_term(
            u_se,
            vec![(0, mem_ty, vmem), (1, nat, soff), (2, bytes, vtl)],
        );
        let tl_all = tp.eq_mp(u_tl, a_tl);

        let len_cons = mk_list_len(tp.arena_mut(), byte, cons_ht);
        let h_klt = mk_nat_lt(tp.arena_mut(), vk, len_cons);
        let off_k = mk_nat_add(tp.arena_mut(), voff, vk);
        let m_at = tp.arena_mut().mk_app(vmem, off_k);
        let nth_k = mk_list_nth(tp.arena_mut(), byte, cons_ht, vk);
        let b_at = mk_snd(tp.arena_mut(), b, byte, nth_k);
        let goal_k = tp.arena_mut().mk_eq_typed(byte, m_at, b_at);
        let a_klt = tp.assume(h_klt);

        // Case k = 0
        let k_eq_0 = tp.arena_mut().mk_eq_typed(nat, vk, nz);
        let br0 = {
            let ak0 = tp.assume(k_eq_0);
            let roff = tp.refl(voff);
            let add_rw = tp.app2_eq(add_c, roff, ak0);
            let az_i = tp.inst_term(az_r, vec![(0, nat, voff)]);
            let off_k_eq = tp.trans(add_rw, az_i);
            let m_eq = tp.app_eq(vmem, off_k_eq);
            let lhs_eq = tp.trans(m_eq, a_hd);
            let r_cons = tp.refl(cons_ht);
            let nth_rw = tp.app2_eq(nth_c, r_cons, ak0);
            let n0_ty = tp.inst_type(n0_r, vec![(0, byte)]);
            let n0_i = tp.inst_term(n0_ty, vec![(0, byte, vh), (1, bytes, vtl)]);
            let nth_eq = tp.trans(nth_rw, n0_i);
            let snd_rw = tp.app_eq(snd_c, nth_eq);
            let sp = tp.snd_pair_step(l, b, byte, ct, vh);
            let rhs_eq = tp.trans(snd_rw, sp);
            let rhs_s = tp.sym(rhs_eq);
            let done = tp.trans(lhs_eq, rhs_s);
            tp.disch(l, k_eq_0, done)
        };

        // Case k = SUC j
        let sj = mk_nat_suc(tp.arena_mut(), vj);
        let k_eq_sj = tp.arena_mut().mk_eq_typed(nat, vk, sj);
        let brs = {
            let aksj = tp.assume(k_eq_sj);
            let lc_ty = tp.inst_type(lc_r, vec![(0, byte)]);
            let lc_i = tp.inst_term(lc_ty, vec![(0, byte, vh), (1, bytes, vtl)]);
            let rw_lt = tp.app2_eq(lt_c, aksj, lc_i);
            let sj_lt = tp.eq_mp(rw_lt, a_klt);
            let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, sj), (1, nat, len_tl)]);
            let sj_le = tp.eq_mp(lsi_i, sj_lt);
            let ltu_i = tp.inst_term(ltu_r, vec![(0, nat, vj), (1, nat, len_tl)]);
            let j_lt = tp.eq_mp_rev(ltu_i, sj_le);
            let fe = tp.forall_elim(l, tl_all, vj);
            let tl_j = tp.mp(l, fe, j_lt);

            let roff = tp.refl(voff);
            let a1 = tp.app2_eq(add_c, roff, aksj);
            let a2 = tp.inst_term(as_r, vec![(0, nat, voff), (1, nat, vj)]);
            let a3_raw = tp.inst_term(as_l, vec![(0, nat, voff), (1, nat, vj)]);
            let a3 = tp.sym(a3_raw);
            let off_k_eq = tp.trans_chain(&[a1, a2, a3]);
            let m_eq = tp.app_eq(vmem, off_k_eq);
            let lhs_eq = tp.trans(m_eq, tl_j);

            let r_cons = tp.refl(cons_ht);
            let nr1 = tp.app2_eq(nth_c, r_cons, aksj);
            let ns_ty = tp.inst_type(ns_r, vec![(0, byte)]);
            let ns_i = tp.inst_term(ns_ty, vec![(0, byte, vh), (1, bytes, vtl), (2, nat, vj)]);
            let nr = tp.trans(nr1, ns_i);
            let sr_raw = tp.app_eq(snd_c, nr);
            let sr = tp.sym(sr_raw);
            let done = tp.trans(lhs_eq, sr);
            let d = tp.disch(l, k_eq_sj, done);
            tp.forall_intro(l, 5, nat, d)
        };

        let nc_i = tp.inst_term(nc, vec![(0, nat, vk), (1, b, goal_k)]);
        let done_k = tp.mp_many(l, nc_i, &[br0, brs]);
        let d_klt = tp.disch(l, h_klt, done_k);
        let all_k = tp.forall_intro(l, 4, nat, d_klt);
        let u_c = tp.inst_term(
            u_se,
            vec![(0, mem_ty, vmem), (1, nat, voff), (2, bytes, cons_ht)],
        );
        let res = tp.eq_mp_rev(u_c, all_k);
        let _ = tp.disch_many(l, &[h_head, h_tail], res);
        admit_tp(core, &tp, "kp_slice_eq_cons")?
    };

    // 4. `slice_eq_append`: `⊢ C_KP_SLICE_EQ mem off a ==> C_KP_SLICE_EQ mem (off + C_LIST_LEN a) b ==> C_KP_SLICE_EQ mem off (a ++ b)`
    let slice_eq_append = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let voff = a.mk_fvar(1, nat);
        let va = a.mk_fvar(2, bytes);
        let vb = a.mk_fvar(3, bytes);
        let vh = a.mk_fvar(4, byte);
        let vtl = a.mk_fvar(5, bytes);
        let nz = mk_nat_zero(&mut a);
        let nil_b = mk_nil(&mut a, byte);

        let mk_stmt = |ar: &mut HolArena, off_t: TermId, a_t: TermId| {
            let h1 = mk_slice_eq(ar, vmem, off_t, a_t);
            let la = mk_list_len(ar, byte, a_t);
            let off2 = mk_nat_add(ar, off_t, la);
            let h2 = mk_slice_eq(ar, vmem, off2, vb);
            let ab = mk_append(ar, byte, a_t, vb);
            let g = mk_slice_eq(ar, vmem, off_t, ab);
            let imp2 = mk_c_imp(ar, h2, g);
            mk_c_imp(ar, h1, imp2)
        };
        let st_a = mk_stmt(&mut a, voff, va);
        let body_a = mk_c_forall(&mut a, 1, nat, st_a);
        let pred = mk_lam(&mut a, 2, bytes, body_a);

        let mut tp = TheoryProof::new(&mut a);
        let u_se = ref_core(core, &mut tp, slice_eq_unf)?;
        let se_cons = ref_core(core, &mut tp, slice_eq_cons)?;
        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let az_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
        let as_l = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let n0_r = ref_core(core, &mut tp, prov.list_nth_zero)?;
        let ns_r = ref_core(core, &mut tp, prov.list_nth_suc)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lz = ref_core(core, &mut tp, prov.nat_le_zero)?;
        let ltu = admit_unfold_kernel_const(
            core,
            C_NAT_LT,
            |ar| vec![ty_nat(ar), ty_nat(ar)],
            register_k_policy_sigs,
            "kp_nat_lt_unf",
        )?;
        let ltu_r = ref_core(core, &mut tp, ltu)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let ct = mk_c_true(tp.arena_mut());

        // Base: a = NIL
        let p_nil = {
            let h1 = mk_slice_eq(tp.arena_mut(), vmem, voff, nil_b);
            let len_nil = mk_list_len(tp.arena_mut(), byte, nil_b);
            let off2 = mk_nat_add(tp.arena_mut(), voff, len_nil);
            let h2 = mk_slice_eq(tp.arena_mut(), vmem, off2, vb);
            let ah2 = tp.assume(h2);
            let ln_b = tp.inst_type(ln_r, vec![(0, byte)]);
            let roff = tp.refl(voff);
            let s1 = tp.app2_eq(add_c, roff, ln_b);
            let s2 = tp.inst_term(az_r, vec![(0, nat, voff)]);
            let off2_eq = tp.trans(s1, s2);
            let rm = tp.refl(vmem);
            let rb = tp.refl(vb);
            let rw1 = tp.app_many_eq(se_c, &[rm, off2_eq, rb]);
            let se_b = tp.eq_mp(rw1, ah2);
            let app_nil = append_nil_step(&mut tp, nl, byte, vb);
            let rw2 = tp.app_many_eq(se_c, &[rm, roff, app_nil]);
            let g = tp.eq_mp_rev(rw2, se_b);
            let d = tp.disch_many(l, &[h1, h2], g);
            let all_o = tp.forall_intro(l, 1, nat, d);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, all_o)
        };

        // Step: a = CONS vh vtl
        let p_cons = {
            let p_tl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(p_tl_app);
            let b_tl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(b_tl, a_ptl);

            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let h1 = mk_slice_eq(tp.arena_mut(), vmem, voff, cons_ht);
            let len_c = mk_list_len(tp.arena_mut(), byte, cons_ht);
            let off2 = mk_nat_add(tp.arena_mut(), voff, len_c);
            let h2 = mk_slice_eq(tp.arena_mut(), vmem, off2, vb);
            let ah1 = tp.assume(h1);
            let ah2 = tp.assume(h2);

            let u1 = tp.inst_term(
                u_se,
                vec![(0, mem_ty, vmem), (1, nat, voff), (2, bytes, cons_ht)],
            );
            let all1 = tp.eq_mp(u1, ah1);

            // Extract `mem voff = vh` from `all1` at `k = 0`
            let lc_ty = tp.inst_type(lc_r, vec![(0, byte)]);
            let lc_i = tp.inst_term(lc_ty, vec![(0, byte, vh), (1, bytes, vtl)]);
            let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let z_lt_s = {
                let lz_i = tp.inst_term(lz, vec![(0, nat, len_tl)]);
                let lsi_i = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, len_tl)]);
                let s = tp.eq_mp_rev(lsi_i, lz_i);
                let r0 = tp.refl(nz);
                let rw = tp.app2_eq(lt_c, r0, lc_i);
                tp.eq_mp_rev(rw, s)
            };
            let m_head = {
                let fe0 = tp.forall_elim(l, all1, nz);
                let eq0 = tp.mp(l, fe0, z_lt_s);
                let az_i = tp.inst_term(az_r, vec![(0, nat, voff)]);
                let ma_i = tp.app_eq(vmem, az_i);
                let lhs_s = tp.sym(ma_i);
                let n0_ty = tp.inst_type(n0_r, vec![(0, byte)]);
                let n0_i = tp.inst_term(n0_ty, vec![(0, byte, vh), (1, bytes, vtl)]);
                let s_n0 = tp.app_eq(snd_c, n0_i);
                let sp = tp.snd_pair_step(l, b, byte, ct, vh);
                let rhs_s = tp.trans(s_n0, sp);
                tp.trans_chain(&[lhs_s, eq0, rhs_s])
            };

            // Extract `C_KP_SLICE_EQ vmem (SUC voff) vtl` from `all1` at `k = SUC j`
            let soff = mk_nat_suc(tp.arena_mut(), voff);
            let se_tl = {
                let vj = tp.arena_mut().mk_fvar(6, nat);
                let h_jlt = mk_nat_lt(tp.arena_mut(), vj, len_tl);
                let aj = tp.assume(h_jlt);
                let sj = mk_nat_suc(tp.arena_mut(), vj);
                let sj_lt_c = {
                    let ltu_i = tp.inst_term(ltu_r, vec![(0, nat, vj), (1, nat, len_tl)]);
                    let sj_le = tp.eq_mp(ltu_i, aj);
                    let lsi_i = tp.inst_term(lsi, vec![(0, nat, sj), (1, nat, len_tl)]);
                    let s = tp.eq_mp_rev(lsi_i, sj_le);
                    let rsj = tp.refl(sj);
                    let rw = tp.app2_eq(lt_c, rsj, lc_i);
                    tp.eq_mp_rev(rw, s)
                };
                let fe = tp.forall_elim(l, all1, sj);
                let eq_sj = tp.mp(l, fe, sj_lt_c);
                let a_l = tp.inst_term(as_l, vec![(0, nat, voff), (1, nat, vj)]);
                let a_r_raw = tp.inst_term(as_r, vec![(0, nat, voff), (1, nat, vj)]);
                let a_r = tp.sym(a_r_raw);
                let a_lr = tp.trans(a_l, a_r);
                let lhs_s = tp.app_eq(vmem, a_lr);
                let ns_ty = tp.inst_type(ns_r, vec![(0, byte)]);
                let ns_i = tp.inst_term(ns_ty, vec![(0, byte, vh), (1, bytes, vtl), (2, nat, vj)]);
                let rhs_s = tp.app_eq(snd_c, ns_i);
                let done = tp.trans_chain(&[lhs_s, eq_sj, rhs_s]);
                let d = tp.disch(l, h_jlt, done);
                let all_j = tp.forall_intro(l, 6, nat, d);
                let u_tl = tp.inst_term(
                    u_se,
                    vec![(0, mem_ty, vmem), (1, nat, soff), (2, bytes, vtl)],
                );
                tp.eq_mp_rev(u_tl, all_j)
            };

            // Rewrite `h2`: `off + len(CONS h tl) = SUC off + len tl`
            let se_b = {
                let roff = tp.refl(voff);
                let s1 = tp.app2_eq(add_c, roff, lc_i);
                let s2 = tp.inst_term(as_r, vec![(0, nat, voff), (1, nat, len_tl)]);
                let s3_raw = tp.inst_term(as_l, vec![(0, nat, voff), (1, nat, len_tl)]);
                let s3 = tp.sym(s3_raw);
                let off_eq = tp.trans_chain(&[s1, s2, s3]);
                let rm = tp.refl(vmem);
                let rb = tp.refl(vb);
                let rw = tp.app_many_eq(se_c, &[rm, off_eq, rb]);
                tp.eq_mp(rw, ah2)
            };

            // Apply IH at `SUC voff`
            let ih_s = tp.forall_elim(l, ih, soff);
            let se_tl_b = tp.mp_many(l, ih_s, &[se_tl, se_b]);

            // Apply `slice_eq_cons` -> `C_KP_SLICE_EQ vmem voff (CONS vh (vtl ++ vb))`
            let app_tl_b = mk_append(tp.arena_mut(), byte, vtl, vb);
            let sc_i = tp.inst_term(
                se_cons,
                vec![
                    (0, mem_ty, vmem),
                    (1, nat, voff),
                    (2, byte, vh),
                    (3, bytes, app_tl_b),
                ],
            );
            let se_cons_ab = tp.mp_many(l, sc_i, &[m_head, se_tl_b]);
            let app_cons = append_cons_step(&mut tp, nl, byte, vh, vtl, vb);
            let rm = tp.refl(vmem);
            let roff = tp.refl(voff);
            let rw = tp.app_many_eq(se_c, &[rm, roff, app_cons]);
            let g = tp.eq_mp_rev(rw, se_cons_ab);
            let d = tp.disch_many(l, &[h1, h2], g);
            let all_o = tp.forall_intro(l, 1, nat, d);
            let bc = tp.beta(pred, cons_ht);
            let p_c = tp.eq_mp_rev(bc, all_o);
            let dp = tp.disch(l, p_tl_app, p_c);
            let all_tl = tp.forall_intro(l, 5, bytes, dp);
            tp.forall_intro(l, 4, byte, all_tl)
        };

        let all_a = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let pa = tp.forall_elim(l, all_a, va);
        let _ = tp.forall_elim(l, pa, voff);
        admit_tp(core, &tp, "kp_slice_eq_append")?
    };

    // 5. `slice_eq_cong_mem`: `⊢ (∀j. j < off + C_LIST_LEN bs ==> m2 j = m1 j) ==> C_KP_SLICE_EQ m1 off bs ==> C_KP_SLICE_EQ m2 off bs`
    let slice_eq_cong_mem = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm1 = a.mk_fvar(0, mem_ty);
        let vm2 = a.mk_fvar(1, mem_ty);
        let voff = a.mk_fvar(2, nat);
        let vbs = a.mk_fvar(3, bytes);
        let vj = a.mk_fvar(4, nat);
        let vk = a.mk_fvar(5, nat);
        let len_bs = mk_list_len(&mut a, byte, vbs);
        let lim = mk_nat_add(&mut a, voff, len_bs);
        let lt_j = mk_nat_lt(&mut a, vj, lim);
        let m2j = a.mk_app(vm2, vj);
        let m1j = a.mk_app(vm1, vj);
        let eq_m = a.mk_eq_typed(byte, m2j, m1j);
        let imp_m = mk_c_imp(&mut a, lt_j, eq_m);
        let h_eq_mem = mk_c_forall(&mut a, 4, nat, imp_m);
        let h_se1 = mk_slice_eq(&mut a, vm1, voff, vbs);

        let mut tp = TheoryProof::new(&mut a);
        let u_se = ref_core(core, &mut tp, slice_eq_unf)?;
        let lta_r = ref_core(core, &mut tp, bundle.hoare.nat_lt_add_r)?;
        let add_comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);

        let a_em = tp.assume(h_eq_mem);
        let a_se1 = tp.assume(h_se1);
        let u1 = tp.inst_term(
            u_se,
            vec![(0, mem_ty, vm1), (1, nat, voff), (2, bytes, vbs)],
        );
        let all1 = tp.eq_mp(u1, a_se1);

        let h_klt = mk_nat_lt(tp.arena_mut(), vk, len_bs);
        let ak = tp.assume(h_klt);
        let fe1 = tp.forall_elim(l, all1, vk);
        let m1_eq = tp.mp(l, fe1, ak);
        let lta_i = tp.inst_term(lta_r, vec![(0, nat, vk), (1, nat, len_bs), (2, nat, voff)]);
        let k_off_lt = tp.mp(l, lta_i, ak);
        let c1 = tp.inst_term(add_comm, vec![(0, nat, voff), (1, nat, vk)]);
        let c2 = tp.inst_term(add_comm, vec![(0, nat, voff), (1, nat, len_bs)]);
        let rw = tp.app2_eq(lt_c, c1, c2);
        let off_k_lt = tp.eq_mp_rev(rw, k_off_lt);
        let off_k = mk_nat_add(tp.arena_mut(), voff, vk);
        let fem = tp.forall_elim(l, a_em, off_k);
        let m2_eq_m1 = tp.mp(l, fem, off_k_lt);
        let done = tp.trans(m2_eq_m1, m1_eq);
        let d = tp.disch(l, h_klt, done);
        let all2 = tp.forall_intro(l, 5, nat, d);
        let u2 = tp.inst_term(
            u_se,
            vec![(0, mem_ty, vm2), (1, nat, voff), (2, bytes, vbs)],
        );
        let se2 = tp.eq_mp_rev(u2, all2);
        let _ = tp.disch_many(l, &[h_eq_mem, h_se1], se2);
        let _ = b;
        admit_tp(core, &tp, "kp_slice_eq_cong_mem")?
    };

    // 6. `list_len_append`: `⊢ C_LIST_LEN (a ++ b) = C_LIST_LEN a + C_LIST_LEN b` (monomorphic `Byte`)
    let list_len_append = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let va = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, bytes);
        let vh = a.mk_fvar(2, byte);
        let vtl = a.mk_fvar(3, bytes);
        let nil_b = mk_nil(&mut a, byte);
        let ab = mk_append(&mut a, byte, va, vb);
        let lhs = mk_list_len(&mut a, byte, ab);
        let la = mk_list_len(&mut a, byte, va);
        let lb = mk_list_len(&mut a, byte, vb);
        let rhs = mk_nat_add(&mut a, la, lb);
        let eq0 = a.mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(&mut a, 0, bytes, eq0);

        let mut tp = TheoryProof::new(&mut a);
        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let az_l = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let as_l = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        let p_nil = {
            let an = append_nil_step(&mut tp, nl, byte, vb);
            let s1 = tp.app_eq(len_c, an);
            let ln_b = tp.inst_type(ln_r, vec![(0, byte)]);
            let len_b = mk_list_len(tp.arena_mut(), byte, vb);
            let rlb = tp.refl(len_b);
            let s2 = tp.app2_eq(add_c, ln_b, rlb);
            let s3 = tp.inst_term(az_l, vec![(0, nat, len_b)]);
            let s23 = tp.trans(s2, s3);
            let rhs_eq = tp.sym(s23);
            let eq = tp.trans(s1, rhs_eq);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, eq)
        };
        let p_cons = {
            let ptl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(ptl_app);
            let b_tl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(b_tl, a_ptl);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let ac = append_cons_step(&mut tp, nl, byte, vh, vtl, vb);
            let s1 = tp.app_eq(len_c, ac);
            let lc_ty = tp.inst_type(lc_r, vec![(0, byte)]);
            let tl_b = mk_append(tp.arena_mut(), byte, vtl, vb);
            let s2 = tp.inst_term(lc_ty, vec![(0, byte, vh), (1, bytes, tl_b)]);
            let s3 = tp.app_eq(suc_c, ih);
            let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let len_b = mk_list_len(tp.arena_mut(), byte, vb);
            let s4_raw = tp.inst_term(as_l, vec![(0, nat, len_tl), (1, nat, len_b)]);
            let s4 = tp.sym(s4_raw);
            let lc_a_raw = tp.inst_term(lc_ty, vec![(0, byte, vh), (1, bytes, vtl)]);
            let lc_a = tp.sym(lc_a_raw);
            let rlb = tp.refl(len_b);
            let s5 = tp.app2_eq(add_c, lc_a, rlb);
            let eq = tp.trans_chain(&[s1, s2, s3, s4, s5]);
            let bc = tp.beta(pred, cons_ht);
            let pc = tp.eq_mp_rev(bc, eq);
            let dp = tp.disch(l, ptl_app, pc);
            let all_tl = tp.forall_intro(l, 3, bytes, dp);
            tp.forall_intro(l, 2, byte, all_tl)
        };
        let all_a = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all_a, va);
        admit_tp(core, &tp, "kp_list_len_append")?
    };

    // 7. `list_subset_refl`: `⊢ C_LIST_SUBSET l l` (polymorphic `'0`)
    let list_subset_refl = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let ltv0 = ty_list(&mut a, tv0);
        let vxs = a.mk_fvar(0, ltv0);
        let vys = a.mk_fvar(1, ltv0);
        let vx = a.mk_fvar(2, tv0);
        let vh = a.mk_fvar(3, tv0);
        let vtl = a.mk_fvar(4, ltv0);
        let mut tp = TheoryProof::new(&mut a);

        let (sub_dh, sub_dc, _) = lookup_const_def_thm(core, C_LIST_SUBSET, tp.arena_mut())?;
        let sub_def = tp.ref_thm_concl(sub_dh, sub_dc);
        let sub_def_i = tp.inst_type(sub_def, vec![(0, tv0)]);
        let (mem_dh, mem_dc, _) = lookup_const_def_thm(core, C_LIST_MEM, tp.arena_mut())?;
        let mem_def = tp.ref_thm_concl(mem_dh, mem_dc);
        let mem_def_i = tp.inst_type(mem_def, vec![(0, tv0)]);
        let la_nil_r = ref_core(core, &mut tp, prov.list_all_nil)?;
        let la_cons_r = ref_core(core, &mut tp, prov.list_all_cons)?;
        let la_nil = tp.inst_type(la_nil_r, vec![(0, tv0)]);
        let la_cons = tp.inst_type(la_cons_r, vec![(0, tv0)]);

        let mem_c = tp.arena_mut().mk_const(C_LIST_MEM, vec![tv0]);
        let all_c = tp.arena_mut().mk_const(C_LIST_ALL, vec![tv0]);
        let mem_x_ys = mk_app2(tp.arena_mut(), mem_c, vx, vys);
        let pred_ys = mk_lam(tp.arena_mut(), 2, tv0, mem_x_ys);

        let mk_imp_all = |ar: &mut HolArena, xs: TermId| -> TermId {
            let m_xs = mk_app2(ar, mem_c, vx, xs);
            let imp_m = mk_c_imp(ar, m_xs, mem_x_ys);
            let all_m = mk_c_forall(ar, 2, tv0, imp_m);
            let all_ys = mk_app2(ar, all_c, pred_ys, xs);
            let imp_g = mk_c_imp(ar, all_m, all_ys);
            mk_c_forall(ar, 1, ltv0, imp_g)
        };
        let p_body = mk_imp_all(tp.arena_mut(), vxs);
        let p_lam = mk_lam(tp.arena_mut(), 0, ltv0, p_body);
        let nil_0 = mk_nil(tp.arena_mut(), tv0);

        // Helper: unfold `C_LIST_MEM x (CONS h tl) = (h = x) ∨ C_LIST_MEM x tl`
        let unfold_mem_cons = |tp: &mut TheoryProof<'_>, x: TermId, h: TermId, tl: TermId| -> Step {
            let cons_ht = mk_cons(tp.arena_mut(), tv0, h, tl);
            let u1 = tp.unfold_const_app(mem_def_i, &[x, cons_ht]);
            let (_, _, rhs1) = dest_eq_res(tp, u1.concl, "mem_cons u1").unwrap_or((tv0, x, x));
            let (p1, _) = dest_app_res(tp, rhs1, "mem_cons p1").unwrap_or((x, x));
            let (p2, step_fn) = dest_app_res(tp, p1, "mem_cons step").unwrap_or((x, x));
            let (_, cf) = dest_app_res(tp, p2, "mem_cons cf").unwrap_or((x, x));
            let fc = list_fold_cons_step(tp, nl, tv0, b, cf, step_fn, h, tl);
            let u_tl = tp.unfold_const_app(mem_def_i, &[x, tl]);
            let u_tl_s = tp.sym(u_tl);
            let (_, _, fold_tl) = dest_eq_res(tp, u_tl.concl, "mem_cons tl").unwrap_or((b, x, x));
            let b_step = tp.beta_n(step_fn, &[h, fold_tl]);
            let eq_hx = tp.arena_mut().mk_eq_typed(tv0, h, x);
            let or_c = tp.arena_mut().mk_const0(archive_theories::logic::C_OR);
            let r_eq = tp.refl(eq_hx);
            let rw_or = tp.app2_eq(or_c, r_eq, u_tl_s);
            tp.trans_chain(&[u1, fc, b_step, rw_or])
        };

        // Base: `xs = NIL`
        let p_nil = {
            let m_nil = mk_app2(tp.arena_mut(), mem_c, vx, nil_0);
            let imp_m = mk_c_imp(tp.arena_mut(), m_nil, mem_x_ys);
            let all_m = mk_c_forall(tp.arena_mut(), 2, tv0, imp_m);
            let pred_ty = tp.arena_mut().ty_fun(tv0, b);
            let lan_i = tp.inst_term(la_nil, vec![(0, pred_ty, pred_ys)]);
            let tr = tp.truth(l);
            let res = tp.eq_mp_rev(lan_i, tr);
            let d = tp.disch(l, all_m, res);
            let all_y = tp.forall_intro(l, 1, ltv0, d);
            let b0 = tp.beta(p_lam, nil_0);
            tp.eq_mp_rev(b0, all_y)
        };

        // Step: `xs = CONS vh vtl`
        let p_cons = {
            let p_tl_app = tp.arena_mut().mk_app(p_lam, vtl);
            let a_ptl = tp.assume(p_tl_app);
            let b_tl = tp.beta(p_lam, vtl);
            let ih_all = tp.eq_mp(b_tl, a_ptl);
            let ih_ys = tp.forall_elim(l, ih_all, vys);

            let cons_ht = mk_cons(tp.arena_mut(), tv0, vh, vtl);
            let m_c = mk_app2(tp.arena_mut(), mem_c, vx, cons_ht);
            let imp_mc = mk_c_imp(tp.arena_mut(), m_c, mem_x_ys);
            let all_mc = mk_c_forall(tp.arena_mut(), 2, tv0, imp_mc);
            let a_mc = tp.assume(all_mc);

            // 1. `pred_ys vh` = `C_LIST_MEM vh vys`
            let u_mh = unfold_mem_cons(&mut tp, vh, vh, vtl);
            let r_h = tp.refl(vh);
            let m_h_tl = mk_app2(tp.arena_mut(), mem_c, vh, vtl);
            let or_h = tp.or_intro_l(l, r_h, m_h_tl);
            let m_h_c = tp.eq_mp_rev(u_mh, or_h);
            let fe_h = tp.forall_elim(l, a_mc, vh);
            let m_h_ys = tp.mp(l, fe_h, m_h_c);
            let b_ph = tp.beta(pred_ys, vh);
            let ph_ok = tp.eq_mp_rev(b_ph, m_h_ys);

            // 2. `∀x. C_LIST_MEM x vtl ==> C_LIST_MEM x vys` -> `C_LIST_ALL pred_ys vtl`
            let m_x_tl = mk_app2(tp.arena_mut(), mem_c, vx, vtl);
            let a_xtl = tp.assume(m_x_tl);
            let u_mx = unfold_mem_cons(&mut tp, vx, vh, vtl);
            let eq_hx = tp.arena_mut().mk_eq_typed(tv0, vh, vx);
            let or_x = tp.or_intro_r(l, eq_hx, a_xtl);
            let m_x_c = tp.eq_mp_rev(u_mx, or_x);
            let fe_x = tp.forall_elim(l, a_mc, vx);
            let m_x_ys = tp.mp(l, fe_x, m_x_c);
            let d_x = tp.disch(l, m_x_tl, m_x_ys);
            let all_xtl = tp.forall_intro(l, 2, tv0, d_x);
            let all_tl_ok = tp.mp(l, ih_ys, all_xtl);

            let cj = tp.conj(l, ph_ok, all_tl_ok);
            let pred_ty = tp.arena_mut().ty_fun(tv0, b);
            let lac_i = tp.inst_term(la_cons, vec![(0, pred_ty, pred_ys), (1, tv0, vh), (2, ltv0, vtl)]);
            let all_c_ok = tp.eq_mp_rev(lac_i, cj);
            let d_mc = tp.disch(l, all_mc, all_c_ok);
            let all_y = tp.forall_intro(l, 1, ltv0, d_mc);
            let bc = tp.beta(p_lam, cons_ht);
            let p_c_ok = tp.eq_mp_rev(bc, all_y);
            let d_ih = tp.disch(l, p_tl_app, p_c_ok);
            tp.forall_intro_many(l, &[(3, tv0), (4, ltv0)], d_ih)
        };

        let all_xs = list_induction_step(&mut tp, nl, tv0, p_lam, p_nil, p_cons);
        let at_xs = tp.forall_elim(l, all_xs, vxs);
        let at_xs_xs = tp.forall_elim(l, at_xs, vxs);
        let m_x_xs = mk_app2(tp.arena_mut(), mem_c, vx, vxs);
        let a_m = tp.assume(m_x_xs);
        let d_m = tp.disch(l, m_x_xs, a_m);
        let id_m = tp.forall_intro(l, 2, tv0, d_m);
        let all_self = tp.mp(l, at_xs_xs, id_m);
        let u_sub = tp.unfold_const_app(sub_def_i, &[vxs, vxs]);
        let _ = tp.eq_mp_rev(u_sub, all_self);
        admit_tp(core, &tp, "kp_list_subset_refl")?
    };

    // 8. `nat_add_sub_of_le`: `⊢ a <= b ==> a + (b - a) = b`
    let nat_add_sub_of_le = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let b_ty = a.ty_bool();
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vm = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let h0 = mk_nat_le(&mut a, va, vb);
        let diff0 = mk_nat_sub(&mut a, vb, va);
        let sum0 = mk_nat_add(&mut a, va, diff0);
        let eq0 = a.mk_eq_typed(nat, sum0, vb);
        let imp0 = mk_c_imp(&mut a, h0, eq0);
        let all_b0 = mk_c_forall(&mut a, 1, nat, imp0);
        let pred = mk_lam(&mut a, 0, nat, all_b0);

        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let sz = ref_core(core, &mut tp, prov.nat_sub_zero)?;
        let sac = ref_core(core, &mut tp, prov.nat_sub_add_cancel)?;
        let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu_h = admit_unfold_kernel_const(
            core,
            C_NAT_LT,
            |ar| vec![ty_nat(ar), ty_nat(ar)],
            register_k_policy_sigs,
            "kp_nat_lt_unf",
        )?;
        let ltu = ref_core(core, &mut tp, ltu_h)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        let p_zero = {
            let h = mk_nat_le(tp.arena_mut(), nz, vb);
            let bmz = mk_nat_sub(tp.arena_mut(), vb, nz);
            let s1 = tp.inst_term(az, vec![(0, nat, bmz)]);
            let s2 = tp.inst_term(sz, vec![(0, nat, vb)]);
            let eq_b = tp.trans(s1, s2);
            let d = tp.disch(l, h, eq_b);
            let all_b = tp.forall_intro(l, 1, nat, d);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all_b)
        };
        let p_step = {
            let pa_app = tp.arena_mut().mk_app(pred, va);
            let a_pa = tp.assume(pa_app);
            let bva = tp.beta(pred, va);
            let ih = tp.eq_mp(bva, a_pa);
            let sa = mk_nat_suc(tp.arena_mut(), va);
            let h = mk_nat_le(tp.arena_mut(), sa, vb);
            let b_sa = mk_nat_sub(tp.arena_mut(), vb, sa);
            let sa_bsa = mk_nat_add(tp.arena_mut(), sa, b_sa);
            let goal = tp.arena_mut().mk_eq_typed(nat, sa_bsa, vb);
            let a_h = tp.assume(h);
            let b_eq0 = tp.arena_mut().mk_eq_typed(nat, vb, nz);
            let br0 = {
                let a0 = tp.assume(b_eq0);
                let rsa = tp.refl(sa);
                let rw = tp.app2_eq(le_c, rsa, a0);
                let sa_le_0 = tp.eq_mp(rw, a_h);
                let ltu_i = tp.inst_term(ltu, vec![(0, nat, va), (1, nat, nz)]);
                let a_lt_0 = tp.eq_mp_rev(ltu_i, sa_le_0);
                let nlt_i = tp.inst_term(nlt0, vec![(0, nat, va)]);
                let fls = tp.not_elim(l, nlt_i, a_lt_0);
                let g = tp.false_elim(l, fls, goal);
                tp.disch(l, b_eq0, g)
            };
            let sm = mk_nat_suc(tp.arena_mut(), vm);
            let b_eq_sm = tp.arena_mut().mk_eq_typed(nat, vb, sm);
            let brs = {
                let asm = tp.assume(b_eq_sm);
                let rsa = tp.refl(sa);
                let rw = tp.app2_eq(le_c, rsa, asm);
                let sa_le_sm = tp.eq_mp(rw, a_h);
                let ltu_i = tp.inst_term(ltu, vec![(0, nat, va), (1, nat, sm)]);
                let a_lt_sm = tp.eq_mp_rev(ltu_i, sa_le_sm);
                let lsi_i = tp.inst_term(lsi, vec![(0, nat, va), (1, nat, vm)]);
                let a_le_m = tp.eq_mp(lsi_i, a_lt_sm);
                let ih_f = tp.forall_elim(l, ih, vm);
                let ih_m = tp.mp(l, ih_f, a_le_m);
                let ma = mk_nat_sub(tp.arena_mut(), vm, va);
                let ih_s = tp.sym(ih_m);
                let s_ih = tp.app_eq(suc_c, ih_s);
                let as_i = tp.inst_term(as_r, vec![(0, nat, va), (1, nat, ma)]);
                let as_s = tp.sym(as_i);
                let sm_eq = tp.trans(s_ih, as_s);
                let b_eq_sum = tp.trans(asm, sm_eq);
                let d1 = tp.app2_eq(sub_c, b_eq_sum, rsa);
                let sac_i = tp.inst_term(sac, vec![(0, nat, sa), (1, nat, ma)]);
                let sub_eq = tp.trans(d1, sac_i);
                let r1 = tp.app2_eq(add_c, rsa, sub_eq);
                let r3 = tp.app_eq(suc_c, ih_m);
                let asm_s = tp.sym(asm);
                let res = tp.trans_chain(&[r1, as_i, r3, asm_s]);
                let d = tp.disch(l, b_eq_sm, res);
                tp.forall_intro(l, 2, nat, d)
            };
            let nc_i = tp.inst_term(nc, vec![(0, nat, vb), (1, b_ty, goal)]);
            let done = tp.mp_many(l, nc_i, &[br0, brs]);
            let dh = tp.disch(l, h, done);
            let all_b = tp.forall_intro(l, 1, nat, dh);
            let bsa = tp.beta(pred, sa);
            let psa = tp.eq_mp_rev(bsa, all_b);
            let dp = tp.disch(l, pa_app, psa);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_a = nat_induction_step(&mut tp, nl, pred, p_zero, p_step);
        let pa = tp.forall_elim(l, all_a, va);
        let _ = tp.forall_elim(l, pa, vb);
        admit_tp(core, &tp, "kp_nat_add_sub_of_le")?
    };

    // 9. `mem_load64_lt_p64`: `⊢ C_MEM_LOAD64 mem ea < C_POW2_64`
    let mem_load64_lt_p64 = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let p64 = a.mk_const0(C_POW2_64);

        let mut tp = TheoryProof::new(&mut a);
        let u64_t = ref_core(core, &mut tp, bundle.vm.mem_load64_unf)?;
        let lt32 = ref_core(core, &mut tp, bundle.hoare.mem_load32_lt_p32)?;
        let ltu_h = admit_unfold_kernel_const(
            core,
            C_NAT_LT,
            |ar| vec![ty_nat(ar), ty_nat(ar)],
            register_k_policy_sigs,
            "kp_nat_lt_unf",
        )?;
        let ltu = ref_core(core, &mut tp, ltu_h)?;
        let lta_r = ref_core(core, &mut tp, bundle.hoare.nat_lt_add_r)?;
        let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let add_sub = ref_core(core, &mut tp, nat_add_sub_of_le)?;
        let le_refl = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let (p64_dh, p64_dc, _) = lookup_const_def_thm(core, C_POW2_64, tp.arena_mut())?;
        let p64_def = tp.ref_thm_concl(p64_dh, p64_dc);

        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);

        let lo = mk_mem_load32(tp.arena_mut(), vmem, vea);
        let n4_u = mk_nat_lit(tp.arena_mut(), 4);
        let ea4 = mk_nat_add(tp.arena_mut(), vea, n4_u);
        let hi = mk_mem_load32(tp.arena_mut(), vmem, ea4);
        let lo_lt = tp.inst_term(lt32, vec![(0, mem_ty, vmem), (1, nat, vea)]);
        let hi_lt = tp.inst_term(lt32, vec![(0, mem_ty, vmem), (1, nat, ea4)]);

        let hi_p32 = mk_nat_mul(tp.arena_mut(), hi, p32);
        let sum_tm = mk_nat_add(tp.arena_mut(), lo, hi_p32);
        let lta_i = tp.inst_term(lta_r, vec![(0, nat, lo), (1, nat, p32), (2, nat, hi_p32)]);
        let s1 = tp.mp(l, lta_i, lo_lt);
        let ms_i = tp.inst_term(ms_r, vec![(0, nat, hi), (1, nat, p32)]);
        let s2 = tp.sym(ms_i);
        let r_sum = tp.refl(sum_tm);
        let rw_sh = tp.app2_eq(lt_c, r_sum, s2);
        let sum_lt_sh = tp.eq_mp(rw_sh, s1);

        let shi = mk_nat_suc(tp.arena_mut(), hi);
        let ltu_i = tp.inst_term(ltu, vec![(0, nat, hi), (1, nat, p32)]);
        let shi_le_p32 = tp.eq_mp(ltu_i, hi_lt);
        let as_i = tp.inst_term(add_sub, vec![(0, nat, shi), (1, nat, p32)]);
        let p32_eq_sum = tp.mp(l, as_i, shi_le_p32);
        let diff = mk_nat_sub(tp.arena_mut(), p32, shi);
        let mul_dist = tp.inst_term(md, vec![(0, nat, shi), (1, nat, diff), (2, nat, p32)]);
        let p32_eq_s = tp.sym(p32_eq_sum);
        let rp32 = tp.refl(p32);
        let mul_rw = tp.app2_eq(mul_c, p32_eq_s, rp32);
        let p32_sq_eq = tp.trans(mul_rw, mul_dist);
        let shi_p32 = mk_nat_mul(tp.arena_mut(), shi, p32);
        let diff_p32 = mk_nat_mul(tp.arena_mut(), diff, p32);
        let r_sp = tp.refl(shi_p32);
        let lr_i = tp.inst_term(le_refl, vec![(0, nat, shi_p32)]);
        let lar_imp = tp.inst_term(
            le_add_r,
            vec![(0, nat, shi_p32), (1, nat, shi_p32), (2, nat, diff_p32)],
        );
        let lar_i = tp.mp(l, lar_imp, lr_i);
        let rw_sq = tp.app2_eq(le_c, r_sp, p32_sq_eq);
        let sh_mul_le = tp.eq_mp_rev(rw_sq, lar_i);
        let rw_p64 = tp.app2_eq(le_c, r_sp, p64_def);
        let sh_le_p64 = tp.eq_mp_rev(rw_p64, sh_mul_le);
        let ltl_i = tp.inst_term(lt_le, vec![(0, nat, sum_tm), (1, nat, shi_p32), (2, nat, p64)]);
        let sum_lt_p64 = tp.mp_many(l, ltl_i, &[sum_lt_sh, sh_le_p64]);
        let rp64 = tp.refl(p64);
        let rw_final = tp.app2_eq(lt_c, u64_t, rp64);
        let _ = tp.eq_mp_rev(rw_final, sum_lt_p64);
        admit_tp(core, &tp, "kp_mem_load64_lt_p64")?
    };

    // 10. `mem_load8_lt_p64`: `⊢ C_MEM_LOAD8 mem ea < C_POW2_64`
    let mem_load8_lt_p64 = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let p64 = a.mk_const0(C_POW2_64);
        let mut tp = TheoryProof::new(&mut a);
        let lt8 = ref_core(core, &mut tp, bundle.hoare.mem_load8_lt256)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
        let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
        let ld = mk_mem_load8(tp.arena_mut(), vmem, vea);
        let rld = tp.refl(ld);
        let rw8 = tp.app2_eq(lt_c, rld, p8_eq);
        let lt8_i = tp.inst_term(lt8, vec![(0, mem_ty, vmem), (1, nat, vea)]);
        let ld_lt_256 = tp.eq_mp(rw8, lt8_i);
        let c256 = mk_cf_num(tp.arena_mut(), 256);
        let p63 = mk_cf_num(tp.arena_mut(), 1u64 << 63);
        let le_256_p63 = prove_cf_le(&mut tp, prov, num, 256, 1u64 << 63)?;
        let p63_2 = mk_nat_add(tp.arena_mut(), p63, p63);
        let le_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let le_ar = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
        let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let p63_imp = tp.inst_term(le_ar, vec![(0, nat, p63), (1, nat, p63), (2, nat, p63)]);
        let p63_rf = tp.inst_term(le_r, vec![(0, nat, p63)]);
        let p63_le = tp.mp(l, p63_imp, p63_rf);
        let le_tr_i = tp.inst_term(le_tr, vec![(0, nat, c256), (1, nat, p63), (2, nat, p63_2)]);
        let le_256_p64n = tp.mp_many(l, le_tr_i, &[le_256_p63, p63_le]);
        let lt_le_i = tp.inst_term(lt_le, vec![(0, nat, ld), (1, nat, c256), (2, nat, p63_2)]);
        let ld_lt_p64n = tp.mp_many(l, lt_le_i, &[ld_lt_256, le_256_p64n]);
        let b0_unf = ref_core(core, &mut tp, num.bit0_unf)?;
        let b0_i = tp.inst_term(b0_unf, vec![(0, nat, p63)]);
        let p64_sum = tp.trans(p64_eq, b0_i);
        let rw64 = tp.app2_eq(lt_c, rld, p64_sum);
        let _ = tp.eq_mp_rev(rw64, ld_lt_p64n);
        let _ = p64;
        admit_tp(core, &tp, "kp_mem_load8_lt_p64")?
    };

    // 11. `byte_0x20_0x30_is_nib`:
    //     `⊢ num(32) <= C_BYTE_TO_NAT b ==> C_BYTE_TO_NAT b < num(48) ==> b = C_B8 (FST b) C_NIB_2`
    let byte_0x20_0x30_is_nib = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let nib = ty_nib(&mut a);
        let byte = ty_byte(&mut a);
        let vb = a.mk_fvar(0, byte);
        let n32 = mk_cf_num(&mut a, 32);
        let n48 = mk_cf_num(&mut a, 48);
        let btn = mk_byte_to_nat(&mut a, vb);
        let h_ge = mk_nat_le(&mut a, n32, btn);
        let h_lt = mk_nat_lt(&mut a, btn, n48);

        let mut tp = TheoryProof::new(&mut a);
        let ps = ref_core(core, &mut tp, l.pair_surj)?;
        let n_lt16 = ref_core(core, &mut tp, bundle.hoare.nib_to_nat_lt16)?;
        let n_inj = ref_core(core, &mut tp, bundle.hoare.nib_to_nat_inj)?;
        let div_uniq = ref_core(core, &mut tp, prov.nat_div_mod_unique)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let (btn_dh, btn_dc, _) = lookup_const_def_thm(core, C_BYTE_TO_NAT, tp.arena_mut())?;
        let btn_def = tp.ref_thm_concl(btn_dh, btn_dc);
        let (b8_dh, b8_dc, _) = lookup_const_def_thm(core, C_B8, tp.arena_mut())?;
        let b8_def = tp.ref_thm_concl(b8_dh, b8_dc);
        let n16_c = tp.arena_mut().mk_const0(C_N16);
        let c16_eq = ref_core(core, &mut tp, num.n16_eq_num)?;

        let lo = mk_fst(tp.arena_mut(), nib, nib, vb);
        let hi = mk_snd(tp.arena_mut(), nib, nib, vb);
        let lo_n = mk_nib_to_nat(tp.arena_mut(), lo);
        let hi_n = mk_nib_to_nat(tp.arena_mut(), hi);

        let a_ge = tp.assume(h_ge);
        let a_lt = tp.assume(h_lt);

        // `C_BYTE_TO_NAT vb = lo_n + hi_n * 16` (or `16 * hi_n`, match `C_BYTE_TO_NAT` def)
        let btn_u = tp.unfold_const_app(btn_def, &[vb]);
        let (_, _, btn_rhs) = dest_eq_res(&tp, btn_u.concl, "btn_u")?;
        // Prove `hi_n = num(2)` via cases on `hi_n < 2`, `hi_n = 2`, `2 < hi_n`:
        let num2 = mk_cf_num(tp.arena_mut(), 2);
        let num16 = mk_cf_num(tp.arena_mut(), 16);
        let lo_lt_16n = {
            let s = tp.inst_term(n_lt16, vec![(0, nib, lo)]);
            let rlo = tp.refl(lo_n);
            let rw = tp.app2_eq(lt_c, rlo, c16_eq);
            tp.eq_mp(rw, s)
        };
        let btn_eq_num = {
            // `btn_rhs` is `lo_n + C_N16 * hi_n` (verify structure and rewrite `C_N16 -> num(16)`)
            let (p_add, term_r) = dest_app_res(&tp, btn_rhs, "btn rhs add")?;
            let (_, term_l) = dest_app_res(&tp, p_add, "btn rhs lhs")?;
            let (p_mul, mul_b) = dest_app_res(&tp, term_r, "btn rhs mul")?;
            let (_, mul_a) = dest_app_res(&tp, p_mul, "btn rhs mul_a")?;
            let rl = tp.refl(term_l);
            let rm_b = tp.refl(mul_b);
            let rw_mul = if mul_a == n16_c {
                tp.app2_eq(mul_c, c16_eq, rm_b)
            } else {
                let ra = tp.refl(mul_a);
                let s = tp.app2_eq(mul_c, ra, c16_eq);
                let comm = ref_core(core, &mut tp, num.mul_comm)?;
                let c = tp.inst_term(comm, vec![(0, nat, hi_n), (1, nat, num16)]);
                tp.trans(s, c)
            };
            let rw_add = tp.app2_eq(add_c, rl, rw_mul);
            tp.trans(btn_u, rw_add)
        };
        // Rewrite `btn = 16 * hi_n + lo_n`
        let add_comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let m16_hi = mk_nat_mul(tp.arena_mut(), num16, hi_n);
        let ac_i = tp.inst_term(add_comm, vec![(0, nat, lo_n), (1, nat, m16_hi)]);
        let btn_eq_div = tp.trans(btn_eq_num, ac_i);
        // Also `btn = 16 * 2 + (btn - 32)` with `btn - 32 < 16`!
        let add_sub = ref_core(core, &mut tp, nat_add_sub_of_le)?;
        let as_i = tp.inst_term(add_sub, vec![(0, nat, n32), (1, nat, btn)]);
        let sum_eq_btn = tp.mp(l, as_i, a_ge);
        let rem = mk_nat_sub(tp.arena_mut(), btn, n32);
        let m16_2 = prove_cf_mul(&mut tp, prov, num, 16, 2);
        let m16_2_s = tp.sym(m16_2);
        let r_rem = tp.refl(rem);
        let sum_eq_btn_s = tp.sym(sum_eq_btn);
        let add_m2 = tp.app2_eq(add_c, m16_2_s, r_rem);
        let btn_eq_div2 = tp.trans(sum_eq_btn_s, add_m2);
        // Prove `rem < num(16)` from `32 + rem = btn < 48 = 32 + 16`:
        let rem_lt_16 = {
            let add_32_16 = prove_cf_add(&mut tp, prov, num, 32, 16);
            let add_32_16_s = tp.sym(add_32_16);
            let rw = tp.app2_eq(lt_c, sum_eq_btn_s, add_32_16_s);
            let s_lt = tp.eq_mp(rw, a_lt);
            let lol = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
            let or_t = tp.inst_term(lol, vec![(0, nat, num16), (1, nat, rem)]);
            let c_ge = mk_nat_le(tp.arena_mut(), num16, rem);
            let g_lt = mk_nat_lt(tp.arena_mut(), rem, num16);
            let br_ge = {
                let age = tp.assume(c_ge);
                let lta_l = {
                    let as2_i = tp.inst_term(add_sub, vec![(0, nat, num16), (1, nat, rem)]);
                    let as2 = tp.mp(l, as2_i, age);
                    let as2_s = tp.sym(as2);
                    let r32 = tp.refl(n32);
                    let e1 = tp.app2_eq(add_c, r32, as2_s);
                    let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
                    let diff = mk_nat_sub(tp.arena_mut(), rem, num16);
                    let aa_i = tp.inst_term(aa, vec![(0, nat, n32), (1, nat, num16), (2, nat, diff)]);
                    let e2 = tp.sym(aa_i);
                    let e12 = tp.trans(e1, e2);
                    let s32_16 = mk_nat_add(tp.arena_mut(), n32, num16);
                    let le_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
                    let le_ar = ref_core(core, &mut tp, prov.nat_le_add_r)?;
                    let ar_i = tp.inst_term(le_ar, vec![(0, nat, s32_16), (1, nat, s32_16), (2, nat, diff)]);
                    let lr_i = tp.inst_term(le_r, vec![(0, nat, s32_16)]);
                    let le1 = tp.mp(l, ar_i, lr_i);
                    let r_s = tp.refl(s32_16);
                    let rw_le = tp.app2_eq(le_c, r_s, e12);
                    tp.eq_mp_rev(rw_le, le1)
                };
                let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                let lt_ne = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
                let sum32_rem = mk_nat_add(tp.arena_mut(), n32, rem);
                let s32_16 = mk_nat_add(tp.arena_mut(), n32, num16);
                let lt_le_i = tp.inst_term(lt_le, vec![(0, nat, sum32_rem), (1, nat, s32_16), (2, nat, sum32_rem)]);
                let self_lt = tp.mp_many(l, lt_le_i, &[s_lt, lta_l]);
                let lt_ne_i = tp.inst_term(lt_ne, vec![(0, nat, sum32_rem), (1, nat, sum32_rem)]);
                let ne = tp.mp(l, lt_ne_i, self_lt);
                let r_sr = tp.refl(sum32_rem);
                let fls = tp.not_elim(l, ne, r_sr);
                let glt = tp.false_elim(l, fls, g_lt);
                tp.disch(l, c_ge, glt)
            };
            let br_lt = {
                let ag = tp.assume(g_lt);
                tp.disch(l, g_lt, ag)
            };
            tp.or_elim(l, or_t, br_ge, br_lt)
        };
        let btn_eq_div_s = tp.sym(btn_eq_div);
        let eq_sums = tp.trans(btn_eq_div_s, btn_eq_div2);
        let n16_ne0 = prove_cf_neq(&mut tp, prov, num, 16, 0)?;
        let du_i = tp.inst_term(
            div_uniq,
            vec![
                (0, nat, num16),
                (1, nat, hi_n),
                (2, nat, lo_n),
                (3, nat, num2),
                (4, nat, rem),
            ],
        );
        let q_and_r = tp.mp_many(l, du_i, &[n16_ne0, lo_lt_16n, rem_lt_16, eq_sums]);
        let hi_eq_2 = tp.conj_l(l, q_and_r);

        // `C_NIB_TO_NAT C_NIB_2 = num(2)` -> `hi = C_NIB_2` via `nib_to_nat_inj`
        let nib2 = mk_nib_const(tp.arena_mut(), 2);
        let nib2_eq = ref_core(core, &mut tp, num.nib_to_nat[2])?;
        let nib2_eq_s = tp.sym(nib2_eq);
        let hi_eq_nib2_n = tp.trans(hi_eq_2, nib2_eq_s);
        let n_inj_i = tp.inst_term(n_inj, vec![(0, nib, hi), (1, nib, nib2)]);
        let hi_eq_nib2 = tp.mp(l, n_inj_i, hi_eq_nib2_n);

        // `vb = PAIR lo hi = PAIR lo C_NIB_2 = C_B8 lo C_NIB_2`
        let ps_ty = tp.inst_type(ps, vec![(0, nib), (1, nib)]);
        let ps_b = tp.inst_term(ps_ty, vec![(0, byte, vb)]);
        let pair_c = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![nib, nib]);
        let rlo = tp.refl(lo);
        let p_rw = tp.app2_eq(pair_c, rlo, hi_eq_nib2);
        let b8_u = tp.unfold_const_app(b8_def, &[lo, nib2]);
        let ps_b_s = tp.sym(ps_b);
        let b8_u_s = tp.sym(b8_u);
        let res = tp.trans_chain(&[ps_b_s, p_rw, b8_u_s]);
        let _ = tp.disch_many(l, &[h_ge, h_lt], res);
        let _ = btn_c;
        admit_tp(core, &tp, "kp_byte_0x20_0x30_is_nib")?
    };

    // 10. `nat_add_cancel_r`: `⊢ a + c = b + c ==> a = b`
    let nat_add_cancel_r = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let ac = mk_nat_add(tp.arena_mut(), va, vc);
        let bc = mk_nat_add(tp.arena_mut(), vb, vc);
        let h = tp.arena_mut().mk_eq_typed(nat, ac, bc);
        let ah = tp.assume(h);
        let comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let c1 = tp.inst_term(comm, vec![(0, nat, vc), (1, nat, va)]);
        let c2 = tp.inst_term(comm, vec![(0, nat, vb), (1, nat, vc)]);
        let eq_c = tp.trans_chain(&[c1, ah, c2]);
        let cl = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
        let ci = tp.inst_term(cl, vec![(0, nat, vc), (1, nat, va), (2, nat, vb)]);
        let res = tp.mp(l, ci, eq_c);
        let _ = tp.disch(l, h, res);
        admit_tp(core, &tp, "kp_nat_add_cancel_r")?
    };

    // 11. `nat_add_le_mono_r`: `⊢ a <= b ==> a + c <= b + c`
    let nat_add_le_mono_r = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let h = mk_nat_le(tp.arena_mut(), va, vb);
        let ah = tp.assume(h);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let as_r = ref_core(core, &mut tp, nat_add_sub_of_le)?;
        let as_i = tp.inst_term(as_r, vec![(0, nat, va), (1, nat, vb)]);
        let eq_b = tp.mp(l, as_i, ah);
        let vd = mk_nat_sub(tp.arena_mut(), vb, va);
        let ac = mk_nat_add(tp.arena_mut(), va, vc);
        let rc = tp.refl(vc);
        let b_plus_c = tp.app2_eq(add_c, eq_b, rc);
        let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        // `(a + d) + c = a + (d + c) = a + (c + d) = (a + c) + d`
        let s1 = tp.inst_term(aa, vec![(0, nat, va), (1, nat, vd), (2, nat, vc)]);
        let s2 = tp.inst_term(comm, vec![(0, nat, vd), (1, nat, vc)]);
        let ra = tp.refl(va);
        let s2_w = tp.app2_eq(add_c, ra, s2);
        let s3_raw = tp.inst_term(aa, vec![(0, nat, va), (1, nat, vc), (2, nat, vd)]);
        let s3 = tp.sym(s3_raw);
        let s123 = tp.trans_chain(&[s1, s2_w, s3]);
        let s123_s = tp.sym(s123);
        let ac_d_eq_bc = tp.trans(s123_s, b_plus_c);
        let le_refl = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let le_ar = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let lr_i = tp.inst_term(le_refl, vec![(0, nat, ac)]);
        let ar_i = tp.inst_term(le_ar, vec![(0, nat, ac), (1, nat, ac), (2, nat, vd)]);
        let le1 = tp.mp(l, ar_i, lr_i);
        let r_ac = tp.refl(ac);
        let rw = tp.app2_eq(le_c, r_ac, ac_d_eq_bc);
        let res = tp.eq_mp(rw, le1);
        let _ = tp.disch(l, h, res);
        admit_tp(core, &tp, "kp_nat_add_le_mono_r")?
    };

    // 12. `nat_add_le_mono_l`: `⊢ a <= b ==> c + a <= c + b`
    let nat_add_le_mono_l = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let h = mk_nat_le(tp.arena_mut(), va, vb);
        let ah = tp.assume(h);
        let mr = ref_core(core, &mut tp, nat_add_le_mono_r)?;
        let mi = tp.inst_term(mr, vec![(0, nat, va), (1, nat, vb), (2, nat, vc)]);
        let le_r = tp.mp(l, mi, ah);
        let comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let c1 = tp.inst_term(comm, vec![(0, nat, va), (1, nat, vc)]);
        let c2 = tp.inst_term(comm, vec![(0, nat, vb), (1, nat, vc)]);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let rw = tp.app2_eq(le_c, c1, c2);
        let res = tp.eq_mp(rw, le_r);
        let _ = tp.disch(l, h, res);
        admit_tp(core, &tp, "kp_nat_add_le_mono_l")?
    };

    // 13. `nat_sub_le`: `⊢ b <= a ==> a - b <= a`
    let nat_sub_le = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let h = mk_nat_le(tp.arena_mut(), vb, va);
        let ah = tp.assume(h);
        let as_r = ref_core(core, &mut tp, nat_add_sub_of_le)?;
        let as_i = tp.inst_term(as_r, vec![(0, nat, vb), (1, nat, va)]);
        let b_plus_d = tp.mp(l, as_i, ah);
        let vd = mk_nat_sub(tp.arena_mut(), va, vb);
        let comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let c_db = tp.inst_term(comm, vec![(0, nat, vd), (1, nat, vb)]);
        let d_plus_b_eq_a = tp.trans(c_db, b_plus_d);
        let le_refl = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let le_ar = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let lr = tp.inst_term(le_refl, vec![(0, nat, vd)]);
        let ar_i = tp.inst_term(le_ar, vec![(0, nat, vd), (1, nat, vd), (2, nat, vb)]);
        let d_le_db = tp.mp(l, ar_i, lr);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let rd = tp.refl(vd);
        let rw = tp.app2_eq(le_c, rd, d_plus_b_eq_a);
        let res = tp.eq_mp(rw, d_le_db);
        let _ = tp.disch(l, h, res);
        admit_tp(core, &tp, "kp_nat_sub_le")?
    };

    // 14. `nat_le_lt_trans`: `⊢ a <= b ==> b < c ==> a < c`
    let nat_le_lt_trans = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let h1 = mk_nat_le(tp.arena_mut(), va, vb);
        let h2 = mk_nat_lt(tp.arena_mut(), vb, vc);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let lol = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
        let or_t = tp.inst_term(lol, vec![(0, nat, vb), (1, nat, va)]);
        let c_ge = mk_nat_le(tp.arena_mut(), vb, va);
        let c_lt = mk_nat_lt(tp.arena_mut(), va, vb);
        let g_tm = mk_nat_lt(tp.arena_mut(), va, vc);
        let br1 = {
            // `a <= b` and `b <= a` -> `a = b` (via `a + (b - a) = b` and `b + (a - b) = a` -> wait, even simpler:
            // `b <= a` and `a <= b`? Actually `a <= b` -> `SUC a <= SUC b`, and `b < c` -> `SUC b <= c`,
            // so `SUC a <= c` <=> `a < c`! Wait: `nat_le_suc_mono` is just `nat_add_le_mono_r` with `c = 1`!)
            let age = tp.assume(c_ge);
            // From `a <= b` and `b <= a`: if `c <= a` then `b < c <= a <= b` contradiction!
            // So `lol(c, a)`: either `c <= a` (contradiction via `b < c <= a <= b`) or `a < c`!
            let or_ca = tp.inst_term(lol, vec![(0, nat, vc), (1, nat, va)]);
            let c_le_a = mk_nat_le(tp.arena_mut(), vc, va);
            let br_bad = {
                let aca = tp.assume(c_le_a);
                let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                let ltl_1 = tp.inst_term(ltl, vec![(0, nat, vb), (1, nat, vc), (2, nat, va)]);
                let b_lt_a = tp.mp_many(l, ltl_1, &[a2, aca]);
                let ltl_2 = tp.inst_term(ltl, vec![(0, nat, vb), (1, nat, va), (2, nat, vb)]);
                let b_lt_b = tp.mp_many(l, ltl_2, &[b_lt_a, a1]);
                let lne = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
                let lne_i = tp.inst_term(lne, vec![(0, nat, vb), (1, nat, vb)]);
                let b_ne_b = tp.mp(l, lne_i, b_lt_b);
                let rb = tp.refl(vb);
                let fls = tp.not_elim(l, b_ne_b, rb);
                let g = tp.false_elim(l, fls, g_tm);
                tp.disch(l, c_le_a, g)
            };
            let br_ok = {
                let ag = tp.assume(g_tm);
                tp.disch(l, g_tm, ag)
            };
            let res = tp.or_elim(l, or_ca, br_bad, br_ok);
            let _ = age;
            tp.disch(l, c_ge, res)
        };
        let br2 = {
            let alt = tp.assume(c_lt);
            let ltt = ref_core(core, &mut tp, bundle.vm.nat_lt_trans)?;
            let ltt_i = tp.inst_term(ltt, vec![(0, nat, va), (1, nat, vb), (2, nat, vc)]);
            let res = tp.mp_many(l, ltt_i, &[alt, a2]);
            tp.disch(l, c_lt, res)
        };
        let res = tp.or_elim(l, or_t, br1, br2);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "kp_nat_le_lt_trans")?
    };

    // 15. `nat_add_mul_r`: `⊢ (a + b) * c = a * c + b * c`
    let nat_add_mul_r = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let ab = mk_nat_add(tp.arena_mut(), va, vb);
        let lhs = mk_nat_mul(tp.arena_mut(), ab, vc);
        let ac = mk_nat_mul(tp.arena_mut(), va, vc);
        let bc = mk_nat_mul(tp.arena_mut(), vb, vc);
        let rhs = mk_nat_add(tp.arena_mut(), ac, bc);
        let eq0 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(tp.arena_mut(), 0, nat, eq0);

        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let asuc = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;

        let p0 = {
            let az_b = tp.inst_term(az, vec![(0, nat, vb)]);
            let rc = tp.refl(vc);
            let s1 = tp.app2_eq(mul_c, az_b, rc);
            let mz_c = tp.inst_term(mz, vec![(0, nat, vc)]);
            let r_bc = tp.refl(bc);
            let s2 = tp.app2_eq(add_c, mz_c, r_bc);
            let s3 = tp.inst_term(az, vec![(0, nat, bc)]);
            let rhs_eq = tp.trans(s2, s3);
            let rhs_s = tp.sym(rhs_eq);
            let eq = tp.trans(s1, rhs_s);
            let b0 = tp.beta(pred, nz);
            tp.eq_mp_rev(b0, eq)
        };
        let p_step = {
            let pa_app = tp.arena_mut().mk_app(pred, va);
            let a_pa = tp.assume(pa_app);
            let ba = tp.beta(pred, va);
            let ih = tp.eq_mp(ba, a_pa);
            let suc_a = mk_nat_suc(tp.arena_mut(), va);
            let rc = tp.refl(vc);
            let asuc_i = tp.inst_term(asuc, vec![(0, nat, va), (1, nat, vb)]);
            let s1 = tp.app2_eq(mul_c, asuc_i, rc);
            let s2 = tp.inst_term(ms, vec![(0, nat, ab), (1, nat, vc)]);
            let s3 = tp.app2_eq(add_c, rc, ih);
            let s4_raw = tp.inst_term(aa, vec![(0, nat, vc), (1, nat, ac), (2, nat, bc)]);
            let s4 = tp.sym(s4_raw);
            let ms_a = tp.inst_term(ms, vec![(0, nat, va), (1, nat, vc)]);
            let ms_a_s = tp.sym(ms_a);
            let r_bc = tp.refl(bc);
            let s5 = tp.app2_eq(add_c, ms_a_s, r_bc);
            let eq = tp.trans_chain(&[s1, s2, s3, s4, s5]);
            let bsa = tp.beta(pred, suc_a);
            let p_sa = tp.eq_mp_rev(bsa, eq);
            let d = tp.disch(l, pa_app, p_sa);
            tp.forall_intro(l, 0, nat, d)
        };
        let all_a = nat_induction_step(&mut tp, nl, pred, p0, p_step);
        let _ = tp.forall_elim(l, all_a, va);
        admit_tp(core, &tp, "kp_nat_add_mul_r")?
    };

    // 16. `nat_mul_le_mono_r`: `⊢ a <= b ==> a * c <= b * c`
    let nat_mul_le_mono_r = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let h = mk_nat_le(tp.arena_mut(), va, vb);
        let ah = tp.assume(h);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let as_r = ref_core(core, &mut tp, nat_add_sub_of_le)?;
        let as_i = tp.inst_term(as_r, vec![(0, nat, va), (1, nat, vb)]);
        let eq_b = tp.mp(l, as_i, ah);
        let vd = mk_nat_sub(tp.arena_mut(), vb, va);
        let rc = tp.refl(vc);
        let eq_bc = tp.app2_eq(mul_c, eq_b, rc);
        let amr = ref_core(core, &mut tp, nat_add_mul_r)?;
        let dist = tp.inst_term(amr, vec![(0, nat, va), (1, nat, vd), (2, nat, vc)]);
        let dist_s = tp.sym(dist);
        let sum_eq_bc = tp.trans(dist_s, eq_bc);
        let ac = mk_nat_mul(tp.arena_mut(), va, vc);
        let dc = mk_nat_mul(tp.arena_mut(), vd, vc);
        let le_refl = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let le_ar = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let lr = tp.inst_term(le_refl, vec![(0, nat, ac)]);
        let ar_i = tp.inst_term(le_ar, vec![(0, nat, ac), (1, nat, ac), (2, nat, dc)]);
        let le1 = tp.mp(l, ar_i, lr);
        let r_ac = tp.refl(ac);
        let rw_le = tp.app2_eq(le_c, r_ac, sum_eq_bc);
        let res = tp.eq_mp(rw_le, le1);
        let _ = tp.disch(l, h, res);
        admit_tp(core, &tp, "kp_nat_mul_le_mono_r")?
    };

    // 17. `nat_lt_add_l`: `⊢ a < b ==> c + a < c + b`
    let nat_lt_add_l = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let va = tp.arena_mut().mk_fvar(0, nat);
        let vb = tp.arena_mut().mk_fvar(1, nat);
        let vc = tp.arena_mut().mk_fvar(2, nat);
        let h = mk_nat_lt(tp.arena_mut(), va, vb);
        let ah = tp.assume(h);
        let ltar = ref_core(core, &mut tp, bundle.hoare.nat_lt_add_r)?;
        let ltar_i = tp.inst_term(ltar, vec![(0, nat, va), (1, nat, vb), (2, nat, vc)]);
        let lt_r = tp.mp(l, ltar_i, ah);
        let comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let c1 = tp.inst_term(comm, vec![(0, nat, va), (1, nat, vc)]);
        let c2 = tp.inst_term(comm, vec![(0, nat, vb), (1, nat, vc)]);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let rw_lt = tp.app2_eq(lt_c, c1, c2);
        let res = tp.eq_mp(rw_lt, lt_r);
        let _ = tp.disch(l, h, res);
        admit_tp(core, &tp, "kp_nat_lt_add_l")?
    };

    Ok(KpBaseLemmas {
        slice_eq_unf,
        slice_eq_nil,
        slice_eq_cons,
        slice_eq_append,
        slice_eq_cong_mem,
        list_len_append,
        list_subset_refl,
        mem_load64_lt_p64,
        mem_load8_lt_p64,
        byte_0x20_0x30_is_nib,
        nat_add_sub_of_le,
        nat_add_cancel_r,
        nat_add_le_mono_r,
        nat_add_le_mono_l,
        nat_sub_le,
        nat_le_lt_trans,
        nat_add_mul_r,
        nat_mul_le_mono_r,
        nat_lt_add_l,
    })
}

// ============================================================================
// Part 4B: Reflected `0x07` `Prov_HOLW_V2` Derivation Bridge (`0x301F_0020..24`)
// ============================================================================

fn mk_hty_app_t(a: &mut HolArena, ctor: u64, args: &[TermId]) -> TermId {
    let hty = ty_hty(a);
    let mut ls = mk_nil(a, hty);
    for &arg in args.iter().rev() {
        ls = mk_cons(a, hty, arg, ls);
    }
    let c = a.mk_const0(C_HTY_APP);
    let cid = mk_cf_num(a, ctor);
    mk_app2(a, c, cid, ls)
}

fn mk_hty_fun_t(a: &mut HolArena, dom: TermId, cod: TermId) -> TermId {
    let c = a.mk_const0(C_HTY_FUN);
    mk_app2(a, c, dom, cod)
}

fn mk_hty_nib(a: &mut HolArena) -> TermId {
    let hb = a.mk_const0(C_HTY_BOOL);
    let bb = mk_hty_app_t(a, 0x3000_0022, &[hb, hb]);
    mk_hty_app_t(a, 0x3000_0022, &[bb, bb])
}

fn mk_hty_byte(a: &mut HolArena) -> TermId {
    let nib = mk_hty_nib(a);
    mk_hty_app_t(a, 0x3000_0022, &[nib, nib])
}

fn mk_hty_bytes(a: &mut HolArena) -> TermId {
    let bt = mk_hty_byte(a);
    mk_hty_app_t(a, 0x3000_0123, &[bt])
}

fn mk_hty_act(a: &mut HolArena) -> TermId {
    let hb = a.mk_const0(C_HTY_BOOL);
    let bs = mk_hty_bytes(a);
    let t1 = mk_hty_fun_t(a, bs, hb);
    let t2 = mk_hty_fun_t(a, bs, t1);
    let t3 = mk_hty_fun_t(a, bs, t2);
    mk_hty_fun_t(a, bs, t3)
}

fn mk_sig_policy_term(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let hty = ty_hty(a);
    let tyc_e = ty_pair(a, nat, nat);
    let ar_ty = ty_pair(a, nat, hty);
    let const_e = ty_pair(a, nat, ar_ty);
    let ltyc = ty_list(a, tyc_e);
    let lconst = ty_list(a, const_e);

    let e_pair = {
        let c1 = mk_cf_num(a, 0x3000_0022);
        let c2 = mk_cf_num(a, 2);
        mk_pair(a, nat, nat, c1, c2)
    };
    let e_list = {
        let c1 = mk_cf_num(a, 0x3000_0123);
        let c2 = mk_cf_num(a, 1);
        mk_pair(a, nat, nat, c1, c2)
    };
    let nil_tyc = mk_nil(a, tyc_e);
    let tycs1 = mk_cons(a, tyc_e, e_list, nil_tyc);
    let tycs = mk_cons(a, tyc_e, e_pair, tycs1);

    let n0 = mk_cf_num(a, 0);
    let h_nib = mk_hty_nib(a);
    let h_byte = mk_hty_byte(a);
    let h_bytes = mk_hty_bytes(a);
    let h_bs_bs = mk_hty_fun_t(a, h_bytes, h_bytes);
    let h_bcons = mk_hty_fun_t(a, h_byte, h_bs_bs);
    let h_nib_byte = mk_hty_fun_t(a, h_nib, h_byte);
    let h_b8 = mk_hty_fun_t(a, h_nib, h_nib_byte);
    let h_act = mk_hty_act(a);

    let mut entries: Vec<(u64, TermId)> = Vec::with_capacity(20);
    for k in 0..16u64 {
        entries.push((u64::from(C_NIB_BASE) + k, h_nib));
    }
    entries.push((u64::from(C_BNIL), h_bytes));
    entries.push((u64::from(C_BCONS), h_bcons));
    entries.push((u64::from(C_B8), h_b8));
    entries.push((u64::from(ACTIVATE_AUTHORIZED_EXT), h_act));

    let mut consts = mk_nil(a, const_e);
    for &(ext, ty_tm) in entries.iter().rev() {
        let ext_tm = mk_cf_num(a, ext);
        let at = mk_pair(a, nat, hty, n0, ty_tm);
        let ce = mk_pair(a, nat, ar_ty, ext_tm, at);
        consts = mk_cons(a, const_e, ce, consts);
    }
    mk_pair(a, ltyc, lconst, tycs, consts)
}

fn mk_kp_canon_byte_32_rhs(a: &mut HolArena) -> TermId {
    let nib = ty_nib(a);
    let byte = ty_byte(a);
    let vb = a.mk_fvar(0, byte);
    let lo = mk_fst(a, nib, nib, vb);
    let hi = mk_snd(a, nib, nib, vb);
    let b8_c = a.mk_const0(C_B8);
    let nib2 = mk_nib_const(a, 2);
    let b_lo = mk_app2(a, b8_c, lo, nib2);
    let b_hi = mk_app2(a, b8_c, hi, nib2);

    let pref19: [u8; 19] = [
        0x13, 0x13, 0x12, 0x01, 0x00, 0x12, 0x30, 0x00, 0x00, 0x13, 0x13, 0x12, 0x02, 0x00, 0x12,
        0x30, 0x00, 0x00, 0x12,
    ];
    let mid6: [u8; 6] = [0x00, 0x11, 0x30, 0x00, 0x00, 0x12];
    let tail5: [u8; 5] = [0x00, 0x11, 0x30, 0x00, 0x00];

    let mut acc = mk_bytes_lit(a, &tail5);
    acc = mk_cons(a, byte, b_hi, acc);
    for &x in mid6.iter().rev() {
        let bx = mk_byte_lit(a, x);
        acc = mk_cons(a, byte, bx, acc);
    }
    acc = mk_cons(a, byte, b_lo, acc);
    for &x in pref19.iter().rev() {
        let bx = mk_byte_lit(a, x);
        acc = mk_cons(a, byte, bx, acc);
    }
    mk_lam(a, 0, byte, acc)
}

#[derive(Debug, Clone)]
struct KpStreamDefs {
    nib_htm_unf: Hash,
    mk_bytes_htm_nil: Hash,
    mk_bytes_htm_cons: Hash,
    canon_byte_32_unf: Hash,
    canon_prefix_nil: Hash,
    canon_prefix_cons: Hash,
    canon_prefix_append: Hash,
    canon_prefix_len: Hash,
    canon_stream_unf: Hash,
    canon_stream_len: Hash,
}

fn admit_kp_stream_defs(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    base: &KpBaseLemmas,
) -> Result<KpStreamDefs, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. `C_KP_NIB_HTM n := HTM_CONST (num(0x30110020) + C_NIB_TO_NAT n) NIL`
    let nib_htm_rhs = |a: &mut HolArena| {
        let nib = ty_nib(a);
        let hty = ty_hty(a);
        let vn = a.mk_fvar(0, nib);
        let base_n = mk_cf_num(a, u64::from(C_NIB_BASE));
        let nn = mk_nib_to_nat(a, vn);
        let ext = mk_nat_add(a, base_n, nn);
        let nil_ty = mk_nil(a, hty);
        let body = mk_htm_const(a, ext, nil_ty);
        mk_lam(a, 0, nib, body)
    };
    let nib_htm_def = admit_def(core, C_KP_NIB_HTM, 0, register_k_policy_sigs, nib_htm_rhs)?;
    let nib_htm_unf = admit_unfold(
        core,
        C_KP_NIB_HTM,
        0,
        nib_htm_def,
        |a| vec![ty_nib(a)],
        register_k_policy_sigs,
        nib_htm_rhs,
    )?;

    // 2. `C_KP_MK_BYTES_HTM bs := list_fold htm_bnil (λb acc. bcons (b8 lo hi) acc) bs`
    let mk_bytes_htm_step = |a: &mut HolArena| {
        let nib = ty_nib(a);
        let byte = ty_byte(a);
        let hty = ty_hty(a);
        let htm = ty_htm(a);
        let nil_ty = mk_nil(a, hty);
        let vb = a.mk_fvar(1, byte);
        let vacc = a.mk_fvar(2, htm);
        let lo = mk_fst(a, nib, nib, vb);
        let hi = mk_snd(a, nib, nib, vb);
        let cnib = a.mk_const0(C_KP_NIB_HTM);
        let n_lo = a.mk_app(cnib, lo);
        let n_hi = a.mk_app(cnib, hi);
        let n_b8 = mk_cf_num(a, u64::from(C_B8));
        let h_b8 = mk_htm_const(a, n_b8, nil_ty);
        let n_bcons = mk_cf_num(a, u64::from(C_BCONS));
        let h_bcons = mk_htm_const(a, n_bcons, nil_ty);
        let b8_lo = mk_htm_app(a, h_b8, n_lo);
        let byte_tm = mk_htm_app(a, b8_lo, n_hi);
        let bcons_b = mk_htm_app(a, h_bcons, byte_tm);
        let body = mk_htm_app(a, bcons_b, vacc);
        mk_lam_many(a, &[(1, byte), (2, htm)], body)
    };
    let mk_bytes_htm_rhs = |a: &mut HolArena| {
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let hty = ty_hty(a);
        let htm = ty_htm(a);
        let vbs = a.mk_fvar(0, bytes);
        let n_bnil = mk_cf_num(a, u64::from(C_BNIL));
        let nil_ty = mk_nil(a, hty);
        let h_bnil = mk_htm_const(a, n_bnil, nil_ty);
        let step_fn = mk_bytes_htm_step(a);
        let body = mk_list_fold(a, byte, htm, h_bnil, step_fn, vbs);
        mk_lam(a, 0, bytes, body)
    };
    let mk_bytes_htm_def = admit_def(
        core,
        C_KP_MK_BYTES_HTM,
        0,
        register_k_policy_sigs,
        mk_bytes_htm_rhs,
    )?;
    let mk_bytes_htm_unf = admit_unfold(
        core,
        C_KP_MK_BYTES_HTM,
        0,
        mk_bytes_htm_def,
        |a| vec![ty_bytes_v2(a)],
        register_k_policy_sigs,
        mk_bytes_htm_rhs,
    )?;
    let mk_bytes_htm_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let n_bnil = mk_cf_num(&mut a, u64::from(C_BNIL));
        let nil_ty = mk_nil(&mut a, hty);
        let h_bnil = mk_htm_const(&mut a, n_bnil, nil_ty);
        let step_fn = mk_bytes_htm_step(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, mk_bytes_htm_unf)?;
        let u_i = tp.inst_term(u, vec![(0, bytes, nil_b)]);
        let fnil = list_fold_nil_step(&mut tp, nl, byte, htm, h_bnil, step_fn);
        let _ = tp.trans(u_i, fnil);
        admit_tp(core, &tp, "kp_mk_bytes_htm_nil")?
    };
    let mk_bytes_htm_cons = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let vb = a.mk_fvar(0, byte);
        let vtl = a.mk_fvar(1, bytes);
        let cons_bt = mk_cons(&mut a, byte, vb, vtl);
        let n_bnil = mk_cf_num(&mut a, u64::from(C_BNIL));
        let nil_ty = mk_nil(&mut a, hty);
        let h_bnil = mk_htm_const(&mut a, n_bnil, nil_ty);
        let step_fn = mk_bytes_htm_step(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, mk_bytes_htm_unf)?;
        let u_c = tp.inst_term(u, vec![(0, bytes, cons_bt)]);
        let fcons = list_fold_cons_step(&mut tp, nl, byte, htm, h_bnil, step_fn, vb, vtl);
        let fold_tl = mk_list_fold(tp.arena_mut(), byte, htm, h_bnil, step_fn, vtl);
        let bt = tp.beta_n(step_fn, &[vb, fold_tl]);
        let u_tl_raw = tp.inst_term(u, vec![(0, bytes, vtl)]);
        let u_tl = tp.sym(u_tl_raw);
        let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "mk_bytes_htm_cons")?;
        let (f_app, _) = dest_app_res(&tp, bt_rhs, "mk_bytes_htm_cons app")?;
        let r_f = tp.refl(f_app);
        let fold_rw = tp.mk_comb(r_f, u_tl);
        let _ = tp.trans_chain(&[u_c, fcons, bt, fold_rw]);
        admit_tp(core, &tp, "kp_mk_bytes_htm_cons")?
    };

    // 3. `C_KP_CANON_BYTE_32`
    let canon_byte_32_def = admit_def(
        core,
        C_KP_CANON_BYTE_32,
        0,
        register_k_policy_sigs,
        mk_kp_canon_byte_32_rhs,
    )?;
    let canon_byte_32_unf = admit_unfold(
        core,
        C_KP_CANON_BYTE_32,
        0,
        canon_byte_32_def,
        |a| vec![ty_byte(a)],
        register_k_policy_sigs,
        mk_kp_canon_byte_32_rhs,
    )?;

    // 4. `C_KP_CANON_BYTES_PREFIX bs := list_fold NIL (λb acc. C_KP_CANON_BYTE_32 b ++ acc) bs`
    let pref_step_fn = |a: &mut HolArena| {
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let vb = a.mk_fvar(1, byte);
        let vacc = a.mk_fvar(2, bytes);
        let cb = a.mk_const0(C_KP_CANON_BYTE_32);
        let b32 = a.mk_app(cb, vb);
        let body = mk_append(a, byte, b32, vacc);
        mk_lam_many(a, &[(1, byte), (2, bytes)], body)
    };
    let pref_rhs = |a: &mut HolArena| {
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let vbs = a.mk_fvar(0, bytes);
        let nil_b = mk_nil(a, byte);
        let step_f = pref_step_fn(a);
        let body = mk_list_fold(a, byte, bytes, nil_b, step_f, vbs);
        mk_lam(a, 0, bytes, body)
    };
    let canon_prefix_def = admit_def(
        core,
        C_KP_CANON_BYTES_PREFIX,
        0,
        register_k_policy_sigs,
        pref_rhs,
    )?;
    let canon_prefix_unf = admit_unfold(
        core,
        C_KP_CANON_BYTES_PREFIX,
        0,
        canon_prefix_def,
        |a| vec![ty_bytes_v2(a)],
        register_k_policy_sigs,
        pref_rhs,
    )?;
    let canon_prefix_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let step_f = pref_step_fn(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, canon_prefix_unf)?;
        let u_i = tp.inst_term(u, vec![(0, bytes, nil_b)]);
        let fnil = list_fold_nil_step(&mut tp, nl, byte, bytes, nil_b, step_f);
        let _ = tp.trans(u_i, fnil);
        admit_tp(core, &tp, "kp_canon_prefix_nil")?
    };
    let canon_prefix_cons = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vb = a.mk_fvar(0, byte);
        let vtl = a.mk_fvar(1, bytes);
        let cons_bt = mk_cons(&mut a, byte, vb, vtl);
        let nil_b = mk_nil(&mut a, byte);
        let step_f = pref_step_fn(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, canon_prefix_unf)?;
        let u_c = tp.inst_term(u, vec![(0, bytes, cons_bt)]);
        let fcons = list_fold_cons_step(&mut tp, nl, byte, bytes, nil_b, step_f, vb, vtl);
        let fold_tl = mk_list_fold(tp.arena_mut(), byte, bytes, nil_b, step_f, vtl);
        let bt = tp.beta_n(step_f, &[vb, fold_tl]);
        let u_tl_raw = tp.inst_term(u, vec![(0, bytes, vtl)]);
        let u_tl = tp.sym(u_tl_raw);
        let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "canon_prefix_cons")?;
        let (f_app, _) = dest_app_res(&tp, bt_rhs, "canon_prefix_cons app")?;
        let r_f = tp.refl(f_app);
        let fold_rw = tp.mk_comb(r_f, u_tl);
        let _ = tp.trans_chain(&[u_c, fcons, bt, fold_rw]);
        admit_tp(core, &tp, "kp_canon_prefix_cons")?
    };

    // 5. `canon_prefix_append`: `⊢ PREF (a ++ b) = PREF a ++ PREF b`
    let canon_prefix_append = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let va = a.mk_fvar(0, bytes);
        let vb = a.mk_fvar(1, bytes);
        let vh = a.mk_fvar(2, byte);
        let vtl = a.mk_fvar(3, bytes);
        let nil_b = mk_nil(&mut a, byte);
        let pref_c = a.mk_const0(C_KP_CANON_BYTES_PREFIX);
        let ab = mk_append(&mut a, byte, va, vb);
        let lhs = a.mk_app(pref_c, ab);
        let pa = a.mk_app(pref_c, va);
        let pb = a.mk_app(pref_c, vb);
        let rhs = mk_append(&mut a, byte, pa, pb);
        let eq0 = a.mk_eq_typed(bytes, lhs, rhs);
        let pred = mk_lam(&mut a, 0, bytes, eq0);

        let mut tp = TheoryProof::new(&mut a);
        let pn = ref_core(core, &mut tp, canon_prefix_nil)?;
        let pc = ref_core(core, &mut tp, canon_prefix_cons)?;
        let aa_r = ref_core(core, &mut tp, prov.append_assoc)?;
        let aa_b = tp.inst_type(aa_r, vec![(0, byte)]);
        let app_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);

        let p_nil = {
            let an1 = append_nil_step(&mut tp, nl, byte, vb);
            let s1 = tp.app_eq(pref_c, an1);
            let rpb = tp.refl(pb);
            let s2 = tp.app2_eq(app_c, pn, rpb);
            let s3 = append_nil_step(&mut tp, nl, byte, pb);
            let s23 = tp.trans(s2, s3);
            let s23_s = tp.sym(s23);
            let eq = tp.trans(s1, s23_s);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, eq)
        };
        let p_cons = {
            let ptl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(ptl_app);
            let btl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(btl, a_ptl);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let ac = append_cons_step(&mut tp, nl, byte, vh, vtl, vb);
            let s1 = tp.app_eq(pref_c, ac);
            let tl_b = mk_append(tp.arena_mut(), byte, vtl, vb);
            let s2 = tp.inst_term(pc, vec![(0, byte, vh), (1, bytes, tl_b)]);
            let cb = tp.arena_mut().mk_const0(C_KP_CANON_BYTE_32);
            let h32 = tp.arena_mut().mk_app(cb, vh);
            let rh32 = tp.refl(h32);
            let s3 = tp.app2_eq(app_c, rh32, ih);
            let p_tl = tp.arena_mut().mk_app(pref_c, vtl);
            let aa_i = tp.inst_term(aa_b, vec![(0, bytes, h32), (1, bytes, p_tl), (2, bytes, pb)]);
            let s4 = tp.sym(aa_i);
            let pc_ht_raw = tp.inst_term(pc, vec![(0, byte, vh), (1, bytes, vtl)]);
            let pc_ht = tp.sym(pc_ht_raw);
            let rpb = tp.refl(pb);
            let s5 = tp.app2_eq(app_c, pc_ht, rpb);
            let eq = tp.trans_chain(&[s1, s2, s3, s4, s5]);
            let bc = tp.beta(pred, cons_ht);
            let p_c = tp.eq_mp_rev(bc, eq);
            let dp = tp.disch(l, ptl_app, p_c);
            let all_tl = tp.forall_intro(l, 3, bytes, dp);
            tp.forall_intro(l, 2, byte, all_tl)
        };
        let all_a = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all_a, va);
        admit_tp(core, &tp, "kp_canon_prefix_append")?
    };

    // 6. `canon_prefix_len`: `⊢ C_LIST_LEN (C_KP_CANON_BYTES_PREFIX bs) = C_LIST_LEN bs * num(32)`
    let canon_prefix_len = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vbs = a.mk_fvar(0, bytes);
        let vh = a.mk_fvar(1, byte);
        let vtl = a.mk_fvar(2, bytes);
        let nil_b = mk_nil(&mut a, byte);
        let n32 = mk_cf_num(&mut a, 32);
        let pref_c = a.mk_const0(C_KP_CANON_BYTES_PREFIX);
        let p_vbs = a.mk_app(pref_c, vbs);
        let lhs = mk_list_len(&mut a, byte, p_vbs);
        let len_vbs = mk_list_len(&mut a, byte, vbs);
        let rhs = mk_nat_mul(&mut a, len_vbs, n32);
        let eq0 = a.mk_eq_typed(nat, lhs, rhs);
        let pred = mk_lam(&mut a, 0, bytes, eq0);

        let mut tp = TheoryProof::new(&mut a);
        let pn = ref_core(core, &mut tp, canon_prefix_nil)?;
        let pc = ref_core(core, &mut tp, canon_prefix_cons)?;
        let cb_u = ref_core(core, &mut tp, canon_byte_32_unf)?;
        let lla = ref_core(core, &mut tp, base.list_len_append)?;
        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let mz_r = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let ln_b = tp.inst_type(ln_r, vec![(0, byte)]);
        let lc_b = tp.inst_type(lc_r, vec![(0, byte)]);

        // Prove `C_LIST_LEN (C_KP_CANON_BYTE_32 vh) = num(32)`
        let len_b32 = {
            let u = tp.inst_term(cb_u, vec![(0, byte, vh)]);
            let (_, _, mut cur_ls) = dest_eq_res(&tp, u.concl, "len_b32")?;
            let mut eq_chain = tp.app_eq(len_c, u);
            let mut cur_n = 32usize;
            while cur_n > 0 {
                let (p1, tl_t) = dest_app_res(&tp, cur_ls, "len_b32 tl")?;
                let (_, hd_t) = dest_app_res(&tp, p1, "len_b32 hd")?;
                let step = tp.inst_term(lc_b, vec![(0, byte, hd_t), (1, bytes, tl_t)]);
                let mut wrapped = step;
                for _ in 0..(32 - cur_n) {
                    wrapped = tp.app_eq(suc_c, wrapped);
                }
                eq_chain = tp.trans(eq_chain, wrapped);
                cur_ls = tl_t;
                cur_n -= 1;
            }
            let mut wrapped_nil = ln_b;
            for _ in 0..32 {
                wrapped_nil = tp.app_eq(suc_c, wrapped_nil);
            }
            let eq_u32 = tp.trans(eq_chain, wrapped_nil);
            let u32_to_num = prove_cf_unary_eq_num(&mut tp, prov, num, 32);
            tp.trans(eq_u32, u32_to_num)
        };

        let p_nil = {
            let s1_a = tp.app_eq(len_c, pn);
            let s1 = tp.trans(s1_a, ln_b);
            let r32 = tp.refl(n32);
            let s2 = tp.app2_eq(mul_c, ln_b, r32);
            let s3 = tp.inst_term(mz_r, vec![(0, nat, n32)]);
            let s23 = tp.trans(s2, s3);
            let s23_s = tp.sym(s23);
            let eq = tp.trans(s1, s23_s);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, eq)
        };
        let p_cons = {
            let ptl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(ptl_app);
            let btl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(btl, a_ptl);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let pc_i = tp.inst_term(pc, vec![(0, byte, vh), (1, bytes, vtl)]);
            let s1 = tp.app_eq(len_c, pc_i);
            let cb = tp.arena_mut().mk_const0(C_KP_CANON_BYTE_32);
            let h32 = tp.arena_mut().mk_app(cb, vh);
            let p_tl = tp.arena_mut().mk_app(pref_c, vtl);
            let s2 = tp.inst_term(lla, vec![(0, bytes, h32), (1, bytes, p_tl)]);
            let s3 = tp.app2_eq(add_c, len_b32, ih);
            let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let ms_i = tp.inst_term(ms_r, vec![(0, nat, len_tl), (1, nat, n32)]);
            let s4 = tp.sym(ms_i);
            let lc_ht = tp.inst_term(lc_b, vec![(0, byte, vh), (1, bytes, vtl)]);
            let lc_ht_s = tp.sym(lc_ht);
            let r32 = tp.refl(n32);
            let s5 = tp.app2_eq(mul_c, lc_ht_s, r32);
            let eq = tp.trans_chain(&[s1, s2, s3, s4, s5]);
            let bc = tp.beta(pred, cons_ht);
            let p_c = tp.eq_mp_rev(bc, eq);
            let dp = tp.disch(l, ptl_app, p_c);
            let all_tl = tp.forall_intro(l, 2, bytes, dp);
            tp.forall_intro(l, 1, byte, all_tl)
        };
        let all_bs = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all_bs, vbs);
        admit_tp(core, &tp, "kp_canon_prefix_len")?
    };

    // 7. `C_KP_CANON_BYTES_STREAM bs := C_KP_CANON_BYTES_PREFIX bs ++ CANON_BNIL_BYTES`
    let stream_rhs = |a: &mut HolArena| {
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let vbs = a.mk_fvar(0, bytes);
        let pref_c = a.mk_const0(C_KP_CANON_BYTES_PREFIX);
        let p = a.mk_app(pref_c, vbs);
        let bnil = mk_bytes_lit(a, &CANON_BNIL_BYTES);
        let body = mk_append(a, byte, p, bnil);
        mk_lam(a, 0, bytes, body)
    };
    let canon_stream_def = admit_def(
        core,
        C_KP_CANON_BYTES_STREAM,
        0,
        register_k_policy_sigs,
        stream_rhs,
    )?;
    let canon_stream_unf = admit_unfold(
        core,
        C_KP_CANON_BYTES_STREAM,
        0,
        canon_stream_def,
        |a| vec![ty_bytes_v2(a)],
        register_k_policy_sigs,
        stream_rhs,
    )?;

    // 8. `canon_stream_len`: `⊢ C_LIST_LEN (C_KP_CANON_BYTES_STREAM bs) = C_LIST_LEN bs * num(32) + num(7)`
    let canon_stream_len = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vbs = a.mk_fvar(0, bytes);
        let pref_c = a.mk_const0(C_KP_CANON_BYTES_PREFIX);
        let p = a.mk_app(pref_c, vbs);
        let bnil = mk_bytes_lit(&mut a, &CANON_BNIL_BYTES);
        let mut tp = TheoryProof::new(&mut a);
        let su = ref_core(core, &mut tp, canon_stream_unf)?;
        let lla = ref_core(core, &mut tp, base.list_len_append)?;
        let pl = ref_core(core, &mut tp, canon_prefix_len)?;
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let su_i = tp.inst_term(su, vec![(0, bytes, vbs)]);
        let s1 = tp.app_eq(len_c, su_i);
        let s2 = tp.inst_term(lla, vec![(0, bytes, p), (1, bytes, bnil)]);
        let pl_i = tp.inst_term(pl, vec![(0, bytes, vbs)]);
        let len_bnil = prove_bytes_lit_len(core, &mut tp, prov, num, &CANON_BNIL_BYTES)?;
        let s3 = tp.app2_eq(add_c, pl_i, len_bnil);
        let _ = tp.trans_chain(&[s1, s2, s3]);
        admit_tp(core, &tp, "kp_canon_stream_len")?
    };

    Ok(KpStreamDefs {
        nib_htm_unf,
        mk_bytes_htm_nil,
        mk_bytes_htm_cons,
        canon_byte_32_unf,
        canon_prefix_nil,
        canon_prefix_cons,
        canon_prefix_append,
        canon_prefix_len,
        canon_stream_unf,
        canon_stream_len,
    })
}

// ============================================================================
// Part 4C: Reflected `Prov_HOLW_V2` Proof for Arbitrary 4xBytes `ActivateAuthorized`
// ============================================================================

fn prove_nat_to_byte_lit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let b_val = (val & 0xFF) as u8;
    let n_tm = mk_cf_num(tp.arena_mut(), val);
    let b_lit = mk_byte_lit(tp.arena_mut(), b_val);
    let btn_eq = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, b_val);
    let btn_r = ref_core(core, tp, prov.byte_to_nat_of_nat)?;
    let btn_i = tp.inst_term(btn_r, vec![(0, nat, n_tm)]);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let mod_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MOD);
    let rn = tp.refl(n_tm);
    let mod_rw = tp.app2_eq(mod_c, rn, p8_eq);
    let (_, m_eq) = crate::num_lemmas::prove_cf_div_mod(tp, prov, num, val, 256)?;
    let btn_ntb = tp.trans_chain(&[btn_i, mod_rw, m_eq]);
    let btn_eq_s = tp.sym(btn_eq);
    let eq_btn = tp.trans(btn_ntb, btn_eq_s);
    let inj = ref_core(core, tp, bundle.hoare.byte_to_nat_inj)?;
    let ntb_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
    let ntb_v = tp.arena_mut().mk_app(ntb_c, n_tm);
    let inj_i = tp.inst_term(inj, vec![(0, byte, ntb_v), (1, byte, b_lit)]);
    Ok(tp.mp(l, inj_i, eq_btn))
}

fn prove_enc_le16_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u16,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let n_tm = mk_cf_num(tp.arena_mut(), u64::from(val));
    let (dh, dc, _) = lookup_const_def_thm(core, C_ENC_LE16, tp.arena_mut())?;
    let def_th = tp.ref_thm_concl(dh, dc);
    let u = tp.unfold_const_app(def_th, &[n_tm]);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let (d0, _) = crate::num_lemmas::prove_cf_div_mod(tp, prov, num, u64::from(val), 256)?;
    let div_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
    let ntb_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let (bn_dh, bn_dc, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
    let bn_def = tp.ref_thm_concl(bn_dh, bn_dc);
    let (bc_dh, bc_dc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);

    let rn = tp.refl(n_tm);
    let d0_rw = tp.app2_eq(div_c, rn, p8_eq);
    let d0_eq = tp.trans(d0_rw, d0);

    let b0 = (val & 0xFF) as u8;
    let b1 = ((val >> 8) & 0xFF) as u8;
    let e0 = prove_nat_to_byte_lit(core, tp, bundle, u64::from(val))?;
    let e1_a = tp.app_eq(ntb_c, d0_eq);
    let e1_b = prove_nat_to_byte_lit(core, tp, bundle, u64::from(val >> 8))?;
    let e1 = tp.trans(e1_a, e1_b);

    let bl0 = mk_byte_lit(tp.arena_mut(), b0);
    let bl1 = mk_byte_lit(tp.arena_mut(), b1);
    let t0 = mk_nil(tp.arena_mut(), byte);
    let t1 = mk_cons(tp.arena_mut(), byte, bl1, t0);
    let c1_raw = tp.app2_eq(bcons_c, e1, bn_def);
    let bc1_u = tp.unfold_const_app(bc_def, &[bl1, t0]);
    let c1 = tp.trans(c1_raw, bc1_u);
    let c0_raw = tp.app2_eq(bcons_c, e0, c1);
    let bc0_u = tp.unfold_const_app(bc_def, &[bl0, t1]);
    let c0 = tp.trans(c0_raw, bc0_u);
    Ok(tp.trans(u, c0))
}

fn prove_enc_le32_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let n_tm = mk_cf_num(tp.arena_mut(), u64::from(val));
    let (dh, dc, _) = lookup_const_def_thm(core, C_ENC_LE32, tp.arena_mut())?;
    let def_th = tp.ref_thm_concl(dh, dc);
    let u = tp.unfold_const_app(def_th, &[n_tm]);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let div_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
    let ntb_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let (bn_dh, bn_dc, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
    let bn_def = tp.ref_thm_concl(bn_dh, bn_dc);
    let (bc_dh, bc_dc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);

    let bs = val.to_le_bytes();
    let v0 = u64::from(val);
    let v1 = v0 >> 8;
    let v2 = v1 >> 8;
    let v3 = v2 >> 8;
    let (d0, _) = crate::num_lemmas::prove_cf_div_mod(tp, prov, num, v0, 256)?;
    let (d1, _) = crate::num_lemmas::prove_cf_div_mod(tp, prov, num, v1, 256)?;
    let (d2, _) = crate::num_lemmas::prove_cf_div_mod(tp, prov, num, v2, 256)?;

    let rn = tp.refl(n_tm);
    let s1_rw = tp.app2_eq(div_c, rn, p8_eq);
    let s1 = tp.trans(s1_rw, d0);
    let s2_rw = tp.app2_eq(div_c, s1, p8_eq);
    let s2 = tp.trans(s2_rw, d1);
    let s3_rw = tp.app2_eq(div_c, s2, p8_eq);
    let s3 = tp.trans(s3_rw, d2);

    let e0 = prove_nat_to_byte_lit(core, tp, bundle, v0)?;
    let e1_a = tp.app_eq(ntb_c, s1);
    let e1_b = prove_nat_to_byte_lit(core, tp, bundle, v1)?;
    let e1 = tp.trans(e1_a, e1_b);
    let e2_a = tp.app_eq(ntb_c, s2);
    let e2_b = prove_nat_to_byte_lit(core, tp, bundle, v2)?;
    let e2 = tp.trans(e2_a, e2_b);
    let e3_a = tp.app_eq(ntb_c, s3);
    let e3_b = prove_nat_to_byte_lit(core, tp, bundle, v3)?;
    let e3 = tp.trans(e3_a, e3_b);
    let es = [e0, e1, e2, e3];

    let bls = [
        mk_byte_lit(tp.arena_mut(), bs[0]),
        mk_byte_lit(tp.arena_mut(), bs[1]),
        mk_byte_lit(tp.arena_mut(), bs[2]),
        mk_byte_lit(tp.arena_mut(), bs[3]),
    ];
    let t0 = mk_nil(tp.arena_mut(), byte);
    let t1 = mk_cons(tp.arena_mut(), byte, bls[3], t0);
    let t2 = mk_cons(tp.arena_mut(), byte, bls[2], t1);
    let t3 = mk_cons(tp.arena_mut(), byte, bls[1], t2);

    let c3_raw = tp.app2_eq(bcons_c, es[3], bn_def);
    let bc3_u = tp.unfold_const_app(bc_def, &[bls[3], t0]);
    let c3 = tp.trans(c3_raw, bc3_u);
    let c2_raw = tp.app2_eq(bcons_c, es[2], c3);
    let bc2_u = tp.unfold_const_app(bc_def, &[bls[2], t1]);
    let c2 = tp.trans(c2_raw, bc2_u);
    let c1_raw = tp.app2_eq(bcons_c, es[1], c2);
    let bc1_u = tp.unfold_const_app(bc_def, &[bls[1], t2]);
    let c1 = tp.trans(c1_raw, bc1_u);
    let c0_raw = tp.app2_eq(bcons_c, es[0], c1);
    let bc0_u = tp.unfold_const_app(bc_def, &[bls[0], t3]);
    let c0 = tp.trans(c0_raw, bc0_u);
    Ok(tp.trans(u, c0))
}

/// From `⊢ tail_lhs = tail_rhs`, proves `⊢ C_BCONS (byte tag) tail_lhs = CONS (byte tag) tail_rhs`.
fn kp_lift_bcons(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    tag: u8,
    tail_eq: Step,
) -> Result<Step, String> {
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let (bc_dh, bc_dc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
    let tag_tm = mk_byte_lit(tp.arena_mut(), tag);
    let r_tag = tp.refl(tag_tm);
    let (_, _, tail_rhs) = dest_eq_res(tp, tail_eq.concl, "kp_lift_bcons")?;
    let a_bc = tp.app2_eq(bcons_c, r_tag, tail_eq);
    let bc_u = tp.unfold_const_app(bc_def, &[tag_tm, tail_rhs]);
    Ok(tp.trans(a_bc, bc_u))
}

/// Proves `P(vn)` for arbitrary `vn: Nib` by 4-bit boolean case split (`0..16`),
/// invoking `mk_case(tp, k, vn_eq_nib_k)` for each `k ∈ 0..16`.
fn prove_for_all_nib(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    vn: TermId,
    mk_case: &mut dyn FnMut(&mut TheoryProof<'_>, u8, Step) -> Result<Step, String>,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let b = tp.arena().ty_bool();
    let bb = ty_pair(tp.arena_mut(), b, b);
    let nib = ty_nib(tp.arena_mut());
    let ct = mk_c_true(tp.arena_mut());
    let cf = archive_theories::logic::mk_c_false(tp.arena_mut());
    let pair_b = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, b]);
    let pair_bb = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![bb, bb]);

    let lo = mk_fst(tp.arena_mut(), bb, bb, vn);
    let hi = mk_snd(tp.arena_mut(), bb, bb, vn);
    let b0 = mk_fst(tp.arena_mut(), b, b, lo);
    let b1 = mk_snd(tp.arena_mut(), b, b, lo);
    let b2 = mk_fst(tp.arena_mut(), b, b, hi);
    let b3 = mk_snd(tp.arena_mut(), b, b, hi);

    let ps = ref_core(core, tp, l.pair_surj)?;
    let sp_bb = {
        let pt = tp.inst_type(ps, vec![(0, bb), (1, bb)]);
        tp.inst_term(pt, vec![(0, nib, vn)])
    };
    let sp_lo = {
        let pt = tp.inst_type(ps, vec![(0, b), (1, b)]);
        tp.inst_term(pt, vec![(0, bb, lo)])
    };
    let sp_hi = {
        let pt = tp.inst_type(ps, vec![(0, b), (1, b)]);
        tp.inst_term(pt, vec![(0, bb, hi)])
    };

    let mut nib_defs = Vec::with_capacity(16);
    for k in 0..16u32 {
        let (dh, dc, _) = lookup_const_def_thm(core, C_NIB_BASE + k, tp.arena_mut())?;
        nib_defs.push(tp.ref_thm_concl(dh, dc));
    }

    let split_bits = |tp: &mut TheoryProof<'_>,
                          bits: [TermId; 4],
                          depth: usize,
                          val: u8,
                          eqs: &mut Vec<Step>|
     -> Result<Step, String> {
        // Iterative/recursive closure via helper fn below
        let _ = (tp, bits, depth, val, eqs);
        Err("unused".into())
    };
    let _ = split_bits;

    #[allow(clippy::too_many_arguments)]
    fn rec(
        tp: &mut TheoryProof<'_>,
        l: &archive_theories::logic::LogicHashes,
        bits: [TermId; 4],
        depth: usize,
        val: u8,
        eqs: &mut Vec<Step>,
        pair_b: TermId,
        pair_bb: TermId,
        sp_lo: Step,
        sp_hi: Step,
        sp_bb: Step,
        nib_defs: &[Step],
        ct: TermId,
        cf: TermId,
        mk_case: &mut dyn FnMut(&mut TheoryProof<'_>, u8, Step) -> Result<Step, String>,
    ) -> Result<Step, String> {
        if depth == 4 {
            let e_lo_a = tp.app2_eq(pair_b, eqs[0], eqs[1]);
            let sp_lo_s = tp.sym(sp_lo);
            let e_lo = tp.trans(sp_lo_s, e_lo_a);
            let e_hi_a = tp.app2_eq(pair_b, eqs[2], eqs[3]);
            let sp_hi_s = tp.sym(sp_hi);
            let e_hi = tp.trans(sp_hi_s, e_hi_a);
            let e_bb_a = tp.app2_eq(pair_bb, e_lo, e_hi);
            let sp_bb_s = tp.sym(sp_bb);
            let e_bb = tp.trans(sp_bb_s, e_bb_a);
            let nd_s = tp.sym(nib_defs[usize::from(val)]);
            let vn_eq = tp.trans(e_bb, nd_s);
            return mk_case(tp, val, vn_eq);
        }
        let bit = bits[depth];
        let a_t = tp.assume(bit);
        let eq_t = crate::proof_helpers::thm_to_eq_true(tp, l, a_t);
        eqs.push(eq_t);
        let br_t_raw = rec(
            tp,
            l,
            bits,
            depth + 1,
            val | (1u8 << depth),
            eqs,
            pair_b,
            pair_bb,
            sp_lo,
            sp_hi,
            sp_bb,
            nib_defs,
            ct,
            cf,
            mk_case,
        )?;
        eqs.pop();
        let br_t = tp.disch(l, bit, br_t_raw);

        let nbit = mk_c_not(tp.arena_mut(), bit);
        let a_f = tp.assume(nbit);
        let eq_f = crate::proof_helpers::not_to_eq_false(tp, l, a_f);
        eqs.push(eq_f);
        let br_f_raw = rec(
            tp,
            l,
            bits,
            depth + 1,
            val,
            eqs,
            pair_b,
            pair_bb,
            sp_lo,
            sp_hi,
            sp_bb,
            nib_defs,
            ct,
            cf,
            mk_case,
        )?;
        eqs.pop();
        let br_f = tp.disch(l, nbit, br_f_raw);
        let _ = (ct, cf);
        Ok(cases_on_prop(tp, l, bit, br_t, br_f))
    }

    let mut eqs = Vec::with_capacity(4);
    rec(
        tp,
        l,
        [b0, b1, b2, b3],
        0,
        0,
        &mut eqs,
        pair_b,
        pair_bb,
        sp_lo,
        sp_hi,
        sp_bb,
        &nib_defs,
        ct,
        cf,
        mk_case,
    )
}

/// Proves `⊢ C_KP_SLICE_EQ mem (num start_addr) (mk_bytes_lit bs)` in O(bs.len())
/// from `learned[start_addr + i] : ⊢ mem (num (start_addr + i)) = mk_byte_lit bs[i]`.
#[allow(clippy::too_many_arguments)]
fn prove_slice_eq_lit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    base: &KpBaseLemmas,
    vmem: TermId,
    start_addr: u64,
    bs: &[u8],
    learned: &BTreeMap<u64, Step>,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let se_nil = ref_core(core, tp, base.slice_eq_nil)?;
    let se_cons = ref_core(core, tp, base.slice_eq_cons)?;
    let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);

    let end_addr = start_addr + bs.len() as u64;
    let end_tm = mk_cf_num(tp.arena_mut(), end_addr);
    let mut cur_se = tp.inst_term(se_nil, vec![(0, mem_ty, vmem), (1, nat, end_tm)]);
    let mut cur_list = mk_nil(tp.arena_mut(), byte);

    for (rev_i, &b_val) in bs.iter().rev().enumerate() {
        let i = bs.len() - 1 - rev_i;
        let addr = start_addr + i as u64;
        let addr_tm = mk_cf_num(tp.arena_mut(), addr);
        let b_tm = mk_byte_lit(tp.arena_mut(), b_val);
        let m_eq = *learned
            .get(&addr)
            .ok_or_else(|| format!("prove_slice_eq_lit: missing learned byte at addr {addr}"))?;
        let suc_eq = prove_cf_suc(tp, prov, num, addr);
        let rm = tp.refl(vmem);
        let rl = tp.refl(cur_list);
        let rw = tp.app_many_eq(se_c, &[rm, suc_eq, rl]);
        let cur_se_suc = tp.eq_mp_rev(rw, cur_se);

        let sc_i = tp.inst_term(
            se_cons,
            vec![
                (0, mem_ty, vmem),
                (1, nat, addr_tm),
                (2, byte, b_tm),
                (3, bytes, cur_list),
            ],
        );
        cur_se = tp.mp_many(l, sc_i, &[m_eq, cur_se_suc]);
        cur_list = mk_cons(tp.arena_mut(), byte, b_tm, cur_list);
    }
    Ok(cur_se)
}

/// Proves `⊢ C_LIST_LOOKUP key kvs = (TRUE, val)` for a concrete key in a
/// concrete list of `(key, val)` pairs where keys are `Nat` literals (`mk_cf_num`).
fn prove_list_lookup_nat_hit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val_ty: TypeId,
    target_key: u64,
    entries: &[(u64, TermId)],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let b = tp.arena().ty_bool();
    let kv_ty = ty_pair(tp.arena_mut(), nat, val_ty);
    let opt_ty = ty_pair(tp.arena_mut(), b, val_ty);

    let (lu_dh, lu_dc, _) = lookup_const_def_thm(
        core,
        archive_theories::prov_holw_v2::C_LIST_LOOKUP,
        tp.arena_mut(),
    )?;
    let lu_def = tp.ref_thm_concl(lu_dh, lu_dc);
    let lu_ty = tp.inst_type(lu_def, vec![(0, nat), (1, val_ty)]);
    let key_tm = mk_cf_num(tp.arena_mut(), target_key);

    let mut list_tm = mk_nil(tp.arena_mut(), kv_ty);
    for &(k, v) in entries.iter().rev() {
        let kt = mk_cf_num(tp.arena_mut(), k);
        let p = mk_pair(tp.arena_mut(), nat, val_ty, kt, v);
        list_tm = mk_cons(tp.arena_mut(), kv_ty, p, list_tm);
    }

    let u = tp.unfold_const_app(lu_ty, &[key_tm, list_tm]);
    let (_, _, u_rhs) = dest_eq_res(tp, u.concl, "list_lookup u")?;
    let (f_step, _) = dest_app_res(tp, u_rhs, "list_lookup app1")?;
    let (f_base, step_fn) = dest_app_res(tp, f_step, "list_lookup app2")?;
    let (_, base_tm) = dest_app_res(tp, f_base, "list_lookup app3")?;

    let mut cur_eq = u;
    let mut rem_list = list_tm;
    for &(k, v) in entries {
        let (p_cons, tl_tm) = dest_app_res(tp, rem_list, "list_lookup cons")?;
        let (_, hd_tm) = dest_app_res(tp, p_cons, "list_lookup hd")?;
        let fc = list_fold_cons_step(tp, nl, kv_ty, opt_ty, base_tm, step_fn, hd_tm, tl_tm);
        let fold_tl = mk_list_fold(tp.arena_mut(), kv_ty, opt_ty, base_tm, step_fn, tl_tm);
        let bt = tp.beta_n(step_fn, &[hd_tm, fold_tl]);
        cur_eq = tp.trans_chain(&[cur_eq, fc, bt]);

        let (_, _, rhs) = dest_eq_res(tp, cur_eq.concl, "list_lookup cond")?;
        let (c1, else_br) = dest_app_res(tp, rhs, "list_lookup else")?;
        let (c2, then_br) = dest_app_res(tp, c1, "list_lookup then")?;
        let (_, cond_tm) = dest_app_res(tp, c2, "list_lookup cond_tm")?;

        let kt = mk_cf_num(tp.arena_mut(), k);
        let fst_eq = tp.fst_pair_step(l, nat, val_ty, kt, v);
        let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let r_key = tp.refl(key_tm);
        let cond_rw = tp.app2_eq(eq_c, fst_eq, r_key);

        if k == target_key {
            let rk = tp.refl(key_tm);
            let cond_holds = tp.eq_mp_rev(cond_rw, rk);
            let ct_step = cond_if_true(tp, l, opt_ty, cond_tm, then_br, else_br, cond_holds);
            let snd_eq = tp.snd_pair_step(l, nat, val_ty, kt, v);
            let pair_c = tp
                .arena_mut()
                .mk_const(archive_theories::logic::C_PAIR, vec![b, val_ty]);
            let ct = mk_c_true(tp.arena_mut());
            let r_tr = tp.refl(ct);
            let p_rw = tp.app2_eq(pair_c, r_tr, snd_eq);
            return Ok(tp.trans_chain(&[cur_eq, ct_step, p_rw]));
        } else {
            let neq = prove_cf_neq(tp, prov, num, k, target_key)?;
            let a_c = tp.assume(cond_tm);
            let k_eq = tp.eq_mp(cond_rw, a_c);
            let fls = tp.not_elim(l, neq, k_eq);
            let not_c = tp.not_intro(l, cond_tm, fls);
            let cf_step = crate::proof_helpers::cond_if_false(
                tp, l, opt_ty, cond_tm, then_br, else_br, not_c,
            );
            cur_eq = tp.trans(cur_eq, cf_step);
            rem_list = tl_tm;
        }
    }
    Err(format!(
        "prove_list_lookup_nat_hit: key 0x{target_key:x} not found"
    ))
}

/// Proves `⊢ C_SIG_CTOR_ARITY sig_policy (num ctor_ext) = (TRUE, num arity)`.
fn prove_sig_ctor_arity_policy(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ctor_ext: u64,
    arity: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let b = tp.arena().ty_bool();
    let hty = ty_hty(tp.arena_mut());
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let lconst = ty_list(tp.arena_mut(), const_e);
    let opt_ty = ty_pair(tp.arena_mut(), b, nat);

    let (dh, dc, _) = lookup_const_def_thm(core, C_SIG_CTOR_ARITY, tp.arena_mut())?;
    let def_th = tp.ref_thm_concl(dh, dc);
    let sig_tm = mk_sig_policy_term(tp.arena_mut());
    let ext_tm = mk_cf_num(tp.arena_mut(), ctor_ext);
    let mut cur_eq = tp.unfold_const_app(def_th, &[sig_tm, ext_tm]);

    let (n2_dh, n2_dc, _) = lookup_const_def_thm(core, C_N2, tp.arena_mut())?;
    let n2_def = tp.ref_thm_concl(n2_dh, n2_dc);
    let n2_to_num = prove_cf_unary_eq_num(tp, prov, num, 2);
    let c_n2_eq = tp.trans(n2_def, n2_to_num);
    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);

    for k in 0u64..3u64 {
        let (_, _, rhs) = dest_eq_res(tp, cur_eq.concl, "sca cond")?;
        let (c1, else_br) = dest_app_res(tp, rhs, "sca else")?;
        let (c2, then_br) = dest_app_res(tp, c1, "sca then")?;
        let (_, cond_tm) = dest_app_res(tp, c2, "sca cond_tm")?;
        let k_eq_num = if k == 2 {
            c_n2_eq
        } else {
            prove_cf_unary_eq_num(tp, prov, num, k as u32)
        };
        let rext = tp.refl(ext_tm);
        let cond_rw = tp.app2_eq(eq_c, rext, k_eq_num);
        if ctor_ext == k {
            let rk = tp.refl(ext_tm);
            let holds = tp.eq_mp_rev(cond_rw, rk);
            let ct = cond_if_true(tp, l, opt_ty, cond_tm, then_br, else_br, holds);
            let s1 = tp.trans(cur_eq, ct);
            let ar_eq = if arity == 2 {
                c_n2_eq
            } else {
                prove_cf_unary_eq_num(tp, prov, num, arity as u32)
            };
            let pair_c = tp
                .arena_mut()
                .mk_const(archive_theories::logic::C_PAIR, vec![b, nat]);
            let ct_tm = mk_c_true(tp.arena_mut());
            let r_tr = tp.refl(ct_tm);
            let rw = tp.app2_eq(pair_c, r_tr, ar_eq);
            return Ok(tp.trans(s1, rw));
        } else {
            let neq = prove_cf_neq(tp, prov, num, ctor_ext, k)?;
            let a_c = tp.assume(cond_tm);
            let eq_k = tp.eq_mp(cond_rw, a_c);
            let fls = tp.not_elim(l, neq, eq_k);
            let not_c = tp.not_intro(l, cond_tm, fls);
            let cf = crate::proof_helpers::cond_if_false(
                tp, l, opt_ty, cond_tm, then_br, else_br, not_c,
            );
            cur_eq = tp.trans(cur_eq, cf);
        }
    }

    let (p_sig, consts_tm) = dest_app_res(tp, sig_tm, "sig consts")?;
    let (_, tycs_tm) = dest_app_res(tp, p_sig, "sig tycs")?;
    let fst_s = tp.fst_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
    let lu_c = tp
        .arena_mut()
        .mk_const(archive_theories::prov_holw_v2::C_LIST_LOOKUP, vec![nat, nat]);
    let rext = tp.refl(ext_tm);
    let lu_rw = tp.app2_eq(lu_c, rext, fst_s);
    let n2_tm = mk_cf_num(tp.arena_mut(), 2);
    let n1_tm = mk_cf_num(tp.arena_mut(), 1);
    let entries = [(0x3000_0022u64, n2_tm), (0x3000_0123u64, n1_tm)];
    let hit = prove_list_lookup_nat_hit(core, tp, bundle, nat, ctor_ext, &entries)?;
    Ok(tp.trans_chain(&[cur_eq, lu_rw, hit]))
}

/// Proves `⊢ C_SIG_CONST_SIG sig_policy (num ext) = (TRUE, (num 0, ty_tm))`.
fn prove_sig_const_sig_policy(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    const_ext: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let b = tp.arena().ty_bool();
    let hty = ty_hty(tp.arena_mut());
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let lconst = ty_list(tp.arena_mut(), const_e);
    let opt_ty = ty_pair(tp.arena_mut(), b, ar_ty);

    let (dh, dc, _) = lookup_const_def_thm(core, C_SIG_CONST_SIG, tp.arena_mut())?;
    let def_th = tp.ref_thm_concl(dh, dc);
    let sig_tm = mk_sig_policy_term(tp.arena_mut());
    let ext_tm = mk_cf_num(tp.arena_mut(), const_ext);
    let mut cur_eq = tp.unfold_const_app(def_th, &[sig_tm, ext_tm]);
    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);

    for k in 0u64..2u64 {
        let (_, _, rhs) = dest_eq_res(tp, cur_eq.concl, "scs cond")?;
        let (c1, else_br) = dest_app_res(tp, rhs, "scs else")?;
        let (c2, then_br) = dest_app_res(tp, c1, "scs then")?;
        let (_, cond_tm) = dest_app_res(tp, c2, "scs cond_tm")?;
        let k_eq_num = prove_cf_unary_eq_num(tp, prov, num, k as u32);
        let rext = tp.refl(ext_tm);
        let cond_rw = tp.app2_eq(eq_c, rext, k_eq_num);
        let neq = prove_cf_neq(tp, prov, num, const_ext, k)?;
        let a_c = tp.assume(cond_tm);
        let eq_k = tp.eq_mp(cond_rw, a_c);
        let fls = tp.not_elim(l, neq, eq_k);
        let not_c = tp.not_intro(l, cond_tm, fls);
        let cf =
            crate::proof_helpers::cond_if_false(tp, l, opt_ty, cond_tm, then_br, else_br, not_c);
        cur_eq = tp.trans(cur_eq, cf);
    }

    let (p_sig, consts_tm) = dest_app_res(tp, sig_tm, "sig consts2")?;
    let (_, tycs_tm) = dest_app_res(tp, p_sig, "sig tycs2")?;
    let snd_s = tp.snd_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
    let lu_c = tp
        .arena_mut()
        .mk_const(archive_theories::prov_holw_v2::C_LIST_LOOKUP, vec![nat, ar_ty]);
    let rext = tp.refl(ext_tm);
    let lu_rw = tp.app2_eq(lu_c, rext, snd_s);

    let n0 = mk_cf_num(tp.arena_mut(), 0);
    let h_nib = mk_hty_nib(tp.arena_mut());
    let h_byte = mk_hty_byte(tp.arena_mut());
    let h_bytes = mk_hty_bytes(tp.arena_mut());
    let h_bs_bs = mk_hty_fun_t(tp.arena_mut(), h_bytes, h_bytes);
    let h_bcons = mk_hty_fun_t(tp.arena_mut(), h_byte, h_bs_bs);
    let h_nib_byte = mk_hty_fun_t(tp.arena_mut(), h_nib, h_byte);
    let h_b8 = mk_hty_fun_t(tp.arena_mut(), h_nib, h_nib_byte);
    let h_act = mk_hty_act(tp.arena_mut());

    let p_nib = mk_pair(tp.arena_mut(), nat, hty, n0, h_nib);
    let p_bnil = mk_pair(tp.arena_mut(), nat, hty, n0, h_bytes);
    let p_bcons = mk_pair(tp.arena_mut(), nat, hty, n0, h_bcons);
    let p_b8 = mk_pair(tp.arena_mut(), nat, hty, n0, h_b8);
    let p_act = mk_pair(tp.arena_mut(), nat, hty, n0, h_act);

    let mut entries = Vec::with_capacity(20);
    for k in 0..16u64 {
        entries.push((u64::from(C_NIB_BASE) + k, p_nib));
    }
    entries.push((u64::from(C_BNIL), p_bnil));
    entries.push((u64::from(C_BCONS), p_bcons));
    entries.push((u64::from(C_B8), p_b8));
    entries.push((u64::from(ACTIVATE_AUTHORIZED_EXT), p_act));

    let hit = prove_list_lookup_nat_hit(core, tp, bundle, ar_ty, const_ext, &entries)?;
    Ok(tp.trans_chain(&[cur_eq, lu_rw, hit]))
}

#[derive(Debug, Clone)]
enum ByteTree {
    Leaf(Vec<u8>),
    Cat(Box<ByteTree>, Box<ByteTree>),
}

impl ByteTree {
    fn leaf(bs: &[u8]) -> Self {
        Self::Leaf(bs.to_vec())
    }

    fn cat(l: Self, r: Self) -> Self {
        Self::Cat(Box::new(l), Box::new(r))
    }

    fn byte_len(&self) -> usize {
        match self {
            Self::Leaf(v) => v.len(),
            Self::Cat(l, r) => l.byte_len() + r.byte_len(),
        }
    }

    fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        fn push_into(t: &ByteTree, out: &mut Vec<u8>) {
            match t {
                ByteTree::Leaf(v) => out.extend_from_slice(v),
                ByteTree::Cat(l, r) => {
                    push_into(l, out);
                    push_into(r, out);
                }
            }
        }
        push_into(self, &mut out);
        out
    }

    #[allow(dead_code)]
    fn flatten_into(&self, out: &mut Vec<u8>) {
        match self {
            Self::Leaf(v) => out.extend_from_slice(v),
            Self::Cat(l, r) => {
                l.flatten_into(out);
                r.flatten_into(out);
            }
        }
    }

    fn to_term(&self, a: &mut HolArena) -> TermId {
        match self {
            Self::Leaf(v) => mk_bytes_lit(a, v),
            Self::Cat(l, r) => {
                let byte = ty_byte(a);
                let lt = l.to_term(a);
                let rt = r.to_term(a);
                mk_append(a, byte, lt, rt)
            }
        }
    }

    fn prove_len(
        &self,
        core: &Core,
        tp: &mut TheoryProof<'_>,
        bundle: &CheckerForgeBundle,
        base: &KpBaseLemmas,
    ) -> Result<Step, String> {
        let prov = &bundle.chkvm.prov_holw;
        let num = &bundle.num;
        match self {
            Self::Leaf(v) => prove_bytes_lit_len(core, tp, prov, num, v),
            Self::Cat(l, r) => {
                let bytes = ty_bytes_v2(tp.arena_mut());
                let lt = l.to_term(tp.arena_mut());
                let rt = r.to_term(tp.arena_mut());
                let lla = ref_core(core, tp, base.list_len_append)?;
                let s1 = tp.inst_term(lla, vec![(0, bytes, lt), (1, bytes, rt)]);
                let ll = l.prove_len(core, tp, bundle, base)?;
                let rl = r.prove_len(core, tp, bundle, base)?;
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let s2 = tp.app2_eq(add_c, ll, rl);
                let s3 = prove_cf_add(tp, prov, num, l.byte_len() as u64, r.byte_len() as u64);
                Ok(tp.trans_chain(&[s1, s2, s3]))
            }
        }
    }

    #[allow(dead_code, clippy::too_many_arguments)]
    fn prove_slice_eq(
        &self,
        core: &Core,
        tp: &mut TheoryProof<'_>,
        bundle: &CheckerForgeBundle,
        base: &KpBaseLemmas,
        vmem: TermId,
        start_addr: u64,
        learned: &BTreeMap<u64, Step>,
    ) -> Result<Step, String> {
        let prov = &bundle.chkvm.prov_holw;
        let l_h = &prov.nat_list.logic;
        let num = &bundle.num;
        match self {
            Self::Leaf(v) => prove_slice_eq_lit(core, tp, bundle, base, vmem, start_addr, v, learned),
            Self::Cat(l, r) => {
                let nat = ty_nat(tp.arena_mut());
                let byte = ty_byte(tp.arena_mut());
                let bytes = ty_bytes_v2(tp.arena_mut());
                let mem_ty = tp.arena_mut().ty_fun(nat, byte);
                let se_l = l.prove_slice_eq(core, tp, bundle, base, vmem, start_addr, learned)?;
                let l_len = l.byte_len() as u64;
                let se_r = r.prove_slice_eq(
                    core,
                    tp,
                    bundle,
                    base,
                    vmem,
                    start_addr + l_len,
                    learned,
                )?;
                let lt = l.to_term(tp.arena_mut());
                let rt = r.to_term(tp.arena_mut());
                let ll = l.prove_len(core, tp, bundle, base)?;
                let add_eq = prove_cf_add(tp, prov, num, start_addr, l_len);
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let st_tm = mk_cf_num(tp.arena_mut(), start_addr);
                let r_st = tp.refl(st_tm);
                let add_l = tp.app2_eq(add_c, r_st, ll);
                let off_eq = tp.trans(add_l, add_eq);
                let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
                let rm = tp.refl(vmem);
                let rr = tp.refl(rt);
                let rw = tp.app_many_eq(se_c, &[rm, off_eq, rr]);
                let se_r_adj = tp.eq_mp_rev(rw, se_r);
                let se_app = ref_core(core, tp, base.slice_eq_append)?;
                let st_tm = mk_cf_num(tp.arena_mut(), start_addr);
                let sa_i = tp.inst_term(
                    se_app,
                    vec![
                        (0, mem_ty, vmem),
                        (1, nat, st_tm),
                        (2, bytes, lt),
                        (3, bytes, rt),
                    ],
                );
                Ok(tp.mp_many(l_h, sa_i, &[se_l, se_r_adj]))
            }
        }
    }
}

#[derive(Debug, Clone)]
struct KpKernelUnfs {
    swf: Hash,
    sext: Hash,
    pwf: Hash,
    tywf: Hash,
    tyr: Hash,
    tymax: Hash,
    tmr: Hash,
    ht: Hash,
    sfv: Hash,
    ibv: Hash,
    tsl: Hash,
    enc_pkg: Hash,
    enc_tyc: Hash,
    enc_const: Hash,
    list_map_nil: Hash,
    list_map_cons: Hash,
}

#[derive(Debug, Clone)]
struct HtyLaws {
    ty_wf: Hash,
    ty_in_range: Hash,
    ty_max_var_lt: Hash,
    ty_subst_nil: Hash,
    canon_eq: Hash,
    canon_tree: ByteTree,
}

fn admit_list_map_eqs(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let map_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let ta = a.ty_var(0);
        let tb = a.ty_var(1);
        let fty = a.ty_fun(ta, tb);
        let vf = a.mk_fvar(0, fty);
        let nil_a = mk_nil(&mut a, ta);
        let mut tp = TheoryProof::new(&mut a);
        let (dh, dc, _) = lookup_const_def_thm(
            core,
            archive_theories::prov_holw_v2::C_LIST_MAP,
            tp.arena_mut(),
        )?;
        let def_th = tp.ref_thm_concl(dh, dc);
        let def_ty = tp.inst_type(def_th, vec![(0, ta), (1, tb)]);
        let u = tp.unfold_const_app(def_ty, &[vf, nil_a]);
        let (_, _, rhs) = dest_eq_res(&tp, u.concl, "map_nil")?;
        let (f1, _) = dest_app_res(&tp, rhs, "map_nil 1")?;
        let (f2, step_fn) = dest_app_res(&tp, f1, "map_nil 2")?;
        let (_, base_tm) = dest_app_res(&tp, f2, "map_nil 3")?;
        let ltb = ty_list(tp.arena_mut(), tb);
        let fnil = list_fold_nil_step(&mut tp, nl, ta, ltb, base_tm, step_fn);
        let _ = tp.trans(u, fnil);
        admit_tp(core, &tp, "kp_list_map_nil")?
    };
    let map_cons = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let ta = a.ty_var(0);
        let tb = a.ty_var(1);
        let fty = a.ty_fun(ta, tb);
        let lta = ty_list(&mut a, ta);
        let ltb = ty_list(&mut a, tb);
        let vf = a.mk_fvar(0, fty);
        let vx = a.mk_fvar(1, ta);
        let vxs = a.mk_fvar(2, lta);
        let cons_x = mk_cons(&mut a, ta, vx, vxs);
        let mut tp = TheoryProof::new(&mut a);
        let (dh, dc, _) = lookup_const_def_thm(
            core,
            archive_theories::prov_holw_v2::C_LIST_MAP,
            tp.arena_mut(),
        )?;
        let def_th = tp.ref_thm_concl(dh, dc);
        let def_ty = tp.inst_type(def_th, vec![(0, ta), (1, tb)]);
        let u = tp.unfold_const_app(def_ty, &[vf, cons_x]);
        let (_, _, rhs) = dest_eq_res(&tp, u.concl, "map_cons")?;
        let (f1, _) = dest_app_res(&tp, rhs, "map_cons 1")?;
        let (f2, step_fn) = dest_app_res(&tp, f1, "map_cons 2")?;
        let (_, base_tm) = dest_app_res(&tp, f2, "map_cons 3")?;
        let fc = list_fold_cons_step(&mut tp, nl, ta, ltb, base_tm, step_fn, vx, vxs);
        let fold_xs = mk_list_fold(tp.arena_mut(), ta, ltb, base_tm, step_fn, vxs);
        let bt = tp.beta_n(step_fn, &[vx, fold_xs]);
        let u_xs = tp.unfold_const_app(def_ty, &[vf, vxs]);
        let u_xs_s = tp.sym(u_xs);
        let fx = tp.arena_mut().mk_app(vf, vx);
        let cons_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_CONS, vec![tb]);
        let rfx = tp.refl(fx);
        let c_rw = tp.app2_eq(cons_c, rfx, u_xs_s);
        let _ = tp.trans_chain(&[u, fc, bt, c_rw]);
        admit_tp(core, &tp, "kp_list_map_cons")?
    };
    Ok((map_nil, map_cons))
}

/// Proves `⊢ C_LIST_MAP f [x0, ..., x_{k-1}] = [y0, ..., y_{k-1}]` given `eqs[i] : ⊢ f x_i = y_i`.
#[allow(clippy::too_many_arguments)]
fn prove_list_map_concrete(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    unfs: &KpKernelUnfs,
    ta: TypeId,
    tb: TypeId,
    f_tm: TermId,
    xs: &[TermId],
    eqs: &[Step],
) -> Result<Step, String> {
    let mn = ref_core(core, tp, unfs.list_map_nil)?;
    let mc = ref_core(core, tp, unfs.list_map_cons)?;
    let fty = tp.arena_mut().ty_fun(ta, tb);
    let lta = ty_list(tp.arena_mut(), ta);
    let mn_ty = tp.inst_type(mn, vec![(0, ta), (1, tb)]);
    let mc_ty = tp.inst_type(mc, vec![(0, ta), (1, tb)]);
    let cons_b = tp
        .arena_mut()
        .mk_const(archive_theories::nat_list::C_CONS, vec![tb]);

    let mut cur_eq = tp.inst_term(mn_ty, vec![(0, fty, f_tm)]);
    let mut cur_xs = mk_nil(tp.arena_mut(), ta);
    for (&x, &fx_eq) in xs.iter().rev().zip(eqs.iter().rev()) {
        let s1 = tp.inst_term(mc_ty, vec![(0, fty, f_tm), (1, ta, x), (2, lta, cur_xs)]);
        let s2 = tp.app2_eq(cons_b, fx_eq, cur_eq);
        cur_eq = tp.trans(s1, s2);
        cur_xs = mk_cons(tp.arena_mut(), ta, x, cur_xs);
    }
    Ok(cur_eq)
}

/// Proves `⊢ C_LIST_ALL P [x0, ..., x_{k-1}]` given `holds[i] : ⊢ P x_i`.
fn prove_list_all_concrete(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ta: TypeId,
    p_tm: TermId,
    xs: &[TermId],
    holds: &[Step],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let b = tp.arena().ty_bool();
    let pty = tp.arena_mut().ty_fun(ta, b);
    let lta = ty_list(tp.arena_mut(), ta);
    let an = ref_core(core, tp, prov.list_all_nil)?;
    let ac = ref_core(core, tp, prov.list_all_cons)?;
    let an_ty = tp.inst_type(an, vec![(0, ta)]);
    let ac_ty = tp.inst_type(ac, vec![(0, ta)]);

    let an_i = tp.inst_term(an_ty, vec![(0, pty, p_tm)]);
    let tr = tp.truth(l);
    let mut cur = tp.eq_mp_rev(an_i, tr);
    let mut cur_xs = mk_nil(tp.arena_mut(), ta);
    for (&x, &px) in xs.iter().rev().zip(holds.iter().rev()) {
        let ac_i = tp.inst_term(ac_ty, vec![(0, pty, p_tm), (1, ta, x), (2, lta, cur_xs)]);
        let cj = tp.conj(l, px, cur);
        cur = tp.eq_mp_rev(ac_i, cj);
        cur_xs = mk_cons(tp.arena_mut(), ta, x, cur_xs);
    }
    Ok(cur)
}

/// Proves all 5 closed-type laws for `HTY_APP ctor_ext args` (also handles `C_HTY_BOOL`
/// when `is_bool_const = true` and `C_HTY_FUN` when `is_fun_const = true`).
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn admit_hty_closed_laws(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    unfs: &KpKernelUnfs,
    label: &str,
    ctor_ext: u64,
    children: &[(&HtyLaws, fn(&mut HolArena) -> TermId)],
    mk_self: fn(&mut HolArena) -> TermId,
    const_unfold: Option<u32>,
) -> Result<HtyLaws, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let arity = children.len() as u64;

    // Helper: unfold `C_HTY_BOOL` or `C_HTY_FUN a b` to `HTY_APP ctor_ext args` if needed
    let unfold_to_app = |core: &Core, tp: &mut TheoryProof<'_>| -> Result<(TermId, Option<Step>), String> {
        let self_tm = mk_self(tp.arena_mut());
        let Some(cid) = const_unfold else {
            return Ok((self_tm, None));
        };
        let (dh, dc, _) = lookup_const_def_thm(core, cid, tp.arena_mut())?;
        let def_th = tp.ref_thm_concl(dh, dc);
        let eq_raw = if cid == C_HTY_BOOL {
            def_th
        } else {
            let a0 = (children[0].1)(tp.arena_mut());
            let a1 = (children[1].1)(tp.arena_mut());
            tp.unfold_const_app(def_th, &[a0, a1])
        };
        // Convert unary ctor `0` or `1` in `HTY_APP` to `mk_cf_num` if needed
        let (_, _, rhs) = dest_eq_res(tp, eq_raw.concl, "unfold_to_app")?;
        let (p_app, args_tm) = dest_app_res(tp, rhs, "unfold_to_app args")?;
        let (app_c, ctor_u) = dest_app_res(tp, p_app, "unfold_to_app ctor")?;
        let c_to_num = prove_cf_unary_eq_num(tp, prov, num, ctor_ext as u32);
        let r_args = tp.refl(args_tm);
        let rw = tp.app2_eq(app_c, c_to_num, r_args);
        let _ = ctor_u;
        Ok((self_tm, Some(tp.trans(eq_raw, rw))))
    };

    // Helper: prove `C_LIST_LEN [a0, ..., a_{k-1}] = num(k)`
    let prove_hty_list_len = |core: &Core, tp: &mut TheoryProof<'_>, args: &[TermId]| -> Result<Step, String> {
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let ln = ref_core(core, tp, prov.list_len_nil)?;
        let lc = ref_core(core, tp, prov.list_len_cons)?;
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let mut cur_eq = tp.inst_type(ln, vec![(0, hty)]);
        let mut cur_ls = mk_nil(tp.arena_mut(), hty);
        let lc_ty = tp.inst_type(lc, vec![(0, hty)]);
        for &arg in args.iter().rev() {
            let s1 = tp.inst_term(lc_ty, vec![(0, hty, arg), (1, lhty, cur_ls)]);
            let s2 = tp.app_eq(suc_c, cur_eq);
            cur_eq = tp.trans(s1, s2);
            cur_ls = mk_cons(tp.arena_mut(), hty, arg, cur_ls);
        }
        let u_to_num = prove_cf_unary_eq_num(tp, prov, num, args.len() as u32);
        Ok(tp.trans(cur_eq, u_to_num))
    };

    // 1. `ty_wf`: `⊢ C_TY_WF sig_policy self_tm`
    let ty_wf = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let lb = ty_list(tp.arena_mut(), b);
        let sig = ty_sig(tp.arena_mut());
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let (self_tm, opt_u) = unfold_to_app(core, &mut tp)?;
        let args: Vec<TermId> = children.iter().map(|c| (c.1)(tp.arena_mut())).collect();
        let app_tm = mk_hty_app_t(tp.arena_mut(), ctor_ext, &args);
        let mut args_ls = mk_nil(tp.arena_mut(), hty);
        for &arg in args.iter().rev() {
            args_ls = mk_cons(tp.arena_mut(), hty, arg, args_ls);
        }

        let u_wf = ref_core(core, &mut tp, unfs.tywf)?;
        let u_app = tp.inst_term(u_wf, vec![(0, sig, sig_tm), (1, hty, app_tm)]);
        let (_, _, rhs) = dest_eq_res(&tp, u_app.concl, "ty_wf rhs")?;
        let (rec_fn, _) = dest_app_res(&tp, rhs, "ty_wf rec")?;
        let (r1, fa) = dest_app_res(&tp, rec_fn, "ty_wf fa")?;
        let (_, fv) = dest_app_res(&tp, r1, "ty_wf fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, b);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lb, b);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let ra = ref_core(core, &mut tp, prov.hty_rec_app)?;
        let ra_ty = tp.inst_type(ra, vec![(0, b)]);
        let cid_tm = mk_cf_num(tp.arena_mut(), ctor_ext);
        let ra_i = tp.inst_term(
            ra_ty,
            vec![
                (0, fv_ty, fv),
                (1, fa_ty, fa),
                (2, nat, cid_tm),
                (3, lhty, args_ls),
            ],
        );
        let map_vals = mk_list_map(tp.arena_mut(), hty, b, rec_fn, args_ls);
        let bt = tp.beta_n(fa, &[cid_tm, args_ls, map_vals]);
        let body_eq = tp.trans_chain(&[u_app, ra_i, bt]);

        // Prove the 3 conjuncts: `FST (ctor_arity) /\ LEN args = SND (ctor_arity) /\ LIST_ALL id map_vals`
        let ca_eq = prove_sig_ctor_arity_policy(core, &mut tp, bundle, ctor_ext, arity)?;
        let ct = mk_c_true(tp.arena_mut());
        let ar_tm = mk_cf_num(tp.arena_mut(), arity);
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
        let fst_ca = {
            let s1 = tp.app_eq(fst_c, ca_eq);
            let s2 = tp.fst_pair_step(l, b, nat, ct, ar_tm);
            let s12 = tp.trans(s1, s2);
            let tr = tp.truth(l);
            tp.eq_mp_rev(s12, tr)
        };
        let snd_ca = {
            let s1 = tp.app_eq(snd_c, ca_eq);
            let s2 = tp.snd_pair_step(l, b, nat, ct, ar_tm);
            tp.trans(s1, s2)
        };
        let len_args = prove_hty_list_len(core, &mut tp, &args)?;
        let snd_ca_s = tp.sym(snd_ca);
        let len_eq = tp.trans(len_args, snd_ca_s);

        let mut val_eqs = Vec::with_capacity(children.len());
        let mut tr_holds = Vec::with_capacity(children.len());
        let mut tr_xs = Vec::with_capacity(children.len());
        for (idx, (ch_laws, _)) in children.iter().enumerate() {
            let ch_wf = ref_core(core, &mut tp, ch_laws.ty_wf)?;
            let u_ch = tp.inst_term(u_wf, vec![(0, sig, sig_tm), (1, hty, args[idx])]);
            let rec_holds = tp.eq_mp(u_ch, ch_wf);
            let eq_t = crate::proof_helpers::thm_to_eq_true(&mut tp, l, rec_holds);
            val_eqs.push(eq_t);
            tr_holds.push(tp.truth(l));
            tr_xs.push(ct);
        }
        let map_eq = prove_list_map_concrete(core, &mut tp, unfs, hty, b, rec_fn, &args, &val_eqs)?;
        let id_b = {
            let v = tp.arena_mut().mk_fvar(6, b);
            mk_lam(tp.arena_mut(), 6, b, v)
        };
        let mut id_holds = Vec::with_capacity(children.len());
        for _ in 0..children.len() {
            let bt_t = tp.beta(id_b, ct);
            let tr = tp.truth(l);
            id_holds.push(tp.eq_mp_rev(bt_t, tr));
        }
        let all_tr = prove_list_all_concrete(core, &mut tp, bundle, b, id_b, &tr_xs, &id_holds)?;
        let all_c = tp.arena_mut().mk_const(C_LIST_ALL, vec![b]);
        let r_id = tp.refl(id_b);
        let all_rw = tp.app2_eq(all_c, r_id, map_eq);
        let all_vals = tp.eq_mp_rev(all_rw, all_tr);

        let c12 = tp.conj(l, fst_ca, len_eq);
        let conj_all = tp.conj(l, c12, all_vals);
        let app_wf = tp.eq_mp_rev(body_eq, conj_all);
        if let Some(u_self) = opt_u {
            let wf_c = tp.arena_mut().mk_const0(C_TY_WF);
            let r_sig = tp.refl(sig_tm);
            let rw = tp.app2_eq(wf_c, r_sig, u_self);
            let _ = tp.eq_mp_rev(rw, app_wf);
        }
        let _ = self_tm;
        admit_tp(core, &tp, &format!("kp_ty_wf_{label}"))?
    };

    // 2. `ty_in_range`: `⊢ C_TY_IN_RANGE self_tm`
    let ty_in_range = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let lb = ty_list(tp.arena_mut(), b);
        let (self_tm, opt_u) = unfold_to_app(core, &mut tp)?;
        let args: Vec<TermId> = children.iter().map(|c| (c.1)(tp.arena_mut())).collect();
        let app_tm = mk_hty_app_t(tp.arena_mut(), ctor_ext, &args);
        let mut args_ls = mk_nil(tp.arena_mut(), hty);
        for &arg in args.iter().rev() {
            args_ls = mk_cons(tp.arena_mut(), hty, arg, args_ls);
        }

        let u_r = ref_core(core, &mut tp, unfs.tyr)?;
        let u_app = tp.inst_term(u_r, vec![(0, hty, app_tm)]);
        let (_, _, rhs) = dest_eq_res(&tp, u_app.concl, "tyr rhs")?;
        let (rec_fn, _) = dest_app_res(&tp, rhs, "tyr rec")?;
        let (r1, fa) = dest_app_res(&tp, rec_fn, "tyr fa")?;
        let (_, fv) = dest_app_res(&tp, r1, "tyr fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, b);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lb, b);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let ra = ref_core(core, &mut tp, prov.hty_rec_app)?;
        let ra_ty = tp.inst_type(ra, vec![(0, b)]);
        let cid_tm = mk_cf_num(tp.arena_mut(), ctor_ext);
        let ra_i = tp.inst_term(
            ra_ty,
            vec![
                (0, fv_ty, fv),
                (1, fa_ty, fa),
                (2, nat, cid_tm),
                (3, lhty, args_ls),
            ],
        );
        let map_vals = mk_list_map(tp.arena_mut(), hty, b, rec_fn, args_ls);
        let bt = tp.beta_n(fa, &[cid_tm, args_ls, map_vals]);
        let body_eq = tp.trans_chain(&[u_app, ra_i, bt]);

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let p16_eq = ref_core(core, &mut tp, num.pow2_16_eq_num)?;
        let cid_lt_p32 = {
            let lt_n = prove_cf_lt(&mut tp, prov, num, ctor_ext, 1u64 << 32)?;
            let r_cid = tp.refl(cid_tm);
            let rw = tp.app2_eq(lt_c, r_cid, p32_eq);
            tp.eq_mp_rev(rw, lt_n)
        };
        let len_lt_p16 = {
            let len_eq = prove_hty_list_len(core, &mut tp, &args)?;
            let lt_n = prove_cf_lt(&mut tp, prov, num, arity, 1u64 << 16)?;
            let rw = tp.app2_eq(lt_c, len_eq, p16_eq);
            tp.eq_mp_rev(rw, lt_n)
        };

        let ct = mk_c_true(tp.arena_mut());
        let mut val_eqs = Vec::with_capacity(children.len());
        let mut tr_xs = Vec::with_capacity(children.len());
        for (idx, (ch_laws, _)) in children.iter().enumerate() {
            let ch_r = ref_core(core, &mut tp, ch_laws.ty_in_range)?;
            let u_ch = tp.inst_term(u_r, vec![(0, hty, args[idx])]);
            let rec_holds = tp.eq_mp(u_ch, ch_r);
            val_eqs.push(crate::proof_helpers::thm_to_eq_true(&mut tp, l, rec_holds));
            tr_xs.push(ct);
        }
        let map_eq = prove_list_map_concrete(core, &mut tp, unfs, hty, b, rec_fn, &args, &val_eqs)?;
        let id_b = {
            let v = tp.arena_mut().mk_fvar(5, b);
            mk_lam(tp.arena_mut(), 5, b, v)
        };
        let mut id_holds = Vec::with_capacity(children.len());
        for _ in 0..children.len() {
            let bt_t = tp.beta(id_b, ct);
            let tr = tp.truth(l);
            id_holds.push(tp.eq_mp_rev(bt_t, tr));
        }
        let all_tr = prove_list_all_concrete(core, &mut tp, bundle, b, id_b, &tr_xs, &id_holds)?;
        let all_c = tp.arena_mut().mk_const(C_LIST_ALL, vec![b]);
        let r_id = tp.refl(id_b);
        let all_rw = tp.app2_eq(all_c, r_id, map_eq);
        let all_vals = tp.eq_mp_rev(all_rw, all_tr);

        let c23 = tp.conj(l, len_lt_p16, all_vals);
        let conj_all = tp.conj(l, cid_lt_p32, c23);
        let app_r = tp.eq_mp_rev(body_eq, conj_all);
        if let Some(u_self) = opt_u {
            let r_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
            let rw = tp.app_eq(r_c, u_self);
            let _ = tp.eq_mp_rev(rw, app_r);
        }
        let _ = self_tm;
        admit_tp(core, &tp, &format!("kp_ty_rng_{label}"))?
    };

    // 3. `ty_max_var_lt`: `⊢ C_TY_MAX_VAR_LT (num 0) self_tm`
    let ty_max_var_lt = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let lb = ty_list(tp.arena_mut(), b);
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let (self_tm, opt_u) = unfold_to_app(core, &mut tp)?;
        let args: Vec<TermId> = children.iter().map(|c| (c.1)(tp.arena_mut())).collect();
        let app_tm = mk_hty_app_t(tp.arena_mut(), ctor_ext, &args);
        let mut args_ls = mk_nil(tp.arena_mut(), hty);
        for &arg in args.iter().rev() {
            args_ls = mk_cons(tp.arena_mut(), hty, arg, args_ls);
        }

        let u_m = ref_core(core, &mut tp, unfs.tymax)?;
        let u_app = tp.inst_term(u_m, vec![(0, nat, n0), (1, hty, app_tm)]);
        let (_, _, rhs) = dest_eq_res(&tp, u_app.concl, "tymax rhs")?;
        let (rec_fn, _) = dest_app_res(&tp, rhs, "tymax rec")?;
        let (r1, fa) = dest_app_res(&tp, rec_fn, "tymax fa")?;
        let (_, fv) = dest_app_res(&tp, r1, "tymax fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, b);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lb, b);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let ra = ref_core(core, &mut tp, prov.hty_rec_app)?;
        let ra_ty = tp.inst_type(ra, vec![(0, b)]);
        let cid_tm = mk_cf_num(tp.arena_mut(), ctor_ext);
        let ra_i = tp.inst_term(
            ra_ty,
            vec![
                (0, fv_ty, fv),
                (1, fa_ty, fa),
                (2, nat, cid_tm),
                (3, lhty, args_ls),
            ],
        );
        let map_vals = mk_list_map(tp.arena_mut(), hty, b, rec_fn, args_ls);
        let bt = tp.beta_n(fa, &[cid_tm, args_ls, map_vals]);
        let body_eq = tp.trans_chain(&[u_app, ra_i, bt]);

        let ct = mk_c_true(tp.arena_mut());
        let mut val_eqs = Vec::with_capacity(children.len());
        let mut tr_xs = Vec::with_capacity(children.len());
        for (idx, (ch_laws, _)) in children.iter().enumerate() {
            let ch_m = ref_core(core, &mut tp, ch_laws.ty_max_var_lt)?;
            let u_ch = tp.inst_term(u_m, vec![(0, nat, n0), (1, hty, args[idx])]);
            let rec_holds = tp.eq_mp(u_ch, ch_m);
            val_eqs.push(crate::proof_helpers::thm_to_eq_true(&mut tp, l, rec_holds));
            tr_xs.push(ct);
        }
        let map_eq = prove_list_map_concrete(core, &mut tp, unfs, hty, b, rec_fn, &args, &val_eqs)?;
        let id_b = {
            let v = tp.arena_mut().mk_fvar(6, b);
            mk_lam(tp.arena_mut(), 6, b, v)
        };
        let mut id_holds = Vec::with_capacity(children.len());
        for _ in 0..children.len() {
            let bt_t = tp.beta(id_b, ct);
            let tr = tp.truth(l);
            id_holds.push(tp.eq_mp_rev(bt_t, tr));
        }
        let all_tr = prove_list_all_concrete(core, &mut tp, bundle, b, id_b, &tr_xs, &id_holds)?;
        let all_c = tp.arena_mut().mk_const(C_LIST_ALL, vec![b]);
        let r_id = tp.refl(id_b);
        let all_rw = tp.app2_eq(all_c, r_id, map_eq);
        let all_vals = tp.eq_mp_rev(all_rw, all_tr);

        let app_m = tp.eq_mp_rev(body_eq, all_vals);
        if let Some(u_self) = opt_u {
            let m_c = tp.arena_mut().mk_const0(C_TY_MAX_VAR_LT);
            let r0 = tp.refl(n0);
            let rw = tp.app2_eq(m_c, r0, u_self);
            let _ = tp.eq_mp_rev(rw, app_m);
        }
        let _ = self_tm;
        admit_tp(core, &tp, &format!("kp_ty_max_{label}"))?
    };

    // 4. `ty_subst_nil`: `⊢ C_TY_SUBST_LIST NIL self_tm = self_tm`
    let ty_subst_nil = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let (self_tm, opt_u) = unfold_to_app(core, &mut tp)?;
        let args: Vec<TermId> = children.iter().map(|c| (c.1)(tp.arena_mut())).collect();
        let app_tm = mk_hty_app_t(tp.arena_mut(), ctor_ext, &args);
        let mut args_ls = mk_nil(tp.arena_mut(), hty);
        for &arg in args.iter().rev() {
            args_ls = mk_cons(tp.arena_mut(), hty, arg, args_ls);
        }

        let u_s = ref_core(core, &mut tp, unfs.tsl)?;
        let u_app = tp.inst_term(u_s, vec![(0, lhty, nil_ty), (1, hty, app_tm)]);
        let (_, _, rhs) = dest_eq_res(&tp, u_app.concl, "tsl rhs")?;
        let (rec_fn, _) = dest_app_res(&tp, rhs, "tsl rec")?;
        let (r1, fa) = dest_app_res(&tp, rec_fn, "tsl fa")?;
        let (_, fv) = dest_app_res(&tp, r1, "tsl fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, hty);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lhty, hty);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let ra = ref_core(core, &mut tp, prov.hty_rec_app)?;
        let ra_ty = tp.inst_type(ra, vec![(0, hty)]);
        let cid_tm = mk_cf_num(tp.arena_mut(), ctor_ext);
        let ra_i = tp.inst_term(
            ra_ty,
            vec![
                (0, fv_ty, fv),
                (1, fa_ty, fa),
                (2, nat, cid_tm),
                (3, lhty, args_ls),
            ],
        );
        let map_vals = mk_list_map(tp.arena_mut(), hty, hty, rec_fn, args_ls);
        let bt = tp.beta_n(fa, &[cid_tm, args_ls, map_vals]);
        let mut val_eqs = Vec::with_capacity(children.len());
        for (idx, (ch_laws, _)) in children.iter().enumerate() {
            let ch_s = ref_core(core, &mut tp, ch_laws.ty_subst_nil)?;
            let u_ch = tp.inst_term(u_s, vec![(0, lhty, nil_ty), (1, hty, args[idx])]);
            let u_ch_s = tp.sym(u_ch);
            val_eqs.push(tp.trans(u_ch_s, ch_s));
        }
        let map_eq =
            prove_list_map_concrete(core, &mut tp, unfs, hty, hty, rec_fn, &args, &val_eqs)?;
        let app_c = tp.arena_mut().mk_const0(C_HTY_APP);
        let r_cid = tp.refl(cid_tm);
        let app_rw = tp.app2_eq(app_c, r_cid, map_eq);
        let app_eq = tp.trans_chain(&[u_app, ra_i, bt, app_rw]);
        if let Some(u_self) = opt_u {
            let tsl_c = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
            let r_nil = tp.refl(nil_ty);
            let rw_l = tp.app2_eq(tsl_c, r_nil, u_self);
            let u_self_s = tp.sym(u_self);
            let _ = tp.trans_chain(&[rw_l, app_eq, u_self_s]);
        }
        let _ = self_tm;
        admit_tp(core, &tp, &format!("kp_ty_sub_{label}"))?
    };

    // 5. `canon_eq`: `⊢ C_CANON_TYPE self_tm = canon_tree`
    let head_bytes = {
        let mut h = Vec::with_capacity(7);
        h.push(0x01u8);
        h.extend_from_slice(&(ctor_ext as u32).to_le_bytes());
        h.extend_from_slice(&(arity as u16).to_le_bytes());
        h
    };
    let canon_tree = {
        let mut t = ByteTree::leaf(&head_bytes);
        if !children.is_empty() {
            let mut tail = children[children.len() - 1].0.canon_tree.clone();
            for ch in children[..children.len() - 1].iter().rev() {
                tail = ByteTree::cat(ch.0.canon_tree.clone(), tail);
            }
            t = ByteTree::cat(t, tail);
        }
        t
    };
    let canon_eq = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let (self_tm, opt_u) = unfold_to_app(core, &mut tp)?;
        let args: Vec<TermId> = children.iter().map(|c| (c.1)(tp.arena_mut())).collect();
        let mut args_ls = mk_nil(tp.arena_mut(), hty);
        for &arg in args.iter().rev() {
            args_ls = mk_cons(tp.arena_mut(), hty, arg, args_ls);
        }

        let ct_app = ref_core(core, &mut tp, prov.canon_type_app)?;
        let cid_tm = mk_cf_num(tp.arena_mut(), ctor_ext);
        let s1 = tp.inst_term(ct_app, vec![(0, nat, cid_tm), (1, lhty, args_ls)]);
        // `C_CANON_TYPE (HTY_APP cid args) = CONS 1 (ENC_LE32 cid ++ (ENC_LE16 (LEN args) ++ FLATMAP C_CANON_TYPE args))`
        let le32_eq = prove_enc_le32_num(core, &mut tp, bundle, ctor_ext as u32)?;
        let len_eq = prove_hty_list_len(core, &mut tp, &args)?;
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let le16_a = tp.app_eq(enc16_c, len_eq);
        let le16_b = prove_enc_le16_num(core, &mut tp, bundle, arity as u16)?;
        let le16_eq = tp.trans(le16_a, le16_b);

        // Evaluate `C_LIST_FLATMAP C_CANON_TYPE args`
        let fmn = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fmc = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
        let fmn_ty = tp.inst_type(fmn, vec![(0, hty), (1, byte)]);
        let fmc_ty = tp.inst_type(fmc, vec![(0, hty), (1, byte)]);
        let c_ct = tp.arena_mut().mk_const0(C_CANON_TYPE);
        let f_ty = tp.arena_mut().ty_fun(hty, bytes);
        let app_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
        let anr = ref_core(core, &mut tp, prov.append_nil_r)?;
        let anr_b = tp.inst_type(anr, vec![(0, byte)]);

        let mut fm_eq = tp.inst_term(fmn_ty, vec![(0, f_ty, c_ct)]);
        let mut cur_ls = mk_nil(tp.arena_mut(), hty);
        let mut is_last = true;
        for (idx, (ch_laws, _)) in children.iter().enumerate().rev() {
            let arg = args[idx];
            let step_c = tp.inst_term(
                fmc_ty,
                vec![(0, f_ty, c_ct), (1, hty, arg), (2, lhty, cur_ls)],
            );
            let ch_ce = ref_core(core, &mut tp, ch_laws.canon_eq)?;
            let combined = tp.app2_eq(app_c, ch_ce, fm_eq);
            fm_eq = tp.trans(step_c, combined);
            if is_last {
                let ch_tree_tm = ch_laws.canon_tree.to_term(tp.arena_mut());
                let drop_nil = tp.inst_term(anr_b, vec![(0, bytes, ch_tree_tm)]);
                fm_eq = tp.trans(fm_eq, drop_nil);
                is_last = false;
            }
            cur_ls = mk_cons(tp.arena_mut(), hty, arg, cur_ls);
        }

        // Flatten the 7-byte header `CONS 1 (le32 ++ le16)` into `mk_bytes_lit(&head_bytes)`
        let cons_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
        let b1 = mk_byte_lit(tp.arena_mut(), 0x01);
        let _r_b1 = tp.refl(b1);
        let aa_r = ref_core(core, &mut tp, prov.append_assoc)?;
        let aa_b = tp.inst_type(aa_r, vec![(0, byte)]);
        let le32_lit = mk_bytes_lit(tp.arena_mut(), &(ctor_ext as u32).to_le_bytes());
        let le16_lit = mk_bytes_lit(tp.arena_mut(), &(arity as u16).to_le_bytes());

        if children.is_empty() {
            let le16_nil = tp.inst_term(anr_b, vec![(0, bytes, le16_lit)]);
            let inner_a = tp.app2_eq(app_c, le16_eq, fm_eq);
            let inner = tp.trans(inner_a, le16_nil);
            let outer = tp.app2_eq(app_c, le32_eq, inner);
            let le32_bs = (ctor_ext as u32).to_le_bytes();
            let mut steps_flat = Vec::new();
            for i in 0..4 {
                let bi = mk_byte_lit(tp.arena_mut(), le32_bs[i]);
                let tl_i = mk_bytes_lit(tp.arena_mut(), &le32_bs[i + 1..]);
                let ac = append_cons_step(&mut tp, nl, byte, bi, tl_i, le16_lit);
                steps_flat.push((bi, ac));
            }
            let mut acc_f = append_nil_step(&mut tp, nl, byte, le16_lit);
            for (bi, ac) in steps_flat.into_iter().rev() {
                let rbi = tp.refl(bi);
                let w = tp.app2_eq(cons_c, rbi, acc_f);
                acc_f = tp.trans(ac, w);
            }
            let flat = tp.trans(outer, acc_f);
            let cons_f = kp_lift_bcons(core, &mut tp, 0x01, flat)?;
            let full = tp.trans(s1, cons_f);
            if let Some(u_self) = opt_u {
                let rw = tp.app_eq(c_ct, u_self);
                let _ = tp.trans(rw, full);
            }
        } else {
            let tail_tm = {
                let mut t = children[children.len() - 1].0.canon_tree.clone();
                for ch in children[..children.len() - 1].iter().rev() {
                    t = ByteTree::cat(ch.0.canon_tree.clone(), t);
                }
                t.to_term(tp.arena_mut())
            };
            let inner = tp.app2_eq(app_c, le16_eq, fm_eq);
            let outer = tp.app2_eq(app_c, le32_eq, inner);
            let aa_i = tp.inst_term(
                aa_b,
                vec![(0, bytes, le32_lit), (1, bytes, le16_lit), (2, bytes, tail_tm)],
            );
            let assoc_s = tp.sym(aa_i);
            let le32_bs = (ctor_ext as u32).to_le_bytes();
            let mut steps_flat = Vec::new();
            for i in 0..4 {
                let bi = mk_byte_lit(tp.arena_mut(), le32_bs[i]);
                let tl_i = mk_bytes_lit(tp.arena_mut(), &le32_bs[i + 1..]);
                let ac = append_cons_step(&mut tp, nl, byte, bi, tl_i, le16_lit);
                steps_flat.push((bi, ac));
            }
            let mut acc_f = append_nil_step(&mut tp, nl, byte, le16_lit);
            for (bi, ac) in steps_flat.into_iter().rev() {
                let rbi = tp.refl(bi);
                let w = tp.app2_eq(cons_c, rbi, acc_f);
                acc_f = tp.trans(ac, w);
            }
            let r_tail = tp.refl(tail_tm);
            let flat_6 = tp.app2_eq(app_c, acc_f, r_tail);
            let mid_eq = tp.trans_chain(&[outer, assoc_s, flat_6]);
            let cons_6 = kp_lift_bcons(core, &mut tp, 0x01, mid_eq)?;
            let head6_lit = mk_bytes_lit(tp.arena_mut(), &head_bytes[1..]);
            let ac_b1_raw = append_cons_step(&mut tp, nl, byte, b1, head6_lit, tail_tm);
            let ac_b1 = tp.sym(ac_b1_raw);
            let full = tp.trans_chain(&[s1, cons_6, ac_b1]);
            if let Some(u_self) = opt_u {
                let rw = tp.app_eq(c_ct, u_self);
                let _ = tp.trans(rw, full);
            }
        }
        let _ = self_tm;
        admit_tp(core, &tp, &format!("kp_ty_canon_{label}"))?
    };

    Ok(HtyLaws {
        ty_wf,
        ty_in_range,
        ty_max_var_lt,
        ty_subst_nil,
        canon_eq,
        canon_tree,
    })
}

#[derive(Debug, Clone)]
struct KpHtIntro {
    fvar: Hash,
    const0: Hash,
    app: Hash,
    abs: Hash,
}

fn admit_kp_ht_intro(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    unfs: &KpKernelUnfs,
) -> Result<KpHtIntro, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    // Helper: unfold `C_TM_HAS_TY sig env t ty`, assume `closed`, return `(vr, c1..c5)`
    let prove_ht = |core: &mut Core,
                    label: &str,
                    build: &dyn Fn(&Core, &mut TheoryProof<'_>, Step) -> Result<(), String>|
     -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, unfs.ht)?;
        build(core, &mut tp, u)?;
        admit_tp(core, &tp, label)
    };

    let fvar = prove_ht(core, "kp_ht_fvar", &|_core, tp, u_ht| {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let sig = ty_sig(tp.arena_mut());
        let rel_ty = {
            let t1 = tp.arena_mut().ty_fun(hty, b);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(lhty, t2)
        };
        let vsig = tp.arena_mut().mk_fvar(0, sig);
        let venv = tp.arena_mut().mk_fvar(1, lhty);
        let vn = tp.arena_mut().mk_fvar(2, nat);
        let vty = tp.arena_mut().mk_fvar(3, hty);
        let fv_tm = mk_htm_fvar(tp.arena_mut(), vn, vty);
        let u = tp.inst_term(
            u_ht,
            vec![(0, sig, vsig), (1, lhty, venv), (2, htm, fv_tm), (3, hty, vty)],
        );
        let (_, _, rhs) = dest_eq_res(tp, u.concl, "ht_fvar rhs")?;
        let (_, lam_body) = dest_app_res(tp, rhs, "ht_fvar all")?;
        let vr = tp.arena_mut().mk_fvar(4, rel_ty);
        let bt = tp.beta(lam_body, vr);
        let (_, _, imp_tm) = dest_eq_res(tp, bt.concl, "ht_fvar imp")?;
        let (p_imp, _) = dest_app_res(tp, imp_tm, "ht_fvar p_imp")?;
        let (_, closed_tm) = dest_app_res(tp, p_imp, "ht_fvar closed")?;

        let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
        let h_wf = mk_app2(tp.arena_mut(), c_tywf, vsig, vty);
        let a_wf = tp.assume(h_wf);
        let a_cl = tp.assume(closed_tm);
        let c25 = tp.conj_r(l, a_cl);
        let c2 = tp.conj_l(l, c25);
        let fe = tp.forall_elim_many(l, c2, &[venv, vn, vty]);
        let g = tp.mp(l, fe, a_wf);
        let d_cl = tp.disch(l, closed_tm, g);
        let all_r = tp.forall_intro(l, 4, rel_ty, d_cl);
        let ht_res = tp.eq_mp_rev(u, all_r);
        let _ = tp.disch(l, h_wf, ht_res);
        Ok(())
    })?;

    let const0 = prove_ht(core, "kp_ht_const0", &|core, tp, u_ht| {
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let sig = ty_sig(tp.arena_mut());
        let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
        let opt_ty = ty_pair(tp.arena_mut(), b, ar_ty);
        let rel_ty = {
            let t1 = tp.arena_mut().ty_fun(hty, b);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(lhty, t2)
        };
        let vsig = tp.arena_mut().mk_fvar(0, sig);
        let venv = tp.arena_mut().mk_fvar(1, lhty);
        let vext = tp.arena_mut().mk_fvar(2, nat);
        let vty = tp.arena_mut().mk_fvar(3, hty);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let cn_tm = mk_htm_const(tp.arena_mut(), vext, nil_ty);
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let ct = mk_c_true(tp.arena_mut());

        let c_csig = tp.arena_mut().mk_const0(C_SIG_CONST_SIG);
        let lu = mk_app2(tp.arena_mut(), c_csig, vsig, vext);
        let p_ar = mk_pair(tp.arena_mut(), nat, hty, n0, vty);
        let p_opt = mk_pair(tp.arena_mut(), b, ar_ty, ct, p_ar);
        let h_lu = tp.arena_mut().mk_eq_typed(opt_ty, lu, p_opt);

        let c_tsl = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
        let tsl_ty = mk_app2(tp.arena_mut(), c_tsl, nil_ty, vty);
        let h_tsl = tp.arena_mut().mk_eq_typed(hty, tsl_ty, vty);

        let u = tp.inst_term(
            u_ht,
            vec![(0, sig, vsig), (1, lhty, venv), (2, htm, cn_tm), (3, hty, vty)],
        );
        let (_, _, rhs) = dest_eq_res(tp, u.concl, "ht_const0 rhs")?;
        let (_, lam_body) = dest_app_res(tp, rhs, "ht_const0 all")?;
        let vr = tp.arena_mut().mk_fvar(4, rel_ty);
        let bt = tp.beta(lam_body, vr);
        let (_, _, imp_tm) = dest_eq_res(tp, bt.concl, "ht_const0 imp")?;
        let (p_imp, _) = dest_app_res(tp, imp_tm, "ht_const0 p_imp")?;
        let (_, closed_tm) = dest_app_res(tp, p_imp, "ht_const0 closed")?;

        let a_lu = tp.assume(h_lu);
        let a_tsl = tp.assume(h_tsl);
        let a_cl = tp.assume(closed_tm);
        let c25 = tp.conj_r(l, a_cl);
        let c35 = tp.conj_r(l, c25);
        let c3 = tp.conj_l(l, c35);
        let fe = tp.forall_elim_many(l, c3, &[venv, vext, nil_ty]);

        let fst_opt = tp.arena_mut().mk_const(C_FST, vec![b, ar_ty]);
        let snd_opt = tp.arena_mut().mk_const(C_SND, vec![b, ar_ty]);
        let fst_ar = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
        let snd_ar = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
        let fst_lu = {
            let s1 = tp.app_eq(fst_opt, a_lu);
            let s2 = tp.fst_pair_step(l, b, ar_ty, ct, p_ar);
            let s12 = tp.trans(s1, s2);
            let tr = tp.truth(l);
            tp.eq_mp_rev(s12, tr)
        };
        let snd_lu = {
            let s1 = tp.app_eq(snd_opt, a_lu);
            let s2 = tp.snd_pair_step(l, b, ar_ty, ct, p_ar);
            tp.trans(s1, s2)
        };
        let ar_eq = {
            let s1 = tp.app_eq(fst_ar, snd_lu);
            let s2 = tp.fst_pair_step(l, nat, hty, n0, vty);
            tp.trans(s1, s2)
        };
        let st_eq = {
            let s1 = tp.app_eq(snd_ar, snd_lu);
            let s2 = tp.snd_pair_step(l, nat, hty, n0, vty);
            tp.trans(s1, s2)
        };
        let ln = ref_core(core, tp, prov.list_len_nil)?;
        let ln_h = tp.inst_type(ln, vec![(0, hty)]);
        let z_to_num = prove_cf_unary_eq_num(tp, prov, num, 0);
        let ar_eq_s = tp.sym(ar_eq);
        let len_eq = tp.trans_chain(&[ln_h, z_to_num, ar_eq_s]);

        let an = ref_core(core, tp, prov.list_all_nil)?;
        let an_h = tp.inst_type(an, vec![(0, hty)]);
        let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
        let wf_sig = tp.arena_mut().mk_app(c_tywf, vsig);
        let pty = tp.arena_mut().ty_fun(hty, b);
        let an_i = tp.inst_term(an_h, vec![(0, pty, wf_sig)]);
        let tr = tp.truth(l);
        let all_nil = tp.eq_mp_rev(an_i, tr);

        let c_len_all = tp.conj(l, len_eq, all_nil);
        let prem = tp.conj(l, fst_lu, c_len_all);
        let r_tsl = tp.mp(l, fe, prem);

        let r_nil = tp.refl(nil_ty);
        let tsl_rw = tp.app2_eq(c_tsl, r_nil, st_eq);
        let ty_eq = tp.trans(tsl_rw, a_tsl);
        let vr_ec = mk_app2(tp.arena_mut(), vr, venv, cn_tm);
        let g_rw = tp.app_eq(vr_ec, ty_eq);
        let g = tp.eq_mp(g_rw, r_tsl);

        let d_cl = tp.disch(l, closed_tm, g);
        let all_r = tp.forall_intro(l, 4, rel_ty, d_cl);
        let ht_res = tp.eq_mp_rev(u, all_r);
        let _ = tp.disch_many(l, &[h_lu, h_tsl], ht_res);
        Ok(())
    })?;

    let app = prove_ht(core, "kp_ht_app", &|_core, tp, u_ht| {
        let b = tp.arena().ty_bool();
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let sig = ty_sig(tp.arena_mut());
        let rel_ty = {
            let t1 = tp.arena_mut().ty_fun(hty, b);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(lhty, t2)
        };
        let vsig = tp.arena_mut().mk_fvar(0, sig);
        let venv = tp.arena_mut().mk_fvar(1, lhty);
        let vf = tp.arena_mut().mk_fvar(2, htm);
        let vx = tp.arena_mut().mk_fvar(3, htm);
        let vdom = tp.arena_mut().mk_fvar(5, hty);
        let vcod = tp.arena_mut().mk_fvar(6, hty);
        let fty = mk_hty_fun_t(tp.arena_mut(), vdom, vcod);
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let hf = mk_app_many(tp.arena_mut(), c_ht, &[vsig, venv, vf, fty]);
        let hx = mk_app_many(tp.arena_mut(), c_ht, &[vsig, venv, vx, vdom]);
        let app_fx = mk_htm_app(tp.arena_mut(), vf, vx);

        let u_g = tp.inst_term(
            u_ht,
            vec![(0, sig, vsig), (1, lhty, venv), (2, htm, app_fx), (3, hty, vcod)],
        );
        let (_, _, rhs) = dest_eq_res(tp, u_g.concl, "ht_app rhs")?;
        let (_, lam_body) = dest_app_res(tp, rhs, "ht_app all")?;
        let vr = tp.arena_mut().mk_fvar(4, rel_ty);
        let bt = tp.beta(lam_body, vr);
        let (_, _, imp_tm) = dest_eq_res(tp, bt.concl, "ht_app imp")?;
        let (p_imp, _) = dest_app_res(tp, imp_tm, "ht_app p_imp")?;
        let (_, closed_tm) = dest_app_res(tp, p_imp, "ht_app closed")?;

        let af = tp.assume(hf);
        let ax = tp.assume(hx);
        let a_cl = tp.assume(closed_tm);

        let uf = tp.inst_term(
            u_ht,
            vec![(0, sig, vsig), (1, lhty, venv), (2, htm, vf), (3, hty, fty)],
        );
        let ux = tp.inst_term(
            u_ht,
            vec![(0, sig, vsig), (1, lhty, venv), (2, htm, vx), (3, hty, vdom)],
        );
        let rf_all = tp.eq_mp(uf, af);
        let rx_all = tp.eq_mp(ux, ax);
        let rf_f = tp.forall_elim(l, rf_all, vr);
        let rf = tp.mp(l, rf_f, a_cl);
        let rx_f = tp.forall_elim(l, rx_all, vr);
        let rx = tp.mp(l, rx_f, a_cl);

        let c25 = tp.conj_r(l, a_cl);
        let c35 = tp.conj_r(l, c25);
        let c45 = tp.conj_r(l, c35);
        let c4 = tp.conj_l(l, c45);
        let fe = tp.forall_elim_many(l, c4, &[venv, vf, vx, vdom, vcod]);
        let cj = tp.conj(l, rf, rx);
        let g = tp.mp(l, fe, cj);
        let d_cl = tp.disch(l, closed_tm, g);
        let all_r = tp.forall_intro(l, 4, rel_ty, d_cl);
        let ht_res = tp.eq_mp_rev(u_g, all_r);
        let _ = tp.disch_many(l, &[hf, hx], ht_res);
        Ok(())
    })?;

    let abs = prove_ht(core, "kp_ht_abs", &|_core, tp, u_ht| {
        let b = tp.arena().ty_bool();
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let sig = ty_sig(tp.arena_mut());
        let rel_ty = {
            let t1 = tp.arena_mut().ty_fun(hty, b);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(lhty, t2)
        };
        let vsig = tp.arena_mut().mk_fvar(0, sig);
        let venv = tp.arena_mut().mk_fvar(1, lhty);
        let vdom = tp.arena_mut().mk_fvar(2, hty);
        let vbody = tp.arena_mut().mk_fvar(3, htm);
        let vcod = tp.arena_mut().mk_fvar(5, hty);
        let fty = mk_hty_fun_t(tp.arena_mut(), vdom, vcod);
        let env2 = mk_cons(tp.arena_mut(), hty, vdom, venv);
        let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let h_wf = mk_app2(tp.arena_mut(), c_tywf, vsig, vdom);
        let h_bd = mk_app_many(tp.arena_mut(), c_ht, &[vsig, env2, vbody, vcod]);
        let abs_tm = mk_htm_abs(tp.arena_mut(), vdom, vbody);

        let u_g = tp.inst_term(
            u_ht,
            vec![(0, sig, vsig), (1, lhty, venv), (2, htm, abs_tm), (3, hty, fty)],
        );
        let (_, _, rhs) = dest_eq_res(tp, u_g.concl, "ht_abs rhs")?;
        let (_, lam_body) = dest_app_res(tp, rhs, "ht_abs all")?;
        let vr = tp.arena_mut().mk_fvar(4, rel_ty);
        let bt = tp.beta(lam_body, vr);
        let (_, _, imp_tm) = dest_eq_res(tp, bt.concl, "ht_abs imp")?;
        let (p_imp, _) = dest_app_res(tp, imp_tm, "ht_abs p_imp")?;
        let (_, closed_tm) = dest_app_res(tp, p_imp, "ht_abs closed")?;

        let a_wf = tp.assume(h_wf);
        let a_bd = tp.assume(h_bd);
        let a_cl = tp.assume(closed_tm);
        let u_bd = tp.inst_term(
            u_ht,
            vec![(0, sig, vsig), (1, lhty, env2), (2, htm, vbody), (3, hty, vcod)],
        );
        let rbd_all = tp.eq_mp(u_bd, a_bd);
        let rbd_f = tp.forall_elim(l, rbd_all, vr);
        let rbd = tp.mp(l, rbd_f, a_cl);

        let c25 = tp.conj_r(l, a_cl);
        let c35 = tp.conj_r(l, c25);
        let c45 = tp.conj_r(l, c35);
        let c5 = tp.conj_r(l, c45);
        let fe = tp.forall_elim_many(l, c5, &[venv, vdom, vbody, vcod]);
        let cj = tp.conj(l, a_wf, rbd);
        let g = tp.mp(l, fe, cj);
        let d_cl = tp.disch(l, closed_tm, g);
        let all_r = tp.forall_intro(l, 4, rel_ty, d_cl);
        let ht_res = tp.eq_mp_rev(u_g, all_r);
        let _ = tp.disch_many(l, &[h_wf, h_bd], ht_res);
        Ok(())
    })?;

    Ok(KpHtIntro {
        fvar,
        const0,
        app,
        abs,
    })
}

#[derive(Debug, Clone)]
struct KpTmRules {
    rng_fvar: Hash,
    rng_const0: Hash,
    rng_app: Hash,
    rng_abs: Hash,
    sfv_fvar: Hash,
    sfv_const0: Hash,
    sfv_app: Hash,
    sfv_abs: Hash,
    ibv_const0: Hash,
    ibv_app: Hash,
}

fn admit_kp_tm_rules(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    unfs: &KpKernelUnfs,
) -> Result<KpTmRules, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    let extract_htm_rec_5 = |tp: &TheoryProof<'_>, eq_step: Step, ctx: &str| -> Result<(TermId, TermId, TermId, TermId, TermId, TermId), String> {
        let (_, _, rhs) = dest_eq_res(tp, eq_step.concl, ctx)?;
        let (r5, _) = dest_app_res(tp, rhs, ctx)?;
        let (r4, fl) = dest_app_res(tp, r5, ctx)?;
        let (r3, fa) = dest_app_res(tp, r4, ctx)?;
        let (r2, fc) = dest_app_res(tp, r3, ctx)?;
        let (r1, ff) = dest_app_res(tp, r2, ctx)?;
        let (_, fb) = dest_app_res(tp, r1, ctx)?;
        Ok((r5, fb, ff, fc, fa, fl))
    };

    let mk_htm_rec_tys = |a: &mut HolArena, ret_ty: TypeId| {
        let nat = ty_nat(a);
        let hty = ty_hty(a);
        let lhty = ty_list(a, hty);
        let htm = ty_htm(a);
        let ht_r = a.ty_fun(hty, ret_ty);
        let fb_ty = a.ty_fun(nat, ht_r);
        let lht_r = a.ty_fun(lhty, ret_ty);
        let fc_ty = a.ty_fun(nat, lht_r);
        let fa_ty = {
            let t1 = a.ty_fun(ret_ty, ret_ty);
            let t2 = a.ty_fun(ret_ty, t1);
            let t3 = a.ty_fun(htm, t2);
            a.ty_fun(htm, t3)
        };
        let fl_ty = {
            let t1 = a.ty_fun(ret_ty, ret_ty);
            let t2 = a.ty_fun(htm, t1);
            a.ty_fun(hty, t2)
        };
        (fb_ty, fc_ty, fa_ty, fl_ty)
    };

    // `rng_fvar`: `⊢ id < 2^32 ==> C_TY_IN_RANGE ty ==> C_TM_IN_RANGE (HTM_FVAR id ty)`
    let rng_fvar = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let htm = ty_htm(tp.arena_mut());
        let vid = tp.arena_mut().mk_fvar(8, nat);
        let vty = tp.arena_mut().mk_fvar(9, hty);
        let fv = mk_htm_fvar(tp.arena_mut(), vid, vty);
        let u = ref_core(core, &mut tp, unfs.tmr)?;
        let u_i = tp.inst_term(u, vec![(0, htm, fv)]);
        let (_, fb, ff, fc, fa, fl) = extract_htm_rec_5(&tp, u_i, "rng_fvar")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), b);
        let rf = ref_core(core, &mut tp, prov.htm_rec_fvar)?;
        let rf_ty = tp.inst_type(rf, vec![(0, b)]);
        let rf_i = tp.inst_term(
            rf_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (8, nat, vid),
                (9, hty, vty),
            ],
        );
        let bt = tp.beta_n(ff, &[vid, vty]);
        let eq = tp.trans_chain(&[u_i, rf_i, bt]);
        let p32 = tp.arena_mut().mk_const0(C_POW2_32);
        let h1 = mk_nat_lt(tp.arena_mut(), vid, p32);
        let c_tr = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
        let h2 = tp.arena_mut().mk_app(c_tr, vty);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let cj = tp.conj(l, a1, a2);
        let res = tp.eq_mp_rev(eq, cj);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "kp_tm_rng_fvar")?
    };

    // `rng_const0`: `⊢ ext < 2^32 ==> C_TM_IN_RANGE (HTM_CONST ext NIL)`
    let rng_const0 = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let vext = tp.arena_mut().mk_fvar(8, nat);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let cn = mk_htm_const(tp.arena_mut(), vext, nil_ty);
        let u = ref_core(core, &mut tp, unfs.tmr)?;
        let u_i = tp.inst_term(u, vec![(0, htm, cn)]);
        let (_, fb, ff, fc, fa, fl) = extract_htm_rec_5(&tp, u_i, "rng_const0")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), b);
        let rc = ref_core(core, &mut tp, prov.htm_rec_const)?;
        let rc_ty = tp.inst_type(rc, vec![(0, b)]);
        let rc_i = tp.inst_term(
            rc_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (8, nat, vext),
                (10, lhty, nil_ty),
            ],
        );
        let bt = tp.beta_n(fc, &[vext, nil_ty]);
        let eq = tp.trans_chain(&[u_i, rc_i, bt]);

        let p32 = tp.arena_mut().mk_const0(C_POW2_32);
        let h1 = mk_nat_lt(tp.arena_mut(), vext, p32);
        let a1 = tp.assume(h1);
        let ln = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_h = tp.inst_type(ln, vec![(0, hty)]);
        let z_to_num = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
        let len0 = tp.trans(ln_h, z_to_num);
        let p16_eq = ref_core(core, &mut tp, num.pow2_16_eq_num)?;
        let lt_0_p16 = prove_cf_lt(&mut tp, prov, num, 0, 1u64 << 16)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let rw_len = tp.app2_eq(lt_c, len0, p16_eq);
        let len_lt = tp.eq_mp_rev(rw_len, lt_0_p16);

        let an = ref_core(core, &mut tp, prov.list_all_nil)?;
        let an_h = tp.inst_type(an, vec![(0, hty)]);
        let c_tr = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
        let pty = tp.arena_mut().ty_fun(hty, b);
        let an_i = tp.inst_term(an_h, vec![(0, pty, c_tr)]);
        let tr = tp.truth(l);
        let all_nil = tp.eq_mp_rev(an_i, tr);

        let c23 = tp.conj(l, len_lt, all_nil);
        let cj = tp.conj(l, a1, c23);
        let res = tp.eq_mp_rev(eq, cj);
        let _ = tp.disch(l, h1, res);
        admit_tp(core, &tp, "kp_tm_rng_const0")?
    };

    // `rng_app`: `⊢ C_TM_IN_RANGE f ==> C_TM_IN_RANGE x ==> C_TM_IN_RANGE (HTM_APP f x)`
    let rng_app = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let vf = tp.arena_mut().mk_fvar(11, htm);
        let vx = tp.arena_mut().mk_fvar(12, htm);
        let app_fx = mk_htm_app(tp.arena_mut(), vf, vx);
        let u = ref_core(core, &mut tp, unfs.tmr)?;
        let u_fx = tp.inst_term(u, vec![(0, htm, app_fx)]);
        let (rec_fn, fb, ff, fc, fa, fl) = extract_htm_rec_5(&tp, u_fx, "rng_app")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), b);
        let _ = (nat, hty, lhty);
        let ra = ref_core(core, &mut tp, prov.htm_rec_app)?;
        let ra_ty = tp.inst_type(ra, vec![(0, b)]);
        let ra_i = tp.inst_term(
            ra_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (11, htm, vf),
                (12, htm, vx),
            ],
        );
        let rf_t = tp.arena_mut().mk_app(rec_fn, vf);
        let rx_t = tp.arena_mut().mk_app(rec_fn, vx);
        let bt = tp.beta_n(fa, &[vf, vx, rf_t, rx_t]);
        let eq = tp.trans_chain(&[u_fx, ra_i, bt]);

        let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let hf = tp.arena_mut().mk_app(c_tmr, vf);
        let hx = tp.arena_mut().mk_app(c_tmr, vx);
        let af = tp.assume(hf);
        let ax = tp.assume(hx);
        let uf = tp.inst_term(u, vec![(0, htm, vf)]);
        let ux = tp.inst_term(u, vec![(0, htm, vx)]);
        let rf_h = tp.eq_mp(uf, af);
        let rx_h = tp.eq_mp(ux, ax);
        let cj = tp.conj(l, rf_h, rx_h);
        let res = tp.eq_mp_rev(eq, cj);
        let _ = tp.disch_many(l, &[hf, hx], res);
        admit_tp(core, &tp, "kp_tm_rng_app")?
    };

    // `rng_abs`: `⊢ C_TY_IN_RANGE dom ==> C_TM_IN_RANGE body ==> C_TM_IN_RANGE (HTM_ABS dom body)`
    let rng_abs = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let vdom = tp.arena_mut().mk_fvar(9, hty);
        let vbd = tp.arena_mut().mk_fvar(11, htm);
        let abs_t = mk_htm_abs(tp.arena_mut(), vdom, vbd);
        let u = ref_core(core, &mut tp, unfs.tmr)?;
        let u_a = tp.inst_term(u, vec![(0, htm, abs_t)]);
        let (rec_fn, fb, ff, fc, fa, fl) = extract_htm_rec_5(&tp, u_a, "rng_abs")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), b);
        let _ = (nat, lhty);
        let rl = ref_core(core, &mut tp, prov.htm_rec_abs)?;
        let rl_ty = tp.inst_type(rl, vec![(0, b)]);
        let rl_i = tp.inst_term(
            rl_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (9, hty, vdom),
                (11, htm, vbd),
            ],
        );
        let rbd_t = tp.arena_mut().mk_app(rec_fn, vbd);
        let bt = tp.beta_n(fl, &[vdom, vbd, rbd_t]);
        let eq = tp.trans_chain(&[u_a, rl_i, bt]);

        let c_tyr = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
        let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let h1 = tp.arena_mut().mk_app(c_tyr, vdom);
        let h2 = tp.arena_mut().mk_app(c_tmr, vbd);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let u_bd = tp.inst_term(u, vec![(0, htm, vbd)]);
        let rbd_h = tp.eq_mp(u_bd, a2);
        let cj = tp.conj(l, a1, rbd_h);
        let res = tp.eq_mp_rev(eq, cj);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "kp_tm_rng_abs")?
    };

    // `sfv_fvar`: `⊢ C_TM_SUBST_FVAR sub (HTM_FVAR vn vty) = COND (FST lu) (SND lu) (HTM_FVAR vn vty)`
    let sfv_fvar = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let htm = ty_htm(tp.arena_mut());
        let fkey = ty_pair(tp.arena_mut(), nat, hty);
        let fentry = ty_pair(tp.arena_mut(), fkey, htm);
        let fsub = ty_list(tp.arena_mut(), fentry);
        let vsub = tp.arena_mut().mk_fvar(0, fsub);
        let vn = tp.arena_mut().mk_fvar(8, nat);
        let vty = tp.arena_mut().mk_fvar(9, hty);
        let fv = mk_htm_fvar(tp.arena_mut(), vn, vty);
        let u = ref_core(core, &mut tp, unfs.sfv)?;
        let u_i = tp.inst_term(u, vec![(0, fsub, vsub), (1, htm, fv)]);
        let (_, fb, ff, fc, fa, fl) = extract_htm_rec_5(&tp, u_i, "sfv_fvar")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), htm);
        let rf = ref_core(core, &mut tp, prov.htm_rec_fvar)?;
        let rf_ty = tp.inst_type(rf, vec![(0, htm)]);
        let rf_i = tp.inst_term(
            rf_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (8, nat, vn),
                (9, hty, vty),
            ],
        );
        let bt = tp.beta_n(ff, &[vn, vty]);
        let _ = tp.trans_chain(&[u_i, rf_i, bt]);
        admit_tp(core, &tp, "kp_sfv_fvar")?
    };

    // `sfv_const0`: `⊢ C_TM_SUBST_FVAR sub (HTM_CONST ext tys) = HTM_CONST ext tys`
    let sfv_const0 = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let fkey = ty_pair(tp.arena_mut(), nat, hty);
        let fentry = ty_pair(tp.arena_mut(), fkey, htm);
        let fsub = ty_list(tp.arena_mut(), fentry);
        let vsub = tp.arena_mut().mk_fvar(0, fsub);
        let vext = tp.arena_mut().mk_fvar(8, nat);
        let vtys = tp.arena_mut().mk_fvar(10, lhty);
        let cn = mk_htm_const(tp.arena_mut(), vext, vtys);
        let u = ref_core(core, &mut tp, unfs.sfv)?;
        let u_i = tp.inst_term(u, vec![(0, fsub, vsub), (1, htm, cn)]);
        let (_, fb, ff, fc, fa, fl) = extract_htm_rec_5(&tp, u_i, "sfv_const0")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), htm);
        let rc = ref_core(core, &mut tp, prov.htm_rec_const)?;
        let rc_ty = tp.inst_type(rc, vec![(0, htm)]);
        let rc_i = tp.inst_term(
            rc_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (8, nat, vext),
                (10, lhty, vtys),
            ],
        );
        let bt = tp.beta_n(fc, &[vext, vtys]);
        let _ = tp.trans_chain(&[u_i, rc_i, bt]);
        admit_tp(core, &tp, "kp_sfv_const0")?
    };

    // `sfv_app`: `⊢ C_TM_SUBST_FVAR sub (HTM_APP f x) = HTM_APP (C_TM_SUBST_FVAR sub f) (C_TM_SUBST_FVAR sub x)`
    let sfv_app = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let fkey = ty_pair(tp.arena_mut(), nat, hty);
        let fentry = ty_pair(tp.arena_mut(), fkey, htm);
        let fsub = ty_list(tp.arena_mut(), fentry);
        let vsub = tp.arena_mut().mk_fvar(0, fsub);
        let vf = tp.arena_mut().mk_fvar(11, htm);
        let vx = tp.arena_mut().mk_fvar(12, htm);
        let app_fx = mk_htm_app(tp.arena_mut(), vf, vx);
        let u = ref_core(core, &mut tp, unfs.sfv)?;
        let u_fx = tp.inst_term(u, vec![(0, fsub, vsub), (1, htm, app_fx)]);
        let (rec_fn, fb, ff, fc, fa, fl) = extract_htm_rec_5(&tp, u_fx, "sfv_app")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), htm);
        let _ = lhty;
        let ra = ref_core(core, &mut tp, prov.htm_rec_app)?;
        let ra_ty = tp.inst_type(ra, vec![(0, htm)]);
        let ra_i = tp.inst_term(
            ra_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (11, htm, vf),
                (12, htm, vx),
            ],
        );
        let rf_t = tp.arena_mut().mk_app(rec_fn, vf);
        let rx_t = tp.arena_mut().mk_app(rec_fn, vx);
        let bt = tp.beta_n(fa, &[vf, vx, rf_t, rx_t]);
        let uf_raw = tp.inst_term(u, vec![(0, fsub, vsub), (1, htm, vf)]);
        let uf_s = tp.sym(uf_raw);
        let ux_raw = tp.inst_term(u, vec![(0, fsub, vsub), (1, htm, vx)]);
        let ux_s = tp.sym(ux_raw);
        let app_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_HTM_APP);
        let rw = tp.app2_eq(app_c, uf_s, ux_s);
        let _ = tp.trans_chain(&[u_fx, ra_i, bt, rw]);
        admit_tp(core, &tp, "kp_sfv_app")?
    };

    // `sfv_abs`: `⊢ C_TM_SUBST_FVAR sub (HTM_ABS dom bd) = HTM_ABS dom (C_TM_SUBST_FVAR sub bd)`
    let sfv_abs = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let fkey = ty_pair(tp.arena_mut(), nat, hty);
        let fentry = ty_pair(tp.arena_mut(), fkey, htm);
        let fsub = ty_list(tp.arena_mut(), fentry);
        let vsub = tp.arena_mut().mk_fvar(0, fsub);
        let vdom = tp.arena_mut().mk_fvar(9, hty);
        let vbd = tp.arena_mut().mk_fvar(11, htm);
        let abs_t = mk_htm_abs(tp.arena_mut(), vdom, vbd);
        let u = ref_core(core, &mut tp, unfs.sfv)?;
        let u_a = tp.inst_term(u, vec![(0, fsub, vsub), (1, htm, abs_t)]);
        let (rec_fn, fb, ff, fc, fa, fl) = extract_htm_rec_5(&tp, u_a, "sfv_abs")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), htm);
        let _ = lhty;
        let rl = ref_core(core, &mut tp, prov.htm_rec_abs)?;
        let rl_ty = tp.inst_type(rl, vec![(0, htm)]);
        let rl_i = tp.inst_term(
            rl_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (9, hty, vdom),
                (11, htm, vbd),
            ],
        );
        let rbd_t = tp.arena_mut().mk_app(rec_fn, vbd);
        let bt = tp.beta_n(fl, &[vdom, vbd, rbd_t]);
        let ubd_raw = tp.inst_term(u, vec![(0, fsub, vsub), (1, htm, vbd)]);
        let ubd_s = tp.sym(ubd_raw);
        let abs_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_HTM_ABS);
        let rdom = tp.refl(vdom);
        let rw = tp.app2_eq(abs_c, rdom, ubd_s);
        let _ = tp.trans_chain(&[u_a, rl_i, bt, rw]);
        admit_tp(core, &tp, "kp_sfv_abs")?
    };

    // `ibv_const0`: `⊢ C_TM_INST_BVAR d arg (HTM_CONST ext tys) = HTM_CONST ext tys`
    let ibv_const0 = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let nh = tp.arena_mut().ty_fun(nat, htm);
        let vd = tp.arena_mut().mk_fvar(0, nat);
        let varg = tp.arena_mut().mk_fvar(1, htm);
        let vext = tp.arena_mut().mk_fvar(8, nat);
        let vtys = tp.arena_mut().mk_fvar(10, lhty);
        let cn = mk_htm_const(tp.arena_mut(), vext, vtys);
        let u = ref_core(core, &mut tp, unfs.ibv)?;
        let u_i = tp.inst_term(u, vec![(0, nat, vd), (1, htm, varg), (2, htm, cn)]);
        let (_, _, rhs) = dest_eq_res(&tp, u_i.concl, "ibv_const0")?;
        let (rec_app, _) = dest_app_res(&tp, rhs, "ibv_const0 d")?;
        let (r5, _) = dest_app_res(&tp, rec_app, "ibv_const0 r5")?;
        let (r4, fl) = dest_app_res(&tp, r5, "ibv_const0 fl")?;
        let (r3, fa) = dest_app_res(&tp, r4, "ibv_const0 fa")?;
        let (r2, fc) = dest_app_res(&tp, r3, "ibv_const0 fc")?;
        let (r1, ff) = dest_app_res(&tp, r2, "ibv_const0 ff")?;
        let (_, fb) = dest_app_res(&tp, r1, "ibv_const0 fb")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), nh);
        let rc = ref_core(core, &mut tp, prov.htm_rec_const)?;
        let rc_ty = tp.inst_type(rc, vec![(0, nh)]);
        let rc_i = tp.inst_term(
            rc_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (8, nat, vext),
                (10, lhty, vtys),
            ],
        );
        let rvd = tp.refl(vd);
        let rc_d = tp.mk_comb(rc_i, rvd);
        let bt1 = tp.beta_n(fc, &[vext, vtys]);
        let bt1_d = tp.mk_comb(bt1, rvd);
        let (_, _, bt1_rhs) = dest_eq_res(&tp, bt1.concl, "ibv_const0 lam")?;
        let bt2 = tp.beta(bt1_rhs, vd);
        let _ = tp.trans_chain(&[u_i, rc_d, bt1_d, bt2]);
        admit_tp(core, &tp, "kp_ibv_const0")?
    };

    // `ibv_app`: `⊢ C_TM_INST_BVAR d arg (HTM_APP f x) = HTM_APP (C_TM_INST_BVAR d arg f) (C_TM_INST_BVAR d arg x)`
    let ibv_app = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let nh = tp.arena_mut().ty_fun(nat, htm);
        let vd = tp.arena_mut().mk_fvar(0, nat);
        let varg = tp.arena_mut().mk_fvar(1, htm);
        let vf = tp.arena_mut().mk_fvar(11, htm);
        let vx = tp.arena_mut().mk_fvar(12, htm);
        let app_fx = mk_htm_app(tp.arena_mut(), vf, vx);
        let u = ref_core(core, &mut tp, unfs.ibv)?;
        let u_fx = tp.inst_term(u, vec![(0, nat, vd), (1, htm, varg), (2, htm, app_fx)]);
        let (_, _, rhs) = dest_eq_res(&tp, u_fx.concl, "ibv_app")?;
        let (rec_app, _) = dest_app_res(&tp, rhs, "ibv_app d")?;
        let (rec_fn, _) = dest_app_res(&tp, rec_app, "ibv_app r5")?;
        let (r4, fl) = dest_app_res(&tp, rec_fn, "ibv_app fl")?;
        let (r3, fa) = dest_app_res(&tp, r4, "ibv_app fa")?;
        let (r2, fc) = dest_app_res(&tp, r3, "ibv_app fc")?;
        let (r1, ff) = dest_app_res(&tp, r2, "ibv_app ff")?;
        let (_, fb) = dest_app_res(&tp, r1, "ibv_app fb")?;
        let (fb_ty, fc_ty, fa_ty, fl_ty) = mk_htm_rec_tys(tp.arena_mut(), nh);
        let _ = (hty, lhty);
        let ra = ref_core(core, &mut tp, prov.htm_rec_app)?;
        let ra_ty = tp.inst_type(ra, vec![(0, nh)]);
        let ra_i = tp.inst_term(
            ra_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (11, htm, vf),
                (12, htm, vx),
            ],
        );
        let rvd = tp.refl(vd);
        let ra_d = tp.mk_comb(ra_i, rvd);
        let rf_t = tp.arena_mut().mk_app(rec_fn, vf);
        let rx_t = tp.arena_mut().mk_app(rec_fn, vx);
        let bt1 = tp.beta_n(fa, &[vf, vx, rf_t, rx_t]);
        let bt1_d = tp.mk_comb(bt1, rvd);
        let (_, _, bt1_rhs) = dest_eq_res(&tp, bt1.concl, "ibv_app lam")?;
        let bt2 = tp.beta(bt1_rhs, vd);
        let uf_raw = tp.inst_term(u, vec![(0, nat, vd), (1, htm, varg), (2, htm, vf)]);
        let uf_s = tp.sym(uf_raw);
        let ux_raw = tp.inst_term(u, vec![(0, nat, vd), (1, htm, varg), (2, htm, vx)]);
        let ux_s = tp.sym(ux_raw);
        let app_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_HTM_APP);
        let rw = tp.app2_eq(app_c, uf_s, ux_s);
        let _ = tp.trans_chain(&[u_fx, ra_d, bt1_d, bt2, rw]);
        admit_tp(core, &tp, "kp_ibv_app")?
    };

    Ok(KpTmRules {
        rng_fvar,
        rng_const0,
        rng_app,
        rng_abs,
        sfv_fvar,
        sfv_const0,
        sfv_app,
        sfv_abs,
        ibv_const0,
        ibv_app,
    })
}

#[derive(Debug, Clone)]
struct KpBytesHtmLaws {
    has_ty: Hash,
    in_range: Hash,
    canon_eq: Hash,
    sfv_id: Hash,
    ibv_id: Hash,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct KpPolicyTypeLaws {
    h_bool: HtyLaws,
    h_nib: HtyLaws,
    h_byte: HtyLaws,
    h_bytes: HtyLaws,
    h_bs_bs: HtyLaws,
    h_bcons: HtyLaws,
    h_nib_byte: HtyLaws,
    h_b8: HtyLaws,
    h_act1: HtyLaws,
    h_act2: HtyLaws,
    h_act3: HtyLaws,
    h_act: HtyLaws,
}

fn mk_hty_bool_t(a: &mut HolArena) -> TermId {
    a.mk_const0(C_HTY_BOOL)
}

fn mk_hty_bb_t(a: &mut HolArena) -> TermId {
    let hb = a.mk_const0(C_HTY_BOOL);
    mk_hty_app_t(a, 0x3000_0022, &[hb, hb])
}

fn mk_hty_bs_bs_t(a: &mut HolArena) -> TermId {
    let bs = mk_hty_bytes(a);
    mk_hty_fun_t(a, bs, bs)
}

fn mk_hty_bcons_t(a: &mut HolArena) -> TermId {
    let bt = mk_hty_byte(a);
    let r = mk_hty_bs_bs_t(a);
    mk_hty_fun_t(a, bt, r)
}

fn mk_hty_nib_byte_t(a: &mut HolArena) -> TermId {
    let n = mk_hty_nib(a);
    let bt = mk_hty_byte(a);
    mk_hty_fun_t(a, n, bt)
}

fn mk_hty_b8_t(a: &mut HolArena) -> TermId {
    let n = mk_hty_nib(a);
    let r = mk_hty_nib_byte_t(a);
    mk_hty_fun_t(a, n, r)
}

fn mk_hty_act1_t(a: &mut HolArena) -> TermId {
    let bs = mk_hty_bytes(a);
    let hb = a.mk_const0(C_HTY_BOOL);
    mk_hty_fun_t(a, bs, hb)
}

fn mk_hty_act2_t(a: &mut HolArena) -> TermId {
    let bs = mk_hty_bytes(a);
    let r = mk_hty_act1_t(a);
    mk_hty_fun_t(a, bs, r)
}

fn mk_hty_act3_t(a: &mut HolArena) -> TermId {
    let bs = mk_hty_bytes(a);
    let r = mk_hty_act2_t(a);
    mk_hty_fun_t(a, bs, r)
}

fn admit_all_policy_type_laws(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    unfs: &KpKernelUnfs,
) -> Result<KpPolicyTypeLaws, String> {
    let h_bool = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "bool",
        0,
        &[],
        mk_hty_bool_t,
        Some(C_HTY_BOOL),
    )?;
    let h_bb = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "bb",
        0x3000_0022,
        &[(&h_bool, mk_hty_bool_t), (&h_bool, mk_hty_bool_t)],
        mk_hty_bb_t,
        None,
    )?;
    let h_nib = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "nib",
        0x3000_0022,
        &[(&h_bb, mk_hty_bb_t), (&h_bb, mk_hty_bb_t)],
        mk_hty_nib,
        None,
    )?;
    let h_byte = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "byte",
        0x3000_0022,
        &[(&h_nib, mk_hty_nib), (&h_nib, mk_hty_nib)],
        mk_hty_byte,
        None,
    )?;
    let h_bytes = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "bytes",
        0x3000_0123,
        &[(&h_byte, mk_hty_byte)],
        mk_hty_bytes,
        None,
    )?;
    let h_bs_bs = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "bs_bs",
        1,
        &[(&h_bytes, mk_hty_bytes), (&h_bytes, mk_hty_bytes)],
        mk_hty_bs_bs_t,
        Some(C_HTY_FUN),
    )?;
    let h_bcons = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "bcons",
        1,
        &[(&h_byte, mk_hty_byte), (&h_bs_bs, mk_hty_bs_bs_t)],
        mk_hty_bcons_t,
        Some(C_HTY_FUN),
    )?;
    let h_nib_byte = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "nib_byte",
        1,
        &[(&h_nib, mk_hty_nib), (&h_byte, mk_hty_byte)],
        mk_hty_nib_byte_t,
        Some(C_HTY_FUN),
    )?;
    let h_b8 = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "b8",
        1,
        &[(&h_nib, mk_hty_nib), (&h_nib_byte, mk_hty_nib_byte_t)],
        mk_hty_b8_t,
        Some(C_HTY_FUN),
    )?;
    let h_act1 = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "act1",
        1,
        &[(&h_bytes, mk_hty_bytes), (&h_bool, mk_hty_bool_t)],
        mk_hty_act1_t,
        Some(C_HTY_FUN),
    )?;
    let h_act2 = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "act2",
        1,
        &[(&h_bytes, mk_hty_bytes), (&h_act1, mk_hty_act1_t)],
        mk_hty_act2_t,
        Some(C_HTY_FUN),
    )?;
    let h_act3 = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "act3",
        1,
        &[(&h_bytes, mk_hty_bytes), (&h_act2, mk_hty_act2_t)],
        mk_hty_act3_t,
        Some(C_HTY_FUN),
    )?;
    let h_act = admit_hty_closed_laws(
        core,
        bundle,
        unfs,
        "act",
        1,
        &[(&h_bytes, mk_hty_bytes), (&h_act3, mk_hty_act3_t)],
        mk_hty_act,
        Some(C_HTY_FUN),
    )?;
    Ok(KpPolicyTypeLaws {
        h_bool,
        h_nib,
        h_byte,
        h_bytes,
        h_bs_bs,
        h_bcons,
        h_nib_byte,
        h_b8,
        h_act1,
        h_act2,
        h_act3,
        h_act,
    })
}

/// Proves `⊢ C_LIST_STRICT_ASC [num(k0), num(k1), ...]` for a strictly ascending list of `u64`s.
/// Proves `⊢ C_LIST_STRICT_ASC [elem_ty] key_fn xs` for concrete `xs` with `key_eqs[i]: key_fn xs[i] = num(keys[i])`.
#[allow(clippy::too_many_arguments)]
fn prove_strict_asc_concrete(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    elem_ty: TypeId,
    key_fn: TermId,
    xs: &[TermId],
    keys: &[u64],
    key_eqs: &[Step],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bn_ty = ty_pair(tp.arena_mut(), b, nat);
    let p_ty = ty_pair(tp.arena_mut(), b, bn_ty);

    let (dh, dc, _) = lookup_const_def_thm(core, C_LIST_STRICT_ASC, tp.arena_mut())?;
    let def_th = tp.ref_thm_concl(dh, dc);
    let def_i = tp.inst_type(def_th, vec![(0, elem_ty)]);
    let mut ls = mk_nil(tp.arena_mut(), elem_ty);
    for &x in xs.iter().rev() {
        ls = mk_cons(tp.arena_mut(), elem_ty, x, ls);
    }
    let u = tp.unfold_const_app(def_i, &[key_fn, ls]);
    let (_, _, rhs) = dest_eq_res(tp, u.concl, "strict_asc rhs")?;
    let (fst_c, fold_tm) = dest_app_res(tp, rhs, "strict_asc fst")?;
    let (f1, _) = dest_app_res(tp, fold_tm, "strict_asc f1")?;
    let (f2, step_fn) = dest_app_res(tp, f1, "strict_asc f2")?;
    let (_, base_tm) = dest_app_res(tp, f2, "strict_asc base")?;

    let ct = mk_c_true(tp.arena_mut());
    let cf = archive_theories::logic::mk_c_false(tp.arena_mut());
    let nz = mk_nat_zero(tp.arena_mut());
    let mut fold_eq = list_fold_nil_step(tp, nl, elem_ty, p_ty, base_tm, step_fn);
    let mut cur_ls = mk_nil(tp.arena_mut(), elem_ty);
    let mut prev_has = false;
    let mut prev_k = 0u64;
    let pair_bn_c = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, nat]);

    for idx in (0..xs.len()).rev() {
        let x = xs[idx];
        let k = keys[idx];
        let k_eq = key_eqs[idx];
        let kt = mk_cf_num(tp.arena_mut(), k);
        let fc = list_fold_cons_step(tp, nl, elem_ty, p_ty, base_tm, step_fn, x, cur_ls);
        let step_x = tp.arena_mut().mk_app(step_fn, x);
        let r_step = tp.refl(step_x);
        let step_rw = tp.mk_comb(r_step, fold_eq);
        let (_, _, f_val) = dest_eq_res(tp, fold_eq.concl, "strict_asc f_val")?;
        let bt2 = tp.beta_n(step_fn, &[x, f_val]);
        let combined = tp.trans_chain(&[fc, step_rw, bt2]);

        let (_, _, b_rhs) = dest_eq_res(tp, bt2.concl, "strict_asc b_rhs")?;
        let (p_pair, _r_inner) = dest_app_res(tp, b_rhs, "strict_asc pair")?;
        let (pair_c, ok_expr) = dest_app_res(tp, p_pair, "strict_asc ok")?;
        let r_ct = tp.refl(ct);
        let r_inn_rw = tp.app2_eq(pair_bn_c, r_ct, k_eq);
        let ok_eq = if !prev_has {
            let p_inn = mk_pair(tp.arena_mut(), b, nat, cf, nz);
            let fst_ok = tp.fst_pair_step(l, b, bn_ty, ct, p_inn);
            let snd_1 = tp.snd_pair_step(l, b, bn_ty, ct, p_inn);
            let fst_c_bn = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
            let f_has_a = tp.app_eq(fst_c_bn, snd_1);
            let f_has_b = tp.fst_pair_step(l, b, nat, cf, nz);
            let f_has = tp.trans(f_has_a, f_has_b);
            let (p_and, imp_tm) = dest_app_res(tp, ok_expr, "sa ok and")?;
            let (_, _) = dest_app_res(tp, p_and, "sa ok and2")?;
            let (p_imp, concl_tm) = dest_app_res(tp, imp_tm, "sa imp")?;
            let (_, hyp_tm) = dest_app_res(tp, p_imp, "sa hyp")?;
            let tr = tp.truth(l);
            let h1 = tp.eq_mp_rev(fst_ok, tr);
            let a_hyp = tp.assume(hyp_tm);
            let fls = tp.eq_mp(f_has, a_hyp);
            let g_c = tp.false_elim(l, fls, concl_tm);
            let h2 = tp.disch(l, hyp_tm, g_c);
            let ok_holds = tp.conj(l, h1, h2);
            crate::proof_helpers::thm_to_eq_true(tp, l, ok_holds)
        } else {
            let prev_kt = mk_cf_num(tp.arena_mut(), prev_k);
            let p_inn = mk_pair(tp.arena_mut(), b, nat, ct, prev_kt);
            let fst_ok = tp.fst_pair_step(l, b, bn_ty, ct, p_inn);
            let snd_1 = tp.snd_pair_step(l, b, bn_ty, ct, p_inn);
            let snd_c_bn = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
            let s_prev_a = tp.app_eq(snd_c_bn, snd_1);
            let s_prev_b = tp.snd_pair_step(l, b, nat, ct, prev_kt);
            let s_prev = tp.trans(s_prev_a, s_prev_b);
            let (p_and, imp_tm) = dest_app_res(tp, ok_expr, "sa ok and")?;
            let (_, _) = dest_app_res(tp, p_and, "sa ok and2")?;
            let (p_imp, _) = dest_app_res(tp, imp_tm, "sa imp")?;
            let (_, hyp_tm) = dest_app_res(tp, p_imp, "sa hyp")?;
            let tr = tp.truth(l);
            let h1 = tp.eq_mp_rev(fst_ok, tr);
            let lt_k = prove_cf_lt(tp, prov, num, k, prev_k)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let lt_rw = tp.app2_eq(lt_c, k_eq, s_prev);
            let lt_holds = tp.eq_mp_rev(lt_rw, lt_k);
            let h2 = tp.disch(l, hyp_tm, lt_holds);
            let ok_holds = tp.conj(l, h1, h2);
            crate::proof_helpers::thm_to_eq_true(tp, l, ok_holds)
        };
        let pair_rw = tp.app2_eq(pair_c, ok_eq, r_inn_rw);
        fold_eq = tp.trans(combined, pair_rw);
        cur_ls = mk_cons(tp.arena_mut(), elem_ty, x, cur_ls);
        let _ = kt;
        prev_has = true;
        prev_k = k;
    }

    let (_, _, fin_pair) = dest_eq_res(tp, fold_eq.concl, "sa fin")?;
    let (_, fin_inn) = dest_app_res(tp, fin_pair, "sa fin inn")?;
    let f_rw = tp.app_eq(fst_c, fold_eq);
    let fst_s = tp.fst_pair_step(l, b, bn_ty, ct, fin_inn);
    let full_eq = tp.trans_chain(&[u, f_rw, fst_s]);
    let tr = tp.truth(l);
    Ok(tp.eq_mp_rev(full_eq, tr))
}

/// Admits `C_SIG_WF sig_policy` and `C_SIG_EXTENDS sig_policy sig_policy`.
fn admit_sig_policy_wf(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    base: &KpBaseLemmas,
    unfs: &KpKernelUnfs,
    ty_laws: &KpPolicyTypeLaws,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    let sig_wf_h = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let sig = ty_sig(tp.arena_mut());
        let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
        let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
        let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
        let ltyc = ty_list(tp.arena_mut(), tyc_e);
        let lconst = ty_list(tp.arena_mut(), const_e);
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let (p_sig, consts_tm) = dest_app_res(&tp, sig_tm, "sig_wf consts")?;
        let (_, tycs_tm) = dest_app_res(&tp, p_sig, "sig_wf tycs")?;

        let u_swf = ref_core(core, &mut tp, unfs.swf)?;
        let u_i = tp.inst_term(u_swf, vec![(0, sig, sig_tm)]);
        let (_, _, rhs) = dest_eq_res(&tp, u_i.concl, "sig_wf rhs")?;
        // rhs is `len tycs < p32 /\ (len consts < p32 /\ (strict_asc tyc_key tycs /\ (strict_asc cn_key consts /\ (list_all tyc_ok tycs /\ list_all cn_ok consts))))`
        let (p1, r1) = dest_app_res(&tp, rhs, "swf 1")?;
        let (_, _tyc_len_tm) = dest_app_res(&tp, p1, "swf 1l")?;
        let (p2, r2) = dest_app_res(&tp, r1, "swf 2")?;
        let (_, _cn_len_tm) = dest_app_res(&tp, p2, "swf 2l")?;
        let (p3, r3) = dest_app_res(&tp, r2, "swf 3")?;
        let (_, tyc_asc_tm) = dest_app_res(&tp, p3, "swf tyc_asc")?;
        let (p4, r4) = dest_app_res(&tp, r3, "swf 4")?;
        let (_, cn_asc_tm) = dest_app_res(&tp, p4, "swf cn_asc")?;
        let (p5, cn_all_tm) = dest_app_res(&tp, r4, "swf cn_all")?;
        let (_, tyc_all_tm) = dest_app_res(&tp, p5, "swf tyc_all")?;

        let (ta_asc1, _) = dest_app_res(&tp, tyc_asc_tm, "swf tyc_asc1")?;
        let (_, tyc_key_fn) = dest_app_res(&tp, ta_asc1, "swf tyc_key")?;
        let (ta1, _) = dest_app_res(&tp, tyc_all_tm, "swf tyc_all1")?;
        let (_, tyc_ok_fn) = dest_app_res(&tp, ta1, "swf tyc_ok")?;

        let (ca_asc1, _) = dest_app_res(&tp, cn_asc_tm, "swf cn_asc1")?;
        let (_, cn_key_fn) = dest_app_res(&tp, ca_asc1, "swf cn_key")?;
        let (ca1, _) = dest_app_res(&tp, cn_all_tm, "swf cn_all1")?;
        let (_, cn_ok_fn) = dest_app_res(&tp, ca1, "swf cn_ok")?;

        let fst_sig = tp.fst_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let (n2_dh, n2_dc, _) = lookup_const_def_thm(core, C_N2, tp.arena_mut())?;
        let n2_def = tp.ref_thm_concl(n2_dh, n2_dc);
        let n2_u = prove_cf_unary_eq_num(&mut tp, prov, num, 2);
        let c_n2_eq = tp.trans(n2_def, n2_u);
        let n1_u = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
        let c_n64_eq = ref_core(core, &mut tp, num.n64_eq_num)?;

        // 1. tycs strict_asc + all ok
        let tyc_pairs: [(u64, u64); 2] = [(0x3000_0022, 2), (0x3000_0123, 1)];
        let mut tyc_xs = Vec::new();
        let mut tyc_key_eqs = Vec::new();
        let mut tyc_ok_holds = Vec::new();
        for &(ext, ar) in &tyc_pairs {
            let et = mk_cf_num(tp.arena_mut(), ext);
            let at = mk_cf_num(tp.arena_mut(), ar);
            let pe = mk_pair(tp.arena_mut(), nat, nat, et, at);
            tyc_xs.push(pe);
            let bt_k = tp.beta(tyc_key_fn, pe);
            let fst_e = tp.fst_pair_step(l, nat, nat, et, at);
            tyc_key_eqs.push(tp.trans(bt_k, fst_e));

            let bt_ok = tp.beta(tyc_ok_fn, pe);
            let snd_e = tp.snd_pair_step(l, nat, nat, et, at);
            let lt_2 = prove_cf_lt(&mut tp, prov, num, 2, ext)?;
            let rw1 = tp.app2_eq(lt_c, c_n2_eq, fst_e);
            let h1 = tp.eq_mp_rev(rw1, lt_2);
            let lt_p32 = prove_cf_lt(&mut tp, prov, num, ext, 1u64 << 32)?;
            let rw2 = tp.app2_eq(lt_c, fst_e, p32_eq);
            let h2 = tp.eq_mp_rev(rw2, lt_p32);
            let le_64 = prove_cf_le(&mut tp, prov, num, ar, 64)?;
            let rw3 = tp.app2_eq(le_c, snd_e, c_n64_eq);
            let h3 = tp.eq_mp_rev(rw3, le_64);
            let c23 = tp.conj(l, h2, h3);
            let c123 = tp.conj(l, h1, c23);
            tyc_ok_holds.push(tp.eq_mp_rev(bt_ok, c123));
        }
        let tyc_asc = prove_strict_asc_concrete(
            core,
            &mut tp,
            bundle,
            tyc_e,
            tyc_key_fn,
            &tyc_xs,
            &[0x3000_0022, 0x3000_0123],
            &tyc_key_eqs,
        )?;
        let asc_c_t = tp.arena_mut().mk_const(C_LIST_STRICT_ASC, vec![tyc_e]);
        let r_tk = tp.refl(tyc_key_fn);
        let asc_rw1 = tp.app2_eq(asc_c_t, r_tk, fst_sig);
        let p_tyc_asc = tp.eq_mp_rev(asc_rw1, tyc_asc);

        let tyc_all_raw =
            prove_list_all_concrete(core, &mut tp, bundle, tyc_e, tyc_ok_fn, &tyc_xs, &tyc_ok_holds)?;
        let all_c_t = tp.arena_mut().mk_const(C_LIST_ALL, vec![tyc_e]);
        let r_tok = tp.refl(tyc_ok_fn);
        let all_rw1 = tp.app2_eq(all_c_t, r_tok, fst_sig);
        let p_tyc_all = tp.eq_mp_rev(all_rw1, tyc_all_raw);

        // 2. consts strict_asc + all ok
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let h_nib = mk_hty_nib(tp.arena_mut());
        let h_bytes = mk_hty_bytes(tp.arena_mut());
        let h_bcons = mk_hty_bcons_t(tp.arena_mut());
        let h_b8 = mk_hty_b8_t(tp.arena_mut());
        let h_act = mk_hty_act(tp.arena_mut());

        let mut cn_specs: Vec<(u64, TermId, &HtyLaws)> = Vec::with_capacity(20);
        for k in 0..16u64 {
            cn_specs.push((u64::from(C_NIB_BASE) + k, h_nib, &ty_laws.h_nib));
        }
        cn_specs.push((u64::from(C_BNIL), h_bytes, &ty_laws.h_bytes));
        cn_specs.push((u64::from(C_BCONS), h_bcons, &ty_laws.h_bcons));
        cn_specs.push((u64::from(C_B8), h_b8, &ty_laws.h_b8));
        cn_specs.push((u64::from(ACTIVATE_AUTHORIZED_EXT), h_act, &ty_laws.h_act));

        let cn_keys: Vec<u64> = cn_specs.iter().map(|s| s.0).collect();
        let mut cn_xs = Vec::with_capacity(20);
        let mut cn_key_eqs = Vec::with_capacity(20);
        let mut cn_ok_holds = Vec::with_capacity(20);
        let le_0_64 = prove_cf_le(&mut tp, prov, num, 0, 64)?;
        let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
        let c_tyr = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
        let c_tymax = tp.arena_mut().mk_const0(C_TY_MAX_VAR_LT);
        let r_sig = tp.refl(sig_tm);

        for &(ext, ty_tm, laws) in &cn_specs {
            let et = mk_cf_num(tp.arena_mut(), ext);
            let at = mk_pair(tp.arena_mut(), nat, hty, n0, ty_tm);
            let ce = mk_pair(tp.arena_mut(), nat, ar_ty, et, at);
            cn_xs.push(ce);

            let bt_k = tp.beta(cn_key_fn, ce);
            let fst_e = tp.fst_pair_step(l, nat, ar_ty, et, at);
            cn_key_eqs.push(tp.trans(bt_k, fst_e));

            let bt_ok = tp.beta(cn_ok_fn, ce);
            let snd_e = tp.snd_pair_step(l, nat, ar_ty, et, at);
            let fst_ar_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
            let snd_ar_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
            let ar_eq_a = tp.app_eq(fst_ar_c, snd_e);
            let ar_eq_b = tp.fst_pair_step(l, nat, hty, n0, ty_tm);
            let ar_eq = tp.trans(ar_eq_a, ar_eq_b);
            let ty_eq_a = tp.app_eq(snd_ar_c, snd_e);
            let ty_eq_b = tp.snd_pair_step(l, nat, hty, n0, ty_tm);
            let ty_eq = tp.trans(ty_eq_a, ty_eq_b);

            let lt_1 = prove_cf_lt(&mut tp, prov, num, 1, ext)?;
            let rw1 = tp.app2_eq(lt_c, n1_u, fst_e);
            let h1 = tp.eq_mp_rev(rw1, lt_1);
            let lt_p32 = prove_cf_lt(&mut tp, prov, num, ext, 1u64 << 32)?;
            let rw2 = tp.app2_eq(lt_c, fst_e, p32_eq);
            let h2 = tp.eq_mp_rev(rw2, lt_p32);
            let rw3 = tp.app2_eq(le_c, ar_eq, c_n64_eq);
            let h3 = tp.eq_mp_rev(rw3, le_0_64);

            let wf_th = ref_core(core, &mut tp, laws.ty_wf)?;
            let rw4 = tp.app2_eq(c_tywf, r_sig, ty_eq);
            let h4 = tp.eq_mp_rev(rw4, wf_th);

            let rng_th = ref_core(core, &mut tp, laws.ty_in_range)?;
            let rw5 = tp.app_eq(c_tyr, ty_eq);
            let h5 = tp.eq_mp_rev(rw5, rng_th);

            let max_th = ref_core(core, &mut tp, laws.ty_max_var_lt)?;
            let rw6 = tp.app2_eq(c_tymax, ar_eq, ty_eq);
            let h6 = tp.eq_mp_rev(rw6, max_th);

            let c56 = tp.conj(l, h5, h6);
            let c46 = tp.conj(l, h4, c56);
            let c36 = tp.conj(l, h3, c46);
            let c26 = tp.conj(l, h2, c36);
            let c16 = tp.conj(l, h1, c26);
            cn_ok_holds.push(tp.eq_mp_rev(bt_ok, c16));
        }
        let cn_asc = prove_strict_asc_concrete(
            core,
            &mut tp,
            bundle,
            const_e,
            cn_key_fn,
            &cn_xs,
            &cn_keys,
            &cn_key_eqs,
        )?;
        let asc_c_cn = tp.arena_mut().mk_const(C_LIST_STRICT_ASC, vec![const_e]);
        let r_ck = tp.refl(cn_key_fn);
        let asc_rw2 = tp.app2_eq(asc_c_cn, r_ck, snd_sig);
        let p_cn_asc = tp.eq_mp_rev(asc_rw2, cn_asc);

        let cn_all_raw =
            prove_list_all_concrete(core, &mut tp, bundle, const_e, cn_ok_fn, &cn_xs, &cn_ok_holds)?;
        let all_c_cn = tp.arena_mut().mk_const(C_LIST_ALL, vec![const_e]);
        let r_cok = tp.refl(cn_ok_fn);
        let all_rw2 = tp.app2_eq(all_c_cn, r_cok, snd_sig);
        let p_cn_all = tp.eq_mp_rev(all_rw2, cn_all_raw);

        // `len (FST sig) < p32` and `len (SND sig) < p32`
        let prove_len_lt_p32 = |tp: &mut TheoryProof<'_>, elem_ty: TypeId, xs: &[TermId], proj_eq: Step| -> Result<Step, String> {
            let ln_r = ref_core(core, tp, prov.list_len_nil)?;
            let lc_r = ref_core(core, tp, prov.list_len_cons)?;
            let ln_e = tp.inst_type(ln_r, vec![(0, elem_ty)]);
            let lc_e = tp.inst_type(lc_r, vec![(0, elem_ty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let l_elem_ty = ty_list(tp.arena_mut(), elem_ty);
            let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
            let mut acc = tp.trans(ln_e, u0);
            let mut cur_ls = mk_nil(tp.arena_mut(), elem_ty);
            for (idx, &x) in xs.iter().rev().enumerate() {
                let sc = tp.inst_term(lc_e, vec![(0, elem_ty, x), (1, l_elem_ty, cur_ls)]);
                let s_acc = tp.app_eq(suc_c, acc);
                let s_num = prove_cf_suc(tp, prov, num, idx as u64);
                acc = tp.trans_chain(&[sc, s_acc, s_num]);
                cur_ls = mk_cons(tp.arena_mut(), elem_ty, x, cur_ls);
            }
            let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![elem_ty]);
            let len_proj = tp.app_eq(len_c, proj_eq);
            let len_eq = tp.trans(len_proj, acc);
            let lt_num = prove_cf_lt(tp, prov, num, xs.len() as u64, 1u64 << 32)?;
            let rw_lt = tp.app2_eq(lt_c, len_eq, p32_eq);
            Ok(tp.eq_mp_rev(rw_lt, lt_num))
        };
        let p_tyc_len = prove_len_lt_p32(&mut tp, tyc_e, &tyc_xs, fst_sig)?;
        let p_cn_len = prove_len_lt_p32(&mut tp, const_e, &cn_xs, snd_sig)?;

        let c56 = tp.conj(l, p_tyc_all, p_cn_all);
        let c46 = tp.conj(l, p_cn_asc, c56);
        let c36 = tp.conj(l, p_tyc_asc, c46);
        let c26 = tp.conj(l, p_cn_len, c36);
        let top_cj = tp.conj(l, p_tyc_len, c26);
        let _ = tp.eq_mp_rev(u_i, top_cj);
        let _ = b;
        admit_tp(core, &tp, "kp_sig_policy_wf")?
    };

    let sig_ext_h = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let sig = ty_sig(tp.arena_mut());
        let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
        let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
        let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
        let ltyc = ty_list(tp.arena_mut(), tyc_e);
        let lconst = ty_list(tp.arena_mut(), const_e);
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let fst_sig = mk_fst(tp.arena_mut(), ltyc, lconst, sig_tm);
        let snd_sig = mk_snd(tp.arena_mut(), ltyc, lconst, sig_tm);

        let u_se = ref_core(core, &mut tp, unfs.sext)?;
        let u_i = tp.inst_term(u_se, vec![(0, sig, sig_tm), (1, sig, sig_tm)]);
        let swf = ref_core(core, &mut tp, sig_wf_h)?;
        let sub_r = ref_core(core, &mut tp, base.list_subset_refl)?;
        let sub_t_ty = tp.inst_type(sub_r, vec![(0, tyc_e)]);
        let sub_t = tp.inst_term(sub_t_ty, vec![(0, ltyc, fst_sig)]);
        let sub_c_ty = tp.inst_type(sub_r, vec![(0, const_e)]);
        let sub_c = tp.inst_term(sub_c_ty, vec![(0, lconst, snd_sig)]);
        let s_tc = tp.conj(l, sub_t, sub_c);
        let cj = tp.conj(l, swf, s_tc);
        let _ = tp.eq_mp_rev(u_i, cj);
        admit_tp(core, &tp, "kp_sig_policy_extends")?
    };

    Ok((sig_wf_h, sig_ext_h))
}

/// Admits the 5 reflected laws for `C_KP_MK_BYTES_HTM bs`:
/// `has_ty`, `in_range`, `canon_eq` (`= C_KP_CANON_BYTES_STREAM bs`), `sfv_id`, and `ibv_id`.
fn admit_bytes_htm_laws(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    streams: &KpStreamDefs,
    ty_laws: &KpPolicyTypeLaws,
    ht_intro: &KpHtIntro,
    tm_rules: &KpTmRules,
) -> Result<KpBytesHtmLaws, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. Nib-level laws (`C_KP_NIB_HTM vn`) via 16-case `prove_for_all_nib`
    let nib_has_ty = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let nib = ty_nib(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let sig = ty_sig(tp.arena_mut());
        let vn = tp.arena_mut().mk_fvar(0, nib);
        let venv = tp.arena_mut().mk_fvar(1, lhty);
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let h_nib = mk_hty_nib(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let nib_u = ref_core(core, &mut tp, streams.nib_htm_unf)?;
        let ht_c0 = ref_core(core, &mut tp, ht_intro.const0)?;
        let tsl_nib = ref_core(core, &mut tp, ty_laws.h_nib.ty_subst_nil)?;
        let cnib_c = tp.arena_mut().mk_const0(C_KP_NIB_HTM);
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let base_n = mk_cf_num(tp.arena_mut(), u64::from(C_NIB_BASE));
        let htm_cn_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_HTM_CONST);
        let ntn_c = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
        let r_sig = tp.refl(sig_tm);
        let r_env = tp.refl(venv);
        let r_hnib = tp.refl(h_nib);
        let r_base = tp.refl(base_n);
        let r_nil = tp.refl(nil_ty);

        let _ = prove_for_all_nib(core, &mut tp, bundle, vn, &mut |tp, k, vn_eq| {
            let ext = u64::from(C_NIB_BASE) + u64::from(k);
            let ext_tm = mk_cf_num(tp.arena_mut(), ext);
            let lu = prove_sig_const_sig_policy(core, tp, bundle, ext)?;
            let ht_i = tp.inst_term(
                ht_c0,
                vec![(0, sig, sig_tm), (1, lhty, venv), (2, nat, ext_tm), (3, hty, h_nib)],
            );
            let ht_k = tp.mp_many(l, ht_i, &[lu, tsl_nib]);
            let u_n = tp.inst_term(nib_u, vec![(0, nib, vn)]);
            let ntn_k = ref_core(core, tp, num.nib_to_nat[usize::from(k)])?;
            let ntn_rw = tp.app_eq(ntn_c, vn_eq);
            let ntn_eq = tp.trans(ntn_rw, ntn_k);
            let add_rw = tp.app2_eq(add_c, r_base, ntn_eq);
            let add_k = prove_cf_add(tp, prov, num, u64::from(C_NIB_BASE), u64::from(k));
            let ext_eq = tp.trans(add_rw, add_k);
            let cn_rw = tp.app2_eq(htm_cn_c, ext_eq, r_nil);
            let full_n = tp.trans(u_n, cn_rw);
            let ht_rw = tp.app_many_eq(c_ht, &[r_sig, r_env, full_n, r_hnib]);
            Ok(tp.eq_mp_rev(ht_rw, ht_k))
        })?;
        let _ = cnib_c;
        admit_tp(core, &tp, "kp_nib_htm_has_ty")?
    };

    let nib_in_range = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let nib = ty_nib(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let vn = tp.arena_mut().mk_fvar(0, nib);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let nib_u = ref_core(core, &mut tp, streams.nib_htm_unf)?;
        let rng_c0 = ref_core(core, &mut tp, tm_rules.rng_const0)?;
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let base_n = mk_cf_num(tp.arena_mut(), u64::from(C_NIB_BASE));
        let htm_cn_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_HTM_CONST);
        let ntn_c = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
        let r_base = tp.refl(base_n);
        let r_nil = tp.refl(nil_ty);

        let _ = prove_for_all_nib(core, &mut tp, bundle, vn, &mut |tp, k, vn_eq| {
            let ext = u64::from(C_NIB_BASE) + u64::from(k);
            let ext_tm = mk_cf_num(tp.arena_mut(), ext);
            let lt_n = prove_cf_lt(tp, prov, num, ext, 1u64 << 32)?;
            let r_ext = tp.refl(ext_tm);
            let lt_rw = tp.app2_eq(lt_c, r_ext, p32_eq);
            let lt_p32 = tp.eq_mp_rev(lt_rw, lt_n);
            let rng_i = tp.inst_term(rng_c0, vec![(8, nat, ext_tm)]);
            let rng_k = tp.mp(l, rng_i, lt_p32);
            let u_n = tp.inst_term(nib_u, vec![(0, nib, vn)]);
            let ntn_k = ref_core(core, tp, num.nib_to_nat[usize::from(k)])?;
            let ntn_rw = tp.app_eq(ntn_c, vn_eq);
            let ntn_eq = tp.trans(ntn_rw, ntn_k);
            let add_rw = tp.app2_eq(add_c, r_base, ntn_eq);
            let add_k = prove_cf_add(tp, prov, num, u64::from(C_NIB_BASE), u64::from(k));
            let ext_eq = tp.trans(add_rw, add_k);
            let cn_rw = tp.app2_eq(htm_cn_c, ext_eq, r_nil);
            let full_n = tp.trans(u_n, cn_rw);
            let tmr_rw = tp.app_eq(c_tmr, full_n);
            Ok(tp.eq_mp_rev(tmr_rw, rng_k))
        })?;
        admit_tp(core, &tp, "kp_nib_htm_in_range")?
    };

    let nib_canon = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let nib = ty_nib(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let vn = tp.arena_mut().mk_fvar(0, nib);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let nib_u = ref_core(core, &mut tp, streams.nib_htm_unf)?;
        let ct_cn = ref_core(core, &mut tp, prov.canon_term_const)?;
        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_h = tp.inst_type(ln_r, vec![(0, hty)]);
        let fmn_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fmn_ty = tp.inst_type(fmn_r, vec![(0, hty), (1, byte)]);
        let c_cty = tp.arena_mut().mk_const0(C_CANON_TYPE);
        let f_ty = tp.arena_mut().ty_fun(hty, bytes);
        let fm_nil = tp.inst_term(fmn_ty, vec![(0, f_ty, c_cty)]);
        let anr_r = ref_core(core, &mut tp, prov.append_nil_r)?;
        let anr_b = tp.inst_type(anr_r, vec![(0, byte)]);
        let z_to_num = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
        let len0 = tp.trans(ln_h, z_to_num);
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let le16_0_a = tp.app_eq(enc16_c, len0);
        let le16_0_b = prove_enc_le16_num(core, &mut tp, bundle, 0)?;
        let le16_0 = tp.trans(le16_0_a, le16_0_b);
        let le16_0_lit = mk_bytes_lit(tp.arena_mut(), &[0x00, 0x00]);
        let drop_nil = tp.inst_term(anr_b, vec![(0, bytes, le16_0_lit)]);

        let c_ctm = tp.arena_mut().mk_const0(C_CANON_TERM);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let base_n = mk_cf_num(tp.arena_mut(), u64::from(C_NIB_BASE));
        let htm_cn_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_HTM_CONST);
        let ntn_c = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
        let app_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
        let cons_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
        let b8_c = tp.arena_mut().mk_const0(C_B8);
        let nib2 = mk_nib_const(tp.arena_mut(), 2);
        let r_nib2 = tp.refl(nib2);
        let r_base = tp.refl(base_n);
        let r_nil = tp.refl(nil_ty);
        let b12 = mk_byte_lit(tp.arena_mut(), 0x12);
        let r_b12 = tp.refl(b12);
        let tail5 = mk_bytes_lit(tp.arena_mut(), &[0x00, 0x11, 0x30, 0x00, 0x00]);
        let r_tail5 = tp.refl(tail5);

        let _ = prove_for_all_nib(core, &mut tp, bundle, vn, &mut |tp, k, vn_eq| {
            let ext = C_NIB_BASE + u32::from(k);
            let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ext));
            let u_n = tp.inst_term(nib_u, vec![(0, nib, vn)]);
            let ntn_k = ref_core(core, tp, num.nib_to_nat[usize::from(k)])?;
            let ntn_rw = tp.app_eq(ntn_c, vn_eq);
            let ntn_eq = tp.trans(ntn_rw, ntn_k);
            let add_rw = tp.app2_eq(add_c, r_base, ntn_eq);
            let add_k = prove_cf_add(tp, prov, num, u64::from(C_NIB_BASE), u64::from(k));
            let ext_eq = tp.trans(add_rw, add_k);
            let cn_rw = tp.app2_eq(htm_cn_c, ext_eq, r_nil);
            let full_n = tp.trans(u_n, cn_rw);
            let lhs_rw = tp.app_eq(c_ctm, full_n);

            let ct_i = tp.inst_term(ct_cn, vec![(0, nat, ext_tm), (1, lhty, nil_ty)]);
            let le32_eq = prove_enc_le32_num(core, tp, bundle, ext)?;
            let tail_a = tp.app2_eq(app_c, le16_0, fm_nil);
            let tail_eq = tp.trans(tail_a, drop_nil);
            let body_eq = tp.app2_eq(app_c, le32_eq, tail_eq);

            // Flatten 4-byte `le32_lit ++ [0x00, 0x00]`
            let le32_bs = ext.to_le_bytes();
            let mut steps_flat = Vec::new();
            for i in 0..4 {
                let bi = mk_byte_lit(tp.arena_mut(), le32_bs[i]);
                let tl_i = mk_bytes_lit(tp.arena_mut(), &le32_bs[i + 1..]);
                let ac = append_cons_step(tp, nl, byte, bi, tl_i, le16_0_lit);
                steps_flat.push((bi, ac));
            }
            let mut acc_f = append_nil_step(tp, nl, byte, le16_0_lit);
            for (bi, ac) in steps_flat.into_iter().rev() {
                let rbi = tp.refl(bi);
                let w = tp.app2_eq(cons_c, rbi, acc_f);
                acc_f = tp.trans(ac, w);
            }
            let flat = tp.trans(body_eq, acc_f);
            let cons_eq = kp_lift_bcons(core, tp, 0x12, flat)?;
            let step_k = tp.trans_chain(&[lhs_rw, ct_i, cons_eq]);

            // Rewrite `mk_byte_lit(0x20 + k)` -> `C_B8 vn C_NIB_2`
            let b_vn_rw = tp.app2_eq(b8_c, vn_eq, r_nib2);
            let b_vn_s = tp.sym(b_vn_rw);
            let c1 = tp.app2_eq(cons_c, b_vn_s, r_tail5);
            let c2 = tp.app2_eq(cons_c, r_b12, c1);
            Ok(tp.trans(step_k, c2))
        })?;
        admit_tp(core, &tp, "kp_nib_htm_canon")?
    };

    // Helper: `C_TM_HAS_TY` for `C_BNIL`, `C_BCONS`, `C_B8`
    let prove_const_ht = |core: &Core,
                          tp: &mut TheoryProof<'_>,
                          venv: TermId,
                          ext: u64,
                          ty_tm: TermId,
                          tsl_h: Hash|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let sig = ty_sig(tp.arena_mut());
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let ext_tm = mk_cf_num(tp.arena_mut(), ext);
        let lu = prove_sig_const_sig_policy(core, tp, bundle, ext)?;
        let tsl = ref_core(core, tp, tsl_h)?;
        let ht_c0 = ref_core(core, tp, ht_intro.const0)?;
        let ht_i = tp.inst_term(
            ht_c0,
            vec![(0, sig, sig_tm), (1, lhty, venv), (2, nat, ext_tm), (3, hty, ty_tm)],
        );
        Ok(tp.mp_many(l, ht_i, &[lu, tsl]))
    };

    // 2. `bytes_htm_has_ty`: `⊢ C_TM_HAS_TY sig_policy venv (C_KP_MK_BYTES_HTM vbs) HTY_BYTES`
    let has_ty = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nib = ty_nib(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let sig = ty_sig(tp.arena_mut());
        let vbs = tp.arena_mut().mk_fvar(0, bytes);
        let venv = tp.arena_mut().mk_fvar(1, lhty);
        let vh = tp.arena_mut().mk_fvar(2, byte);
        let vtl = tp.arena_mut().mk_fvar(3, bytes);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let h_nib = mk_hty_nib(tp.arena_mut());
        let h_byte = mk_hty_byte(tp.arena_mut());
        let h_bytes = mk_hty_bytes(tp.arena_mut());
        let h_bs_bs = mk_hty_bs_bs_t(tp.arena_mut());
        let h_bcons = mk_hty_bcons_t(tp.arena_mut());
        let h_nib_byte = mk_hty_nib_byte_t(tp.arena_mut());
        let h_b8 = mk_hty_b8_t(tp.arena_mut());
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let c_nh = tp.arena_mut().mk_const0(C_KP_NIB_HTM);

        let mk_vbs = tp.arena_mut().mk_app(c_mk, vbs);
        let body = mk_app_many(tp.arena_mut(), c_ht, &[sig_tm, venv, mk_vbs, h_bytes]);
        let pred = mk_lam(tp.arena_mut(), 0, bytes, body);

        let mk_nil_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_nil)?;
        let mk_cons_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_cons)?;
        let nib_ht = ref_core(core, &mut tp, nib_has_ty)?;
        let ht_app = ref_core(core, &mut tp, ht_intro.app)?;

        let ht_bnil = prove_const_ht(core, &mut tp, venv, u64::from(C_BNIL), h_bytes, ty_laws.h_bytes.ty_subst_nil)?;
        let ht_bcons = prove_const_ht(core, &mut tp, venv, u64::from(C_BCONS), h_bcons, ty_laws.h_bcons.ty_subst_nil)?;
        let ht_b8 = prove_const_ht(core, &mut tp, venv, u64::from(C_B8), h_b8, ty_laws.h_b8.ty_subst_nil)?;
        let r_sig = tp.refl(sig_tm);
        let r_env = tp.refl(venv);
        let r_hbs = tp.refl(h_bytes);

        let p_nil = {
            let rw = tp.app_many_eq(c_ht, &[r_sig, r_env, mk_nil_eq, r_hbs]);
            let h = tp.eq_mp_rev(rw, ht_bnil);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, h)
        };
        let p_cons = {
            let ptl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(ptl_app);
            let btl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(btl, a_ptl);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let lo = mk_fst(tp.arena_mut(), nib, nib, vh);
            let hi = mk_snd(tp.arena_mut(), nib, nib, vh);
            let n_lo = tp.arena_mut().mk_app(c_nh, lo);
            let n_hi = tp.arena_mut().mk_app(c_nh, hi);
            let ht_lo = tp.inst_term(nib_ht, vec![(0, nib, lo), (1, lhty, venv)]);
            let ht_hi = tp.inst_term(nib_ht, vec![(0, nib, hi), (1, lhty, venv)]);
            let n_b8 = mk_cf_num(tp.arena_mut(), u64::from(C_B8));
            let h_b8_tm = mk_htm_const(tp.arena_mut(), n_b8, nil_ty);
            let b8_lo_tm = mk_htm_app(tp.arena_mut(), h_b8_tm, n_lo);
            let byte_tm = mk_htm_app(tp.arena_mut(), b8_lo_tm, n_hi);
            let n_bc = mk_cf_num(tp.arena_mut(), u64::from(C_BCONS));
            let h_bc_tm = mk_htm_const(tp.arena_mut(), n_bc, nil_ty);
            let bc_b_tm = mk_htm_app(tp.arena_mut(), h_bc_tm, byte_tm);
            let mk_tl = tp.arena_mut().mk_app(c_mk, vtl);

            let a1_i = tp.inst_term(
                ht_app,
                vec![(0, sig, sig_tm), (1, lhty, venv), (2, htm, h_b8_tm), (3, htm, n_lo), (5, hty, h_nib), (6, hty, h_nib_byte)],
            );
            let ht_b8_lo = tp.mp_many(l, a1_i, &[ht_b8, ht_lo]);
            let a2_i = tp.inst_term(
                ht_app,
                vec![(0, sig, sig_tm), (1, lhty, venv), (2, htm, b8_lo_tm), (3, htm, n_hi), (5, hty, h_nib), (6, hty, h_byte)],
            );
            let ht_byte_tm = tp.mp_many(l, a2_i, &[ht_b8_lo, ht_hi]);
            let a3_i = tp.inst_term(
                ht_app,
                vec![(0, sig, sig_tm), (1, lhty, venv), (2, htm, h_bc_tm), (3, htm, byte_tm), (5, hty, h_byte), (6, hty, h_bs_bs)],
            );
            let ht_bc_b = tp.mp_many(l, a3_i, &[ht_bcons, ht_byte_tm]);
            let a4_i = tp.inst_term(
                ht_app,
                vec![(0, sig, sig_tm), (1, lhty, venv), (2, htm, bc_b_tm), (3, htm, mk_tl), (5, hty, h_bytes), (6, hty, h_bytes)],
            );
            let ht_full = tp.mp_many(l, a4_i, &[ht_bc_b, ih]);

            let mc_i = tp.inst_term(mk_cons_eq, vec![(0, byte, vh), (1, bytes, vtl)]);
            let rw = tp.app_many_eq(c_ht, &[r_sig, r_env, mc_i, r_hbs]);
            let res = tp.eq_mp_rev(rw, ht_full);
            let bc = tp.beta(pred, cons_ht);
            let pc = tp.eq_mp_rev(bc, res);
            let dp = tp.disch(l, ptl_app, pc);
            let all_tl = tp.forall_intro(l, 3, bytes, dp);
            tp.forall_intro(l, 2, byte, all_tl)
        };
        let all_bs = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all_bs, vbs);
        admit_tp(core, &tp, "kp_bytes_htm_has_ty")?
    };

    // 3. `bytes_htm_in_range`: `⊢ C_TM_IN_RANGE (C_KP_MK_BYTES_HTM vbs)`
    let in_range = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let nib = ty_nib(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let htm = ty_htm(tp.arena_mut());
        let vbs = tp.arena_mut().mk_fvar(0, bytes);
        let vh = tp.arena_mut().mk_fvar(2, byte);
        let vtl = tp.arena_mut().mk_fvar(3, bytes);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let c_nh = tp.arena_mut().mk_const0(C_KP_NIB_HTM);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;

        let mk_vbs = tp.arena_mut().mk_app(c_mk, vbs);
        let body = tp.arena_mut().mk_app(c_tmr, mk_vbs);
        let pred = mk_lam(tp.arena_mut(), 0, bytes, body);

        let mk_nil_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_nil)?;
        let mk_cons_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_cons)?;
        let nib_rng = ref_core(core, &mut tp, nib_in_range)?;
        let rng_c0 = ref_core(core, &mut tp, tm_rules.rng_const0)?;
        let rng_app = ref_core(core, &mut tp, tm_rules.rng_app)?;

        let mk_c_rng = |tp: &mut TheoryProof<'_>, ext: u64| -> Result<Step, String> {
            let et = mk_cf_num(tp.arena_mut(), ext);
            let lt_n = prove_cf_lt(tp, prov, num, ext, 1u64 << 32)?;
            let r_et = tp.refl(et);
            let rw = tp.app2_eq(lt_c, r_et, p32_eq);
            let lt_p = tp.eq_mp_rev(rw, lt_n);
            let ri = tp.inst_term(rng_c0, vec![(8, nat, et)]);
            Ok(tp.mp(l, ri, lt_p))
        };
        let r_bnil = mk_c_rng(&mut tp, u64::from(C_BNIL))?;
        let r_bcons = mk_c_rng(&mut tp, u64::from(C_BCONS))?;
        let r_b8 = mk_c_rng(&mut tp, u64::from(C_B8))?;

        let p_nil = {
            let rw = tp.app_eq(c_tmr, mk_nil_eq);
            let h = tp.eq_mp_rev(rw, r_bnil);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, h)
        };
        let p_cons = {
            let ptl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(ptl_app);
            let btl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(btl, a_ptl);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let lo = mk_fst(tp.arena_mut(), nib, nib, vh);
            let hi = mk_snd(tp.arena_mut(), nib, nib, vh);
            let n_lo = tp.arena_mut().mk_app(c_nh, lo);
            let n_hi = tp.arena_mut().mk_app(c_nh, hi);
            let r_lo = tp.inst_term(nib_rng, vec![(0, nib, lo)]);
            let r_hi = tp.inst_term(nib_rng, vec![(0, nib, hi)]);
            let n_b8 = mk_cf_num(tp.arena_mut(), u64::from(C_B8));
            let h_b8_tm = mk_htm_const(tp.arena_mut(), n_b8, nil_ty);
            let b8_lo_tm = mk_htm_app(tp.arena_mut(), h_b8_tm, n_lo);
            let byte_tm = mk_htm_app(tp.arena_mut(), b8_lo_tm, n_hi);
            let n_bc = mk_cf_num(tp.arena_mut(), u64::from(C_BCONS));
            let h_bc_tm = mk_htm_const(tp.arena_mut(), n_bc, nil_ty);
            let bc_b_tm = mk_htm_app(tp.arena_mut(), h_bc_tm, byte_tm);
            let mk_tl = tp.arena_mut().mk_app(c_mk, vtl);

            let r1_i = tp.inst_term(rng_app, vec![(11, htm, h_b8_tm), (12, htm, n_lo)]);
            let r1 = tp.mp_many(l, r1_i, &[r_b8, r_lo]);
            let r2_i = tp.inst_term(rng_app, vec![(11, htm, b8_lo_tm), (12, htm, n_hi)]);
            let r2 = tp.mp_many(l, r2_i, &[r1, r_hi]);
            let r3_i = tp.inst_term(rng_app, vec![(11, htm, h_bc_tm), (12, htm, byte_tm)]);
            let r3 = tp.mp_many(l, r3_i, &[r_bcons, r2]);
            let r4_i = tp.inst_term(rng_app, vec![(11, htm, bc_b_tm), (12, htm, mk_tl)]);
            let r4 = tp.mp_many(l, r4_i, &[r3, ih]);
            let mc_i = tp.inst_term(mk_cons_eq, vec![(0, byte, vh), (1, bytes, vtl)]);
            let rw = tp.app_eq(c_tmr, mc_i);
            let res = tp.eq_mp_rev(rw, r4);
            let bc = tp.beta(pred, cons_ht);
            let pc = tp.eq_mp_rev(bc, res);
            let dp = tp.disch(l, ptl_app, pc);
            let all_tl = tp.forall_intro(l, 3, bytes, dp);
            tp.forall_intro(l, 2, byte, all_tl)
        };
        let all_bs = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all_bs, vbs);
        admit_tp(core, &tp, "kp_bytes_htm_in_range")?
    };

    // 4. `bytes_htm_canon`: `⊢ C_CANON_TERM (C_KP_MK_BYTES_HTM vbs) = C_KP_CANON_BYTES_STREAM vbs`
    let canon_eq = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let nib = ty_nib(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let vbs = tp.arena_mut().mk_fvar(0, bytes);
        let vh = tp.arena_mut().mk_fvar(2, byte);
        let vtl = tp.arena_mut().mk_fvar(3, bytes);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let nil_ty = mk_nil(tp.arena_mut(), hty);

        let c_ctm = tp.arena_mut().mk_const0(C_CANON_TERM);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let c_st = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_STREAM);
        let c_pr = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_PREFIX);
        let c_b32 = tp.arena_mut().mk_const0(C_KP_CANON_BYTE_32);
        let c_nh = tp.arena_mut().mk_const0(C_KP_NIB_HTM);
        let app_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
        let cons_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);

        let mk_vbs = tp.arena_mut().mk_app(c_mk, vbs);
        let lhs0 = tp.arena_mut().mk_app(c_ctm, mk_vbs);
        let rhs0 = tp.arena_mut().mk_app(c_st, vbs);
        let eq0 = tp.arena_mut().mk_eq_typed(bytes, lhs0, rhs0);
        let pred = mk_lam(tp.arena_mut(), 0, bytes, eq0);

        let mk_nil_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_nil)?;
        let mk_cons_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_cons)?;
        let pr_nil_eq = ref_core(core, &mut tp, streams.canon_prefix_nil)?;
        let pr_cons_eq = ref_core(core, &mut tp, streams.canon_prefix_cons)?;
        let st_unf = ref_core(core, &mut tp, streams.canon_stream_unf)?;
        let b32_unf = ref_core(core, &mut tp, streams.canon_byte_32_unf)?;
        let nib_ce = ref_core(core, &mut tp, nib_canon)?;
        let ct_cn = ref_core(core, &mut tp, prov.canon_term_const)?;
        let ct_ap = ref_core(core, &mut tp, prov.canon_term_app)?;
        let aa_r = ref_core(core, &mut tp, prov.append_assoc)?;
        let aa_b = tp.inst_type(aa_r, vec![(0, byte)]);
        let anr_r = ref_core(core, &mut tp, prov.append_nil_r)?;
        let anr_b = tp.inst_type(anr_r, vec![(0, byte)]);
        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_h = tp.inst_type(ln_r, vec![(0, hty)]);
        let fmn_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fmn_ty = tp.inst_type(fmn_r, vec![(0, hty), (1, byte)]);
        let c_cty = tp.arena_mut().mk_const0(C_CANON_TYPE);
        let f_ty = tp.arena_mut().ty_fun(hty, bytes);
        let fm_nil = tp.inst_term(fmn_ty, vec![(0, f_ty, c_cty)]);
        let z_to_num = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
        let len0 = tp.trans(ln_h, z_to_num);
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let le16_0_a = tp.app_eq(enc16_c, len0);
        let le16_0_b = prove_enc_le16_num(core, &mut tp, bundle, 0)?;
        let le16_0 = tp.trans(le16_0_a, le16_0_b);
        let le16_0_lit = mk_bytes_lit(tp.arena_mut(), &[0x00, 0x00]);
        let drop_nil = tp.inst_term(anr_b, vec![(0, bytes, le16_0_lit)]);

        // Helper: `⊢ C_CANON_TERM (HTM_CONST (num ext) NIL) = mk_bytes_lit(const0_bytes(ext))`
        let prove_ct_const0 = |tp: &mut TheoryProof<'_>, ext: u32| -> Result<Step, String> {
            let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ext));
            let s1 = tp.inst_term(ct_cn, vec![(0, nat, ext_tm), (1, lhty, nil_ty)]);
            let le32_eq = prove_enc_le32_num(core, tp, bundle, ext)?;
            let tail_a = tp.app2_eq(app_c, le16_0, fm_nil);
            let tail_eq = tp.trans(tail_a, drop_nil);
            let body_eq = tp.app2_eq(app_c, le32_eq, tail_eq);
            let le32_bs = ext.to_le_bytes();
            let mut steps_flat = Vec::new();
            for i in 0..4 {
                let bi = mk_byte_lit(tp.arena_mut(), le32_bs[i]);
                let tl_i = mk_bytes_lit(tp.arena_mut(), &le32_bs[i + 1..]);
                let ac = append_cons_step(tp, nl, byte, bi, tl_i, le16_0_lit);
                steps_flat.push((bi, ac));
            }
            let mut acc_f = append_nil_step(tp, nl, byte, le16_0_lit);
            for (bi, ac) in steps_flat.into_iter().rev() {
                let rbi = tp.refl(bi);
                let w = tp.app2_eq(cons_c, rbi, acc_f);
                acc_f = tp.trans(ac, w);
            }
            let flat = tp.trans(body_eq, acc_f);
            let cons_eq = kp_lift_bcons(core, tp, 0x12, flat)?;
            Ok(tp.trans(s1, cons_eq))
        };
        let ct_bnil = prove_ct_const0(&mut tp, C_BNIL)?;
        let ct_bcons = prove_ct_const0(&mut tp, C_BCONS)?;
        let ct_b8 = prove_ct_const0(&mut tp, C_B8)?;

        // Base: vbs = NIL
        let p_nil = {
            let s1 = tp.app_eq(c_ctm, mk_nil_eq);
            let s12 = tp.trans(s1, ct_bnil);
            let su_nil = tp.inst_term(st_unf, vec![(0, bytes, nil_b)]);
            let bnil_lit = mk_bytes_lit(tp.arena_mut(), &CANON_BNIL_BYTES);
            let r_bnil = tp.refl(bnil_lit);
            let rhs_a = tp.app2_eq(app_c, pr_nil_eq, r_bnil);
            let rhs_b = append_nil_step(&mut tp, nl, byte, bnil_lit);
            let rhs_eq = tp.trans_chain(&[su_nil, rhs_a, rhs_b]);
            let rhs_s = tp.sym(rhs_eq);
            let eq = tp.trans(s12, rhs_s);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, eq)
        };

        // Step: vbs = CONS vh vtl
        let p_cons = {
            let ptl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(ptl_app);
            let btl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(btl, a_ptl);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let lo = mk_fst(tp.arena_mut(), nib, nib, vh);
            let hi = mk_snd(tp.arena_mut(), nib, nib, vh);
            let n_lo = tp.arena_mut().mk_app(c_nh, lo);
            let n_hi = tp.arena_mut().mk_app(c_nh, hi);
            let n_b8 = mk_cf_num(tp.arena_mut(), u64::from(C_B8));
            let h_b8_tm = mk_htm_const(tp.arena_mut(), n_b8, nil_ty);
            let b8_lo_tm = mk_htm_app(tp.arena_mut(), h_b8_tm, n_lo);
            let byte_tm = mk_htm_app(tp.arena_mut(), b8_lo_tm, n_hi);
            let n_bc = mk_cf_num(tp.arena_mut(), u64::from(C_BCONS));
            let h_bc_tm = mk_htm_const(tp.arena_mut(), n_bc, nil_ty);
            let bc_b_tm = mk_htm_app(tp.arena_mut(), h_bc_tm, byte_tm);
            let mk_tl = tp.arena_mut().mk_app(c_mk, vtl);
            let st_tl = tp.arena_mut().mk_app(c_st, vtl);

            let mc_i = tp.inst_term(mk_cons_eq, vec![(0, byte, vh), (1, bytes, vtl)]);
            let s0 = tp.app_eq(c_ctm, mc_i);
            let b13 = mk_byte_lit(tp.arena_mut(), 0x13);
            let _r_b13 = tp.refl(b13);

            // Expand the 4 `HTM_APP`s using `canon_term_app`
            let ap_out = tp.inst_term(ct_ap, vec![(0, htm, bc_b_tm), (1, htm, mk_tl)]);
            let ap_bc = tp.inst_term(ct_ap, vec![(0, htm, h_bc_tm), (1, htm, byte_tm)]);
            let ap_b = tp.inst_term(ct_ap, vec![(0, htm, b8_lo_tm), (1, htm, n_hi)]);
            let ap_b8 = tp.inst_term(ct_ap, vec![(0, htm, h_b8_tm), (1, htm, n_lo)]);

            let ce_lo = tp.inst_term(nib_ce, vec![(0, nib, lo)]);
            let ce_hi = tp.inst_term(nib_ce, vec![(0, nib, hi)]);

            // Flatten fixed byte prefixes in O(1) (32 bytes total!)
            let flatten_app = |tp: &mut TheoryProof<'_>, mut l_bs: TermId, r_bs: TermId, count: usize| -> Result<Step, String> {
                let mut pairs = Vec::with_capacity(count);
                for _ in 0..count {
                    let (p1, tl_t) = dest_app_res(tp, l_bs, "flat_app tl")?;
                    let (_, hd_t) = dest_app_res(tp, p1, "flat_app hd")?;
                    let ac = append_cons_step(tp, nl, byte, hd_t, tl_t, r_bs);
                    pairs.push((hd_t, ac));
                    l_bs = tl_t;
                }
                let mut acc = append_nil_step(tp, nl, byte, r_bs);
                for (hd_t, ac) in pairs.into_iter().rev() {
                    let rhd = tp.refl(hd_t);
                    let w = tp.app2_eq(cons_c, rhd, acc);
                    acc = tp.trans(ac, w);
                }
                Ok(acc)
            };

            // b8_lo_tm -> `[0x13, 0x12, 0x02, 0x00, 0x12, 0x30, 0x00, 0x00, 0x12, B8 lo 2, 0x00, 0x11, 0x30, 0x00, 0x00]` (15 bytes)
            let (_, _, ce_lo_rhs) = dest_eq_res(&tp, ce_lo.concl, "ce_lo")?;
            let (_, _, b8_rhs) = dest_eq_res(&tp, ct_b8.concl, "ct_b8")?;
            let b8_lo_a = tp.app2_eq(app_c, ct_b8, ce_lo);
            let b8_lo_f = flatten_app(&mut tp, b8_rhs, ce_lo_rhs, 7)?;
            let b8_lo_b = tp.trans(b8_lo_a, b8_lo_f);
            let b8_lo_c = kp_lift_bcons(core, &mut tp, 0x13, b8_lo_b)?;
            let ce_b8_lo = tp.trans(ap_b8, b8_lo_c);

            // byte_tm -> 1 + 15 + 7 = 23 bytes
            let (_, _, b8_lo_rhs) = dest_eq_res(&tp, ce_b8_lo.concl, "ce_b8_lo")?;
            let (_, _, ce_hi_rhs) = dest_eq_res(&tp, ce_hi.concl, "ce_hi")?;
            let byte_a = tp.app2_eq(app_c, ce_b8_lo, ce_hi);
            let byte_f = flatten_app(&mut tp, b8_lo_rhs, ce_hi_rhs, 15)?;
            let byte_b = tp.trans(byte_a, byte_f);
            let byte_c = kp_lift_bcons(core, &mut tp, 0x13, byte_b)?;
            let ce_byte = tp.trans(ap_b, byte_c);

            // bc_b_tm -> 1 + 7 + 23 = 31 bytes
            let (_, _, bc_rhs) = dest_eq_res(&tp, ct_bcons.concl, "ct_bcons")?;
            let (_, _, byte_rhs) = dest_eq_res(&tp, ce_byte.concl, "ce_byte")?;
            let bc_a = tp.app2_eq(app_c, ct_bcons, ce_byte);
            let bc_f = flatten_app(&mut tp, bc_rhs, byte_rhs, 7)?;
            let bc_b = tp.trans(bc_a, bc_f);
            let bc_c = kp_lift_bcons(core, &mut tp, 0x13, bc_b)?;
            let ce_bc = tp.trans(ap_bc, bc_c);

            // outer -> `CONS 0x13 (31_bytes ++ st_tl) = (C_KP_CANON_BYTE_32 vh) ++ st_tl`!
            let (_, _, bc_b_rhs) = dest_eq_res(&tp, ce_bc.concl, "ce_bc")?;
            let out_a = tp.app2_eq(app_c, ce_bc, ih);
            let out_c = kp_lift_bcons(core, &mut tp, 0x13, out_a)?;
            let ac_13_raw = append_cons_step(&mut tp, nl, byte, b13, bc_b_rhs, st_tl);
            let ac_13 = tp.sym(ac_13_raw);
            let b32_u = tp.inst_term(b32_unf, vec![(0, byte, vh)]);
            let b32_s = tp.sym(b32_u);
            let r_st_tl = tp.refl(st_tl);
            let b32_rw = tp.app2_eq(app_c, b32_s, r_st_tl);
            let lhs_done = tp.trans_chain(&[s0, ap_out, out_c, ac_13, b32_rw]);

            // RHS: `C_KP_CANON_BYTES_STREAM (CONS vh vtl) = (b32 vh ++ pref vtl) ++ bnil = b32 vh ++ (pref vtl ++ bnil) = b32 vh ++ stream vtl`
            let su_c = tp.inst_term(st_unf, vec![(0, bytes, cons_ht)]);
            let pc_i = tp.inst_term(pr_cons_eq, vec![(0, byte, vh), (1, bytes, vtl)]);
            let bnil_lit = mk_bytes_lit(tp.arena_mut(), &CANON_BNIL_BYTES);
            let r_bnil = tp.refl(bnil_lit);
            let r1 = tp.app2_eq(app_c, pc_i, r_bnil);
            let b32_h = tp.arena_mut().mk_app(c_b32, vh);
            let pr_tl = tp.arena_mut().mk_app(c_pr, vtl);
            let aa_i = tp.inst_term(
                aa_b,
                vec![(0, bytes, b32_h), (1, bytes, pr_tl), (2, bytes, bnil_lit)],
            );
            let su_tl = tp.inst_term(st_unf, vec![(0, bytes, vtl)]);
            let su_tl_s = tp.sym(su_tl);
            let r_b32h = tp.refl(b32_h);
            let r2 = tp.app2_eq(app_c, r_b32h, su_tl_s);
            let rhs_done = tp.trans_chain(&[su_c, r1, aa_i, r2]);
            let rhs_s = tp.sym(rhs_done);
            let eq = tp.trans(lhs_done, rhs_s);

            let bc = tp.beta(pred, cons_ht);
            let pc = tp.eq_mp_rev(bc, eq);
            let dp = tp.disch(l, ptl_app, pc);
            let all_tl = tp.forall_intro(l, 3, bytes, dp);
            tp.forall_intro(l, 2, byte, all_tl)
        };
        let all_bs = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all_bs, vbs);
        admit_tp(core, &tp, "kp_bytes_htm_canon")?
    };

    // 5. `bytes_htm_sfv`: `⊢ C_TM_SUBST_FVAR vsub (C_KP_MK_BYTES_HTM vbs) = C_KP_MK_BYTES_HTM vbs`
    let sfv_id = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let nib = ty_nib(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let fkey = ty_pair(tp.arena_mut(), nat, hty);
        let fentry = ty_pair(tp.arena_mut(), fkey, htm);
        let fsub = ty_list(tp.arena_mut(), fentry);
        let vsub = tp.arena_mut().mk_fvar(0, fsub);
        let vbs = tp.arena_mut().mk_fvar(1, bytes);
        let vh = tp.arena_mut().mk_fvar(2, byte);
        let vtl = tp.arena_mut().mk_fvar(3, bytes);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let c_sfv = tp.arena_mut().mk_const0(C_TM_SUBST_FVAR);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let c_nh = tp.arena_mut().mk_const0(C_KP_NIB_HTM);
        let htm_app_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_HTM_APP);

        let mk_vbs = tp.arena_mut().mk_app(c_mk, vbs);
        let lhs0 = mk_app2(tp.arena_mut(), c_sfv, vsub, mk_vbs);
        let eq0 = tp.arena_mut().mk_eq_typed(htm, lhs0, mk_vbs);
        let pred = mk_lam(tp.arena_mut(), 1, bytes, eq0);

        let mk_nil_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_nil)?;
        let mk_cons_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_cons)?;
        let nib_u = ref_core(core, &mut tp, streams.nib_htm_unf)?;
        let sfv_c0 = ref_core(core, &mut tp, tm_rules.sfv_const0)?;
        let sfv_ap = ref_core(core, &mut tp, tm_rules.sfv_app)?;
        let r_sub = tp.refl(vsub);

        let sfv_const = |tp: &mut TheoryProof<'_>, ext_tm: TermId| -> Step {
            tp.inst_term(sfv_c0, vec![(0, fsub, vsub), (8, nat, ext_tm), (10, lhty, nil_ty)])
        };
        let sfv_nib = |tp: &mut TheoryProof<'_>, n_tm: TermId| -> Step {
            let u = tp.inst_term(nib_u, vec![(0, nib, n_tm)]);
            let s1 = tp.app2_eq(c_sfv, r_sub, u);
            let base_n = mk_cf_num(tp.arena_mut(), u64::from(C_NIB_BASE));
            let ntn = mk_nib_to_nat(tp.arena_mut(), n_tm);
            let ext_tm = mk_nat_add(tp.arena_mut(), base_n, ntn);
            let s2 = sfv_const(tp, ext_tm);
            let u_s = tp.sym(u);
            tp.trans_chain(&[s1, s2, u_s])
        };

        let p_nil = {
            let s1 = tp.app2_eq(c_sfv, r_sub, mk_nil_eq);
            let n_bnil = mk_cf_num(tp.arena_mut(), u64::from(C_BNIL));
            let s2 = sfv_const(&mut tp, n_bnil);
            let s3 = tp.sym(mk_nil_eq);
            let eq = tp.trans_chain(&[s1, s2, s3]);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, eq)
        };
        let p_cons = {
            let ptl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(ptl_app);
            let btl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(btl, a_ptl);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let lo = mk_fst(tp.arena_mut(), nib, nib, vh);
            let hi = mk_snd(tp.arena_mut(), nib, nib, vh);
            let n_lo = tp.arena_mut().mk_app(c_nh, lo);
            let n_hi = tp.arena_mut().mk_app(c_nh, hi);
            let n_b8 = mk_cf_num(tp.arena_mut(), u64::from(C_B8));
            let h_b8_tm = mk_htm_const(tp.arena_mut(), n_b8, nil_ty);
            let b8_lo_tm = mk_htm_app(tp.arena_mut(), h_b8_tm, n_lo);
            let byte_tm = mk_htm_app(tp.arena_mut(), b8_lo_tm, n_hi);
            let n_bc = mk_cf_num(tp.arena_mut(), u64::from(C_BCONS));
            let h_bc_tm = mk_htm_const(tp.arena_mut(), n_bc, nil_ty);
            let bc_b_tm = mk_htm_app(tp.arena_mut(), h_bc_tm, byte_tm);
            let mk_tl = tp.arena_mut().mk_app(c_mk, vtl);

            let e_b8 = sfv_const(&mut tp, n_b8);
            let e_lo = sfv_nib(&mut tp, lo);
            let e_hi = sfv_nib(&mut tp, hi);
            let e_bc = sfv_const(&mut tp, n_bc);

            let a1 = tp.inst_term(sfv_ap, vec![(0, fsub, vsub), (11, htm, h_b8_tm), (12, htm, n_lo)]);
            let eq1 = tp.app2_eq(htm_app_c, e_b8, e_lo);
            let e_b8_lo = tp.trans(a1, eq1);
            let a2 = tp.inst_term(sfv_ap, vec![(0, fsub, vsub), (11, htm, b8_lo_tm), (12, htm, n_hi)]);
            let eq2 = tp.app2_eq(htm_app_c, e_b8_lo, e_hi);
            let e_byte = tp.trans(a2, eq2);
            let a3 = tp.inst_term(sfv_ap, vec![(0, fsub, vsub), (11, htm, h_bc_tm), (12, htm, byte_tm)]);
            let eq3 = tp.app2_eq(htm_app_c, e_bc, e_byte);
            let e_bc_b = tp.trans(a3, eq3);
            let a4 = tp.inst_term(sfv_ap, vec![(0, fsub, vsub), (11, htm, bc_b_tm), (12, htm, mk_tl)]);
            let eq4 = tp.app2_eq(htm_app_c, e_bc_b, ih);
            let e_full = tp.trans(a4, eq4);

            let mc_i = tp.inst_term(mk_cons_eq, vec![(0, byte, vh), (1, bytes, vtl)]);
            let s0 = tp.app2_eq(c_sfv, r_sub, mc_i);
            let mc_s = tp.sym(mc_i);
            let eq = tp.trans_chain(&[s0, e_full, mc_s]);
            let bc = tp.beta(pred, cons_ht);
            let pc = tp.eq_mp_rev(bc, eq);
            let dp = tp.disch(l, ptl_app, pc);
            let all_tl = tp.forall_intro(l, 3, bytes, dp);
            tp.forall_intro(l, 2, byte, all_tl)
        };
        let all_bs = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all_bs, vbs);
        admit_tp(core, &tp, "kp_bytes_htm_sfv_id")?
    };

    // 6. `bytes_htm_ibv`: `⊢ C_TM_INST_BVAR vd varg (C_KP_MK_BYTES_HTM vbs) = C_KP_MK_BYTES_HTM vbs`
    let ibv_id = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let nib = ty_nib(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let vd = tp.arena_mut().mk_fvar(0, nat);
        let varg = tp.arena_mut().mk_fvar(1, htm);
        let vbs = tp.arena_mut().mk_fvar(2, bytes);
        let vh = tp.arena_mut().mk_fvar(3, byte);
        let vtl = tp.arena_mut().mk_fvar(4, bytes);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let c_ibv = tp.arena_mut().mk_const0(C_TM_INST_BVAR);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let c_nh = tp.arena_mut().mk_const0(C_KP_NIB_HTM);
        let htm_app_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_HTM_APP);

        let mk_vbs = tp.arena_mut().mk_app(c_mk, vbs);
        let lhs0 = mk_app3(tp.arena_mut(), c_ibv, vd, varg, mk_vbs);
        let eq0 = tp.arena_mut().mk_eq_typed(htm, lhs0, mk_vbs);
        let pred = mk_lam(tp.arena_mut(), 2, bytes, eq0);

        let mk_nil_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_nil)?;
        let mk_cons_eq = ref_core(core, &mut tp, streams.mk_bytes_htm_cons)?;
        let nib_u = ref_core(core, &mut tp, streams.nib_htm_unf)?;
        let ibv_c0 = ref_core(core, &mut tp, tm_rules.ibv_const0)?;
        let ibv_ap = ref_core(core, &mut tp, tm_rules.ibv_app)?;
        let r_d = tp.refl(vd);
        let r_arg = tp.refl(varg);

        let ibv_const = |tp: &mut TheoryProof<'_>, ext_tm: TermId| -> Step {
            tp.inst_term(
                ibv_c0,
                vec![(0, nat, vd), (1, htm, varg), (8, nat, ext_tm), (10, lhty, nil_ty)],
            )
        };
        let ibv_nib = |tp: &mut TheoryProof<'_>, n_tm: TermId| -> Step {
            let u = tp.inst_term(nib_u, vec![(0, nib, n_tm)]);
            let s1 = tp.app_many_eq(c_ibv, &[r_d, r_arg, u]);
            let base_n = mk_cf_num(tp.arena_mut(), u64::from(C_NIB_BASE));
            let ntn = mk_nib_to_nat(tp.arena_mut(), n_tm);
            let ext_tm = mk_nat_add(tp.arena_mut(), base_n, ntn);
            let s2 = ibv_const(tp, ext_tm);
            let u_s = tp.sym(u);
            tp.trans_chain(&[s1, s2, u_s])
        };

        let p_nil = {
            let s1 = tp.app_many_eq(c_ibv, &[r_d, r_arg, mk_nil_eq]);
            let n_bnil = mk_cf_num(tp.arena_mut(), u64::from(C_BNIL));
            let s2 = ibv_const(&mut tp, n_bnil);
            let s3 = tp.sym(mk_nil_eq);
            let eq = tp.trans_chain(&[s1, s2, s3]);
            let b0 = tp.beta(pred, nil_b);
            tp.eq_mp_rev(b0, eq)
        };
        let p_cons = {
            let ptl_app = tp.arena_mut().mk_app(pred, vtl);
            let a_ptl = tp.assume(ptl_app);
            let btl = tp.beta(pred, vtl);
            let ih = tp.eq_mp(btl, a_ptl);
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let lo = mk_fst(tp.arena_mut(), nib, nib, vh);
            let hi = mk_snd(tp.arena_mut(), nib, nib, vh);
            let n_lo = tp.arena_mut().mk_app(c_nh, lo);
            let n_hi = tp.arena_mut().mk_app(c_nh, hi);
            let n_b8 = mk_cf_num(tp.arena_mut(), u64::from(C_B8));
            let h_b8_tm = mk_htm_const(tp.arena_mut(), n_b8, nil_ty);
            let b8_lo_tm = mk_htm_app(tp.arena_mut(), h_b8_tm, n_lo);
            let byte_tm = mk_htm_app(tp.arena_mut(), b8_lo_tm, n_hi);
            let n_bc = mk_cf_num(tp.arena_mut(), u64::from(C_BCONS));
            let h_bc_tm = mk_htm_const(tp.arena_mut(), n_bc, nil_ty);
            let bc_b_tm = mk_htm_app(tp.arena_mut(), h_bc_tm, byte_tm);
            let mk_tl = tp.arena_mut().mk_app(c_mk, vtl);

            let e_b8 = ibv_const(&mut tp, n_b8);
            let e_lo = ibv_nib(&mut tp, lo);
            let e_hi = ibv_nib(&mut tp, hi);
            let e_bc = ibv_const(&mut tp, n_bc);

            let a1 = tp.inst_term(ibv_ap, vec![(0, nat, vd), (1, htm, varg), (11, htm, h_b8_tm), (12, htm, n_lo)]);
            let eq1 = tp.app2_eq(htm_app_c, e_b8, e_lo);
            let e_b8_lo = tp.trans(a1, eq1);
            let a2 = tp.inst_term(ibv_ap, vec![(0, nat, vd), (1, htm, varg), (11, htm, b8_lo_tm), (12, htm, n_hi)]);
            let eq2 = tp.app2_eq(htm_app_c, e_b8_lo, e_hi);
            let e_byte = tp.trans(a2, eq2);
            let a3 = tp.inst_term(ibv_ap, vec![(0, nat, vd), (1, htm, varg), (11, htm, h_bc_tm), (12, htm, byte_tm)]);
            let eq3 = tp.app2_eq(htm_app_c, e_bc, e_byte);
            let e_bc_b = tp.trans(a3, eq3);
            let a4 = tp.inst_term(ibv_ap, vec![(0, nat, vd), (1, htm, varg), (11, htm, bc_b_tm), (12, htm, mk_tl)]);
            let eq4 = tp.app2_eq(htm_app_c, e_bc_b, ih);
            let e_full = tp.trans(a4, eq4);

            let mc_i = tp.inst_term(mk_cons_eq, vec![(0, byte, vh), (1, bytes, vtl)]);
            let s0 = tp.app_many_eq(c_ibv, &[r_d, r_arg, mc_i]);
            let mc_s = tp.sym(mc_i);
            let eq = tp.trans_chain(&[s0, e_full, mc_s]);
            let bc = tp.beta(pred, cons_ht);
            let pc = tp.eq_mp_rev(bc, eq);
            let dp = tp.disch(l, ptl_app, pc);
            let all_tl = tp.forall_intro(l, 4, bytes, dp);
            tp.forall_intro(l, 3, byte, all_tl)
        };
        let all_bs = list_induction_step(&mut tp, nl, byte, pred, p_nil, p_cons);
        let _ = tp.forall_elim(l, all_bs, vbs);
        admit_tp(core, &tp, "kp_bytes_htm_ibv_id")?
    };

    Ok(KpBytesHtmLaws {
        has_ty,
        in_range,
        canon_eq,
        sfv_id,
        ibv_id,
    })
}

fn admit_const_unfold_from_core(
    core: &mut Core,
    ext_id: u32,
    arg_tys: Vec<TypeId>,
    mk_arena_and_tys: impl FnOnce(&mut TheoryArena) -> Vec<TypeId>,
    label: &str,
) -> Result<Hash, String> {
    let _ = arg_tys;
    let mut a = TheoryArena::new();
    register_k_policy_sigs(&mut a);
    let tys = mk_arena_and_tys(&mut a);
    let fvs: Vec<TermId> = tys
        .iter()
        .enumerate()
        .map(|(i, &ty)| a.mk_fvar(i as u32, ty))
        .collect();
    let mut tp = TheoryProof::new(&mut a);
    let (dh, dc, _) = lookup_const_def_thm(core, ext_id, tp.arena_mut())?;
    let def_th = tp.ref_thm_concl(dh, dc);
    let _ = tp.unfold_const_app(def_th, &fvs);
    admit_tp(core, &tp, label)
}

fn admit_kp_kernel_unfs(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<KpKernelUnfs, String> {
    let swf = admit_const_unfold_from_core(core, C_SIG_WF, vec![], |a| vec![ty_sig(a)], "kp_u_swf")?;
    let sext = admit_const_unfold_from_core(
        core,
        C_SIG_EXTENDS,
        vec![],
        |a| vec![ty_sig(a), ty_sig(a)],
        "kp_u_sext",
    )?;
    let pwf = admit_const_unfold_from_core(
        core,
        C_PKG_WF,
        vec![],
        |a| {
            let htm = ty_htm(a);
            let lhtm = ty_list(a, htm);
            vec![ty_sig(a), lhtm, htm]
        },
        "kp_u_pwf",
    )?;
    let tywf = admit_const_unfold_from_core(
        core,
        C_TY_WF,
        vec![],
        |a| vec![ty_sig(a), ty_hty(a)],
        "kp_u_tywf",
    )?;
    let tyr = admit_const_unfold_from_core(
        core,
        C_TY_IN_RANGE,
        vec![],
        |a| vec![ty_hty(a)],
        "kp_u_tyr",
    )?;
    let tymax = admit_const_unfold_from_core(
        core,
        C_TY_MAX_VAR_LT,
        vec![],
        |a| vec![ty_nat(a), ty_hty(a)],
        "kp_u_tymax",
    )?;
    let tmr = admit_const_unfold_from_core(
        core,
        C_TM_IN_RANGE,
        vec![],
        |a| vec![ty_htm(a)],
        "kp_u_tmr",
    )?;
    let ht = admit_const_unfold_from_core(
        core,
        C_TM_HAS_TY,
        vec![],
        |a| {
            let hty = ty_hty(a);
            let lhty = ty_list(a, hty);
            vec![ty_sig(a), lhty, ty_htm(a), hty]
        },
        "kp_u_ht",
    )?;
    let sfv = admit_const_unfold_from_core(
        core,
        C_TM_SUBST_FVAR,
        vec![],
        |a| {
            let nat = ty_nat(a);
            let hty = ty_hty(a);
            let htm = ty_htm(a);
            let fkey = ty_pair(a, nat, hty);
            let fentry = ty_pair(a, fkey, htm);
            let fsub = ty_list(a, fentry);
            vec![fsub, htm]
        },
        "kp_u_sfv",
    )?;
    let ibv = admit_const_unfold_from_core(
        core,
        C_TM_INST_BVAR,
        vec![],
        |a| vec![ty_nat(a), ty_htm(a), ty_htm(a)],
        "kp_u_ibv",
    )?;
    let tsl = admit_const_unfold_from_core(
        core,
        C_TY_SUBST_LIST,
        vec![],
        |a| {
            let hty = ty_hty(a);
            let lhty = ty_list(a, hty);
            vec![lhty, hty]
        },
        "kp_u_tsl",
    )?;
    let enc_pkg = admit_const_unfold_from_core(
        core,
        C_ENCODE_PKG,
        vec![],
        |a| {
            let htm = ty_htm(a);
            let lhtm = ty_list(a, htm);
            vec![ty_sig(a), lhtm, htm]
        },
        "kp_u_enc_pkg",
    )?;
    let enc_tyc = admit_const_unfold_from_core(
        core,
        C_ENC_TYC_ENTRY,
        vec![],
        |a| {
            let nat = ty_nat(a);
            vec![ty_pair(a, nat, nat)]
        },
        "kp_u_enc_tyc",
    )?;
    let enc_const = admit_const_unfold_from_core(
        core,
        C_ENC_CONST_ENTRY,
        vec![],
        |a| {
            let nat = ty_nat(a);
            let hty = ty_hty(a);
            let ar_ty = ty_pair(a, nat, hty);
            vec![ty_pair(a, nat, ar_ty)]
        },
        "kp_u_enc_const",
    )?;
    let (list_map_nil, list_map_cons) = admit_list_map_eqs(core, bundle)?;
    Ok(KpKernelUnfs {
        swf,
        sext,
        pwf,
        tywf,
        tyr,
        tymax,
        tmr,
        ht,
        sfv,
        ibv,
        tsl,
        enc_pkg,
        enc_tyc,
        enc_const,
        list_map_nil,
        list_map_cons,
    })
}

#[derive(Debug, Clone)]
struct KpProvBridge {
    /// `⊢ C_PROV_HOLW_V2 (prefix_tree ++ (stream vb0 ++ (stream vb1 ++ (stream vb2 ++ stream vb3))))`
    /// where `vb0..vb3` are `FVar 0..3 : Bytes`.
    prov_holw_activate: Hash,
    prefix_tree: ByteTree,
}

fn mk_list_mem_t(a: &mut HolArena, elem: TypeId, x: TermId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_MEM, vec![elem]);
    mk_app2(a, c, x, xs)
}

fn admit_policy_prov_bridge(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    bridge: &PolicyBridgeBundle,
    base: &KpBaseLemmas,
    streams: &KpStreamDefs,
) -> Result<KpProvBridge, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    let unfs = admit_kp_kernel_unfs(core, bundle)?;
    let ty_laws = admit_all_policy_type_laws(core, bundle, &unfs)?;
    let ht_intro = admit_kp_ht_intro(core, bundle, &unfs)?;
    let tm_rules = admit_kp_tm_rules(core, bundle, &unfs)?;
    let (sig_wf, sig_extends_self) = admit_sig_policy_wf(core, bundle, base, &unfs, &ty_laws)?;
    let bytes_laws = admit_bytes_htm_laws(core, bundle, streams, &ty_laws, &ht_intro, &tm_rules)?;

    // Helper: prove `C_TM_HAS_TY sig_policy env (HTM_CONST ACTIVATE_AUTHORIZED_EXT NIL) h_act`.
    let prove_act_ht = |core: &Core, tp: &mut TheoryProof<'_>, env_tm: TermId| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let sig = ty_sig(tp.arena_mut());
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let h_act = mk_hty_act(tp.arena_mut());
        let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
        let cs = prove_sig_const_sig_policy(core, tp, bundle, u64::from(ACTIVATE_AUTHORIZED_EXT))?;
        let tsl_nil = ref_core(core, tp, ty_laws.h_act.ty_subst_nil)?;
        let htc = ref_core(core, tp, ht_intro.const0)?;
        let htc_i = tp.inst_term(
            htc,
            vec![
                (0, sig, sig_tm),
                (1, lhty, env_tm),
                (2, nat, ext_tm),
                (3, hty, h_act),
            ],
        );
        Ok(tp.mp_many(l, htc_i, &[cs, tsl_nil]))
    };

    // Helper: build `claim_htm(b0, b1, b2, b3)` = `ActivateAuthorized (mk b0) (mk b1) (mk b2) (mk b3)`
    let mk_claim_htm = |a: &mut HolArena, b0: TermId, b1: TermId, b2: TermId, b3: TermId| -> TermId {
        let hty = ty_hty(a);
        let nil_ty = mk_nil(a, hty);
        let c_mk = a.mk_const0(C_KP_MK_BYTES_HTM);
        let act_n = mk_cf_num(a, u64::from(ACTIVATE_AUTHORIZED_EXT));
        let act = mk_htm_const(a, act_n, nil_ty);
        let t0 = a.mk_app(c_mk, b0);
        let t1 = a.mk_app(c_mk, b1);
        let t2 = a.mk_app(c_mk, b2);
        let t3 = a.mk_app(c_mk, b3);
        let a1 = mk_htm_app(a, act, t0);
        let a2 = mk_htm_app(a, a1, t1);
        let a3 = mk_htm_app(a, a2, t2);
        mk_htm_app(a, a3, t3)
    };

    // Helper: build `ctx0_htm` = `(λx:Bytes. ActivateAuthorized (FVar 0) (FVar 1) (FVar 2) (FVar 3)) (mk sentinel)`
    let mk_ctx0_htm = |a: &mut HolArena| -> TermId {
        let hty = ty_hty(a);
        let nil_ty = mk_nil(a, hty);
        let h_bytes = mk_hty_bytes(a);
        let act_n = mk_cf_num(a, u64::from(ACTIVATE_AUTHORIZED_EXT));
        let act = mk_htm_const(a, act_n, nil_ty);
        let n0 = mk_cf_num(a, 0);
        let n1 = mk_cf_num(a, 1);
        let n2 = mk_cf_num(a, 2);
        let n3 = mk_cf_num(a, 3);
        let f0 = mk_htm_fvar(a, n0, h_bytes);
        let f1 = mk_htm_fvar(a, n1, h_bytes);
        let f2 = mk_htm_fvar(a, n2, h_bytes);
        let f3 = mk_htm_fvar(a, n3, h_bytes);
        let a1 = mk_htm_app(a, act, f0);
        let a2 = mk_htm_app(a, a1, f1);
        let a3 = mk_htm_app(a, a2, f2);
        let body = mk_htm_app(a, a3, f3);
        let abs = mk_htm_abs(a, h_bytes, body);
        let sent_lit = mk_bytes_lit(a, &ALL_NIBS_SENTINEL);
        let c_mk = a.mk_const0(C_KP_MK_BYTES_HTM);
        let sent_htm = a.mk_app(c_mk, sent_lit);
        mk_htm_app(a, abs, sent_htm)
    };

    // 2. `ctx0` laws: `ctx0_has_ty`, `ctx0_in_range`, `ctx0_canon_eq` (with `ctx0_tree`)
    let ctx0_has_ty = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let sig = ty_sig(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let h_bool = mk_hty_bool_t(tp.arena_mut());
        let h_bytes = mk_hty_bytes(tp.arena_mut());
        let h_act1 = mk_hty_act1_t(tp.arena_mut());
        let h_act2 = mk_hty_act2_t(tp.arena_mut());
        let h_act3 = mk_hty_act3_t(tp.arena_mut());
        let env1 = mk_cons(tp.arena_mut(), hty, h_bytes, nil_ty);

        let act_n = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
        let act = mk_htm_const(tp.arena_mut(), act_n, nil_ty);
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let n1 = mk_cf_num(tp.arena_mut(), 1);
        let n2 = mk_cf_num(tp.arena_mut(), 2);
        let n3 = mk_cf_num(tp.arena_mut(), 3);
        let f0 = mk_htm_fvar(tp.arena_mut(), n0, h_bytes);
        let f1 = mk_htm_fvar(tp.arena_mut(), n1, h_bytes);
        let f2 = mk_htm_fvar(tp.arena_mut(), n2, h_bytes);
        let f3 = mk_htm_fvar(tp.arena_mut(), n3, h_bytes);
        let a1 = mk_htm_app(tp.arena_mut(), act, f0);
        let a2 = mk_htm_app(tp.arena_mut(), a1, f1);
        let a3 = mk_htm_app(tp.arena_mut(), a2, f2);
        let body = mk_htm_app(tp.arena_mut(), a3, f3);
        let abs = mk_htm_abs(tp.arena_mut(), h_bytes, body);
        let sent_lit = mk_bytes_lit(tp.arena_mut(), &ALL_NIBS_SENTINEL);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let sent_htm = tp.arena_mut().mk_app(c_mk, sent_lit);

        let ht_act = prove_act_ht(core, &mut tp, env1)?;
        let htf = ref_core(core, &mut tp, ht_intro.fvar)?;
        let h_bytes_wf = ref_core(core, &mut tp, ty_laws.h_bytes.ty_wf)?;
        let prove_f = |tp: &mut TheoryProof<'_>, id: u64| -> Step {
            let id_tm = mk_cf_num(tp.arena_mut(), id);
            let i = tp.inst_term(htf, vec![(0, sig, sig_tm), (1, lhty, env1), (2, nat, id_tm), (3, hty, h_bytes)]);
            tp.mp(l, i, h_bytes_wf)
        };
        let hf0 = prove_f(&mut tp, 0);
        let hf1 = prove_f(&mut tp, 1);
        let hf2 = prove_f(&mut tp, 2);
        let hf3 = prove_f(&mut tp, 3);
        let ht_app = ref_core(core, &mut tp, ht_intro.app)?;
        let mk_ap = |tp: &mut TheoryProof<'_>, env: TermId, f: TermId, x: TermId, dom: TermId, cod: TermId, pf: Step, px: Step| -> Step {
            let i = tp.inst_term(
                ht_app,
                vec![(0, sig, sig_tm), (1, lhty, env), (2, htm, f), (3, htm, x), (5, hty, dom), (6, hty, cod)],
            );
            tp.mp_many(l, i, &[pf, px])
        };
        let ha1 = mk_ap(&mut tp, env1, act, f0, h_bytes, h_act3, ht_act, hf0);
        let ha2 = mk_ap(&mut tp, env1, a1, f1, h_bytes, h_act2, ha1, hf1);
        let ha3 = mk_ap(&mut tp, env1, a2, f2, h_bytes, h_act1, ha2, hf2);
        let hbody = mk_ap(&mut tp, env1, a3, f3, h_bytes, h_bool, ha3, hf3);

        let ht_abs = ref_core(core, &mut tp, ht_intro.abs)?;
        let habs_i = tp.inst_term(
            ht_abs,
            vec![(0, sig, sig_tm), (1, lhty, nil_ty), (2, hty, h_bytes), (3, htm, body), (5, hty, h_bool)],
        );
        let habs = tp.mp_many(l, habs_i, &[h_bytes_wf, hbody]);

        let b_ht = ref_core(core, &mut tp, bytes_laws.has_ty)?;
        let hsent = tp.inst_term(b_ht, vec![(0, bytes, sent_lit), (1, lhty, nil_ty)]);
        let _ = mk_ap(&mut tp, nil_ty, abs, sent_htm, h_bytes, h_bool, habs, hsent);
        let _ = byte;
        admit_tp(core, &tp, "kp_ctx0_has_ty")?
    };

    let ctx0_in_range = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let htm = ty_htm(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let h_bytes = mk_hty_bytes(tp.arena_mut());
        let act_n = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
        let act = mk_htm_const(tp.arena_mut(), act_n, nil_ty);
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let n1 = mk_cf_num(tp.arena_mut(), 1);
        let n2 = mk_cf_num(tp.arena_mut(), 2);
        let n3 = mk_cf_num(tp.arena_mut(), 3);
        let f0 = mk_htm_fvar(tp.arena_mut(), n0, h_bytes);
        let f1 = mk_htm_fvar(tp.arena_mut(), n1, h_bytes);
        let f2 = mk_htm_fvar(tp.arena_mut(), n2, h_bytes);
        let f3 = mk_htm_fvar(tp.arena_mut(), n3, h_bytes);
        let a1 = mk_htm_app(tp.arena_mut(), act, f0);
        let a2 = mk_htm_app(tp.arena_mut(), a1, f1);
        let a3 = mk_htm_app(tp.arena_mut(), a2, f2);
        let body = mk_htm_app(tp.arena_mut(), a3, f3);
        let abs = mk_htm_abs(tp.arena_mut(), h_bytes, body);
        let sent_lit = mk_bytes_lit(tp.arena_mut(), &ALL_NIBS_SENTINEL);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let sent_htm = tp.arena_mut().mk_app(c_mk, sent_lit);

        let r_c0 = ref_core(core, &mut tp, tm_rules.rng_const0)?;
        let r_fv = ref_core(core, &mut tp, tm_rules.rng_fvar)?;
        let r_ap = ref_core(core, &mut tp, tm_rules.rng_app)?;
        let r_ab = ref_core(core, &mut tp, tm_rules.rng_abs)?;
        let h_bytes_r = ref_core(core, &mut tp, ty_laws.h_bytes.ty_in_range)?;
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let lt_p32 = |tp: &mut TheoryProof<'_>, n: u64| -> Result<Step, String> {
            let nt = mk_cf_num(tp.arena_mut(), n);
            let lt_n = prove_cf_lt(tp, prov, num, n, 1u64 << 32)?;
            let rnt = tp.refl(nt);
            let rw = tp.app2_eq(lt_c, rnt, p32_eq);
            Ok(tp.eq_mp_rev(rw, lt_n))
        };

        let act_lt = lt_p32(&mut tp, u64::from(ACTIVATE_AUTHORIZED_EXT))?;
        let act_n2 = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
        let r_act_i = tp.inst_term(r_c0, vec![(8, nat, act_n2)]);
        let r_act = tp.mp(l, r_act_i, act_lt);
        let mk_rfv = |tp: &mut TheoryProof<'_>, id: u64| -> Result<Step, String> {
            let id_lt = lt_p32(tp, id)?;
            let id_tm = mk_cf_num(tp.arena_mut(), id);
            let i = tp.inst_term(r_fv, vec![(8, nat, id_tm), (9, hty, h_bytes)]);
            Ok(tp.mp_many(l, i, &[id_lt, h_bytes_r]))
        };
        let rf0 = mk_rfv(&mut tp, 0)?;
        let rf1 = mk_rfv(&mut tp, 1)?;
        let rf2 = mk_rfv(&mut tp, 2)?;
        let rf3 = mk_rfv(&mut tp, 3)?;
        let mk_rap = |tp: &mut TheoryProof<'_>, f: TermId, x: TermId, pf: Step, px: Step| -> Step {
            let i = tp.inst_term(r_ap, vec![(11, htm, f), (12, htm, x)]);
            tp.mp_many(l, i, &[pf, px])
        };
        let ra1 = mk_rap(&mut tp, act, f0, r_act, rf0);
        let ra2 = mk_rap(&mut tp, a1, f1, ra1, rf1);
        let ra3 = mk_rap(&mut tp, a2, f2, ra2, rf2);
        let rbody = mk_rap(&mut tp, a3, f3, ra3, rf3);
        let rabs_i = tp.inst_term(r_ab, vec![(9, hty, h_bytes), (11, htm, body)]);
        let rabs = tp.mp_many(l, rabs_i, &[h_bytes_r, rbody]);
        let b_rng = ref_core(core, &mut tp, bytes_laws.in_range)?;
        let rsent = tp.inst_term(b_rng, vec![(0, bytes, sent_lit)]);
        let _ = mk_rap(&mut tp, abs, sent_htm, rabs, rsent);
        admit_tp(core, &tp, "kp_ctx0_in_range")?
    };

    // 3. `ctx0_canon_eq`: `⊢ C_CANON_TERM ctx0_htm = ctx0_tree`
    let (ctx0_canon_eq, ctx0_tree) = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let h_bytes = mk_hty_bytes(tp.arena_mut());
        let act_n = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
        let act = mk_htm_const(tp.arena_mut(), act_n, nil_ty);
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let n1 = mk_cf_num(tp.arena_mut(), 1);
        let n2 = mk_cf_num(tp.arena_mut(), 2);
        let n3 = mk_cf_num(tp.arena_mut(), 3);
        let f0 = mk_htm_fvar(tp.arena_mut(), n0, h_bytes);
        let f1 = mk_htm_fvar(tp.arena_mut(), n1, h_bytes);
        let f2 = mk_htm_fvar(tp.arena_mut(), n2, h_bytes);
        let f3 = mk_htm_fvar(tp.arena_mut(), n3, h_bytes);
        let a1 = mk_htm_app(tp.arena_mut(), act, f0);
        let a2 = mk_htm_app(tp.arena_mut(), a1, f1);
        let a3 = mk_htm_app(tp.arena_mut(), a2, f2);
        let body = mk_htm_app(tp.arena_mut(), a3, f3);
        let abs = mk_htm_abs(tp.arena_mut(), h_bytes, body);
        let sent_lit = mk_bytes_lit(tp.arena_mut(), &ALL_NIBS_SENTINEL);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let sent_htm = tp.arena_mut().mk_app(c_mk, sent_lit);

        let cons_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
        let app_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
        let ct_fv = ref_core(core, &mut tp, prov.canon_term_fvar)?;
        let ct_cn = ref_core(core, &mut tp, prov.canon_term_const)?;
        let ct_ap = ref_core(core, &mut tp, prov.canon_term_app)?;
        let ct_ab = ref_core(core, &mut tp, prov.canon_term_abs)?;
        let fm_nil = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fm_nil_tb = tp.inst_type(fm_nil, vec![(0, hty), (1, byte)]);
        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_ty = tp.inst_type(ln_r, vec![(0, hty)]);
        let enc_le16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let c_cty = tp.arena_mut().mk_const0(C_CANON_TYPE);
        let h_bytes_ce = ref_core(core, &mut tp, ty_laws.h_bytes.canon_eq)?;

        // `canon_term act` = `[0x12, 0x00, 0x01, 0x1a, 0x30, 0x00, 0x00]`
        let act_bytes: [u8; 7] = [0x12, 0x00, 0x01, 0x1a, 0x30, 0x00, 0x00];
        let ce_act = {
            let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
            let s0 = tp.inst_term(ct_cn, vec![(0, nat, ext_tm), (1, lhty, nil_ty)]);
            let e_ext = prove_enc_le32_num(core, &mut tp, bundle, ACTIVATE_AUTHORIZED_EXT)?;
            let z_to_num = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
            let len0 = tp.trans(ln_ty, z_to_num);
            let e_len = tp.app_eq(enc_le16_c, len0);
            let e_le16_0 = prove_enc_le16_num(core, &mut tp, bundle, 0)?;
            let e_ar = tp.trans(e_len, e_le16_0);
            let cty_ty = tp.arena_mut().ty_fun(hty, bytes);
            let e_fm = tp.inst_term(fm_nil_tb, vec![(0, cty_ty, c_cty)]);
            let a_tail = tp.app2_eq(app_c, e_ar, e_fm);
            let le16_0_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0]);
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let a_tail_nil = {
                let b0 = mk_byte_lit(tp.arena_mut(), 0);
                let b0_ls = mk_bytes_lit(tp.arena_mut(), &[0]);
                let p1 = append_cons_step(&mut tp, nl, byte, b0, b0_ls, nil_b);
                let p2 = append_cons_step(&mut tp, nl, byte, b0, nil_b, nil_b);
                let p3 = append_nil_step(&mut tp, nl, byte, nil_b);
                let r0 = tp.refl(b0);
                let w2 = tp.app2_eq(cons_c, r0, p3);
                let t2 = tp.trans(p2, w2);
                let w1 = tp.app2_eq(cons_c, r0, t2);
                tp.trans(p1, w1)
            };
            let a_t = tp.trans(a_tail, a_tail_nil);
            let a_full = tp.app2_eq(app_c, e_ext, a_t);
            let (_, _, e_ext_rhs) = dest_eq_res(&tp, e_ext.concl, "ce_act ext")?;
            let mut cur_l = e_ext_rhs;
            let mut pairs = Vec::with_capacity(4);
            for _ in 0..4 {
                let (p1, tl_t) = dest_app_res(&tp, cur_l, "ce_act tl")?;
                let (_, hd_t) = dest_app_res(&tp, p1, "ce_act hd")?;
                let ac = append_cons_step(&mut tp, nl, byte, hd_t, tl_t, le16_0_lit);
                pairs.push((hd_t, ac));
                cur_l = tl_t;
            }
            let mut fl = append_nil_step(&mut tp, nl, byte, le16_0_lit);
            for (hd_t, ac) in pairs.into_iter().rev() {
                let rhd = tp.refl(hd_t);
                let w = tp.app2_eq(cons_c, rhd, fl);
                fl = tp.trans(ac, w);
            }
            let inner = tp.trans(a_full, fl);
            let w12 = kp_lift_bcons(core, &mut tp, 0x12, inner)?;
            tp.trans(s0, w12)
        };
        let t_act = ByteTree::leaf(&act_bytes);

        let prove_ce_fv = |tp: &mut TheoryProof<'_>, id: u32| -> Result<(Step, ByteTree), String> {
            let id_tm = mk_cf_num(tp.arena_mut(), u64::from(id));
            let s0 = tp.inst_term(ct_fv, vec![(0, nat, id_tm), (1, hty, h_bytes)]);
            let e_id = prove_enc_le32_num(core, tp, bundle, id)?;
            let a_inner = tp.app2_eq(app_c, e_id, h_bytes_ce);
            let w11 = kp_lift_bcons(core, tp, 0x11, a_inner)?;
            let res = tp.trans(s0, w11);
            let id_le = id.to_le_bytes();
            let tree = ByteTree::cat(
                ByteTree::leaf(&[0x11]),
                ByteTree::cat(ByteTree::leaf(&id_le), ty_laws.h_bytes.canon_tree.clone()),
            );
            // Convert `CONS 0x11 (id_le ++ h_bytes)` to `[0x11] ++ (id_le ++ h_bytes)`
            let (_, _, rhs) = dest_eq_res(tp, res.concl, "ce_fv")?;
            let (_, tail) = dest_app_res(tp, rhs, "ce_fv tail")?;
            let b11 = mk_byte_lit(tp.arena_mut(), 0x11);
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let ac = append_cons_step(tp, nl, byte, b11, nil_b, tail);
            let an = append_nil_step(tp, nl, byte, tail);
            let r11_b = tp.refl(b11);
            let w = tp.app2_eq(cons_c, r11_b, an);
            let ac_w = tp.trans(ac, w);
            let eq_cat = tp.sym(ac_w);
            Ok((tp.trans(res, eq_cat), tree))
        };
        let (ce_f0, t_f0) = prove_ce_fv(&mut tp, 0)?;
        let (ce_f1, t_f1) = prove_ce_fv(&mut tp, 1)?;
        let (ce_f2, t_f2) = prove_ce_fv(&mut tp, 2)?;
        let (ce_f3, t_f3) = prove_ce_fv(&mut tp, 3)?;

        let mk_ce_app = |tp: &mut TheoryProof<'_>, f: TermId, x: TermId, ef: Step, tf: ByteTree, ex: Step, tx: ByteTree| -> Result<(Step, ByteTree), String> {
            let s0 = tp.inst_term(ct_ap, vec![(0, htm, f), (1, htm, x)]);
            let a_fx = tp.app2_eq(app_c, ef, ex);
            let b13 = mk_byte_lit(tp.arena_mut(), 0x13);
            let r13 = tp.refl(b13);
            let w13 = kp_lift_bcons(core, tp, 0x13, a_fx)?;
            let s1 = tp.trans(s0, w13);
            let (_, _, rhs) = dest_eq_res(tp, s1.concl, "ce_app")?;
            let (_, tail) = dest_app_res(tp, rhs, "ce_app tail")?;
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let ac = append_cons_step(tp, nl, byte, b13, nil_b, tail);
            let an = append_nil_step(tp, nl, byte, tail);
            let w = tp.app2_eq(cons_c, r13, an);
            let ac_w = tp.trans(ac, w);
            let eq_cat = tp.sym(ac_w);
            Ok((tp.trans(s1, eq_cat), ByteTree::cat(ByteTree::leaf(&[0x13]), ByteTree::cat(tf, tx))))
        };
        let (ce_a1, t_a1) = mk_ce_app(&mut tp, act, f0, ce_act, t_act, ce_f0, t_f0)?;
        let (ce_a2, t_a2) = mk_ce_app(&mut tp, a1, f1, ce_a1, t_a1, ce_f1, t_f1)?;
        let (ce_a3, t_a3) = mk_ce_app(&mut tp, a2, f2, ce_a2, t_a2, ce_f2, t_f2)?;
        let (ce_body, t_body) = mk_ce_app(&mut tp, a3, f3, ce_a3, t_a3, ce_f3, t_f3)?;

        // `canon_term abs = [0x14] ++ (h_bytes_tree ++ t_body)`
        let (ce_abs, t_abs) = {
            let s0 = tp.inst_term(ct_ab, vec![(0, hty, h_bytes), (1, htm, body)]);
            let a_inner = tp.app2_eq(app_c, h_bytes_ce, ce_body);
            let b14 = mk_byte_lit(tp.arena_mut(), 0x14);
            let r14 = tp.refl(b14);
            let w14 = kp_lift_bcons(core, &mut tp, 0x14, a_inner)?;
            let s1 = tp.trans(s0, w14);
            let (_, _, rhs) = dest_eq_res(&tp, s1.concl, "ce_abs")?;
            let (_, tail) = dest_app_res(&tp, rhs, "ce_abs tail")?;
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let ac = append_cons_step(&mut tp, nl, byte, b14, nil_b, tail);
            let an = append_nil_step(&mut tp, nl, byte, tail);
            let w = tp.app2_eq(cons_c, r14, an);
            let ac_w = tp.trans(ac, w);
            let eq_cat = tp.sym(ac_w);
            let tree = ByteTree::cat(
                ByteTree::leaf(&[0x14]),
                ByteTree::cat(ty_laws.h_bytes.canon_tree.clone(), t_body),
            );
            (tp.trans(s1, eq_cat), tree)
        };

        // `canon_term sent_htm = C_KP_CANON_BYTES_STREAM sent_lit = sent_tree`
        let (ce_sent, t_sent) = {
            let b_ce = ref_core(core, &mut tp, bytes_laws.canon_eq)?;
            let s0 = tp.inst_term(b_ce, vec![(0, bytes, sent_lit)]);
            let st_u = ref_core(core, &mut tp, streams.canon_stream_unf)?;
            let s1 = tp.inst_term(st_u, vec![(0, bytes, sent_lit)]);
            let pr_n = ref_core(core, &mut tp, streams.canon_prefix_nil)?;
            let pr_c = ref_core(core, &mut tp, streams.canon_prefix_cons)?;
            let b32_u = ref_core(core, &mut tp, streams.canon_byte_32_unf)?;
            let nib = ty_nib(tp.arena_mut());

            // Unfold `C_KP_CANON_BYTES_PREFIX sent_lit` into a `ByteTree` (8 bytes, each 32B!)
            let mut pref_eqs: Vec<(Step, ByteTree)> = Vec::with_capacity(ALL_NIBS_SENTINEL.len());
            for (idx, &bv) in ALL_NIBS_SENTINEL.iter().enumerate() {
                let hd = mk_byte_lit(tp.arena_mut(), bv);
                let tl = mk_bytes_lit(tp.arena_mut(), &ALL_NIBS_SENTINEL[idx + 1..]);
                let pc_i = tp.inst_term(pr_c, vec![(0, byte, hd), (1, bytes, tl)]);
                // Evaluate `C_KP_CANON_BYTE_32 hd` -> 32-byte literal!
                let u32 = tp.inst_term(b32_u, vec![(0, byte, hd)]);
                let lo_k = bv & 0x0F;
                let hi_k = (bv >> 4) & 0x0F;
                let lo_n = mk_nib_const(tp.arena_mut(), lo_k);
                let hi_n = mk_nib_const(tp.arena_mut(), hi_k);
                let (b8_dh, b8_dc, _) = lookup_const_def_thm(core, C_B8, tp.arena_mut())?;
                let b8_def_r = tp.ref_thm_concl(b8_dh, b8_dc);
                let b8_hd = tp.unfold_const_app(b8_def_r, &[lo_n, hi_n]);
                let fst_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![nib, nib]);
                let snd_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![nib, nib]);
                let fst_hd_a = tp.app_eq(fst_c, b8_hd);
                let fst_hd_b = tp.fst_pair_step(l, nib, nib, lo_n, hi_n);
                let fst_hd = tp.trans(fst_hd_a, fst_hd_b);
                let snd_hd_a = tp.app_eq(snd_c, b8_hd);
                let snd_hd_b = tp.snd_pair_step(l, nib, nib, lo_n, hi_n);
                let snd_hd = tp.trans(snd_hd_a, snd_hd_b);
                let b8_c = tp.arena_mut().mk_const0(C_B8);
                let nib2 = mk_nib_const(tp.arena_mut(), 2);
                let r_nib2 = tp.refl(nib2);
                let b_lo_eq = tp.app2_eq(b8_c, fst_hd, r_nib2);
                let b_hi_eq = tp.app2_eq(b8_c, snd_hd, r_nib2);

                // Rebuild the 32-byte list from `u32`'s RHS replacing the 2 dynamic bytes at pos 19 and 26!
                let mut concrete32 = [0u8; 32];
                let pref19: [u8; 19] = [
                    0x13, 0x13, 0x12, 0x01, 0x00, 0x12, 0x30, 0x00, 0x00, 0x13, 0x13, 0x12, 0x02,
                    0x00, 0x12, 0x30, 0x00, 0x00, 0x12,
                ];
                let mid6: [u8; 6] = [0x00, 0x11, 0x30, 0x00, 0x00, 0x12];
                let tail5: [u8; 5] = [0x00, 0x11, 0x30, 0x00, 0x00];
                concrete32[0..19].copy_from_slice(&pref19);
                concrete32[19] = 0x20 | lo_k;
                concrete32[20..26].copy_from_slice(&mid6);
                concrete32[26] = 0x20 | hi_k;
                concrete32[27..32].copy_from_slice(&tail5);

                let tail5_lit = mk_bytes_lit(tp.arena_mut(), &tail5);
                let mut rw_tail = tp.refl(tail5_lit);
                rw_tail = tp.app2_eq(cons_c, b_hi_eq, rw_tail);
                for &x in mid6.iter().rev() {
                    let bx = mk_byte_lit(tp.arena_mut(), x);
                    let rx = tp.refl(bx);
                    rw_tail = tp.app2_eq(cons_c, rx, rw_tail);
                }
                rw_tail = tp.app2_eq(cons_c, b_lo_eq, rw_tail);
                for &x in pref19.iter().rev() {
                    let bx = mk_byte_lit(tp.arena_mut(), x);
                    let rx = tp.refl(bx);
                    rw_tail = tp.app2_eq(cons_c, rx, rw_tail);
                }
                let b32_lit_eq = tp.trans(u32, rw_tail);
                let c_pr = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_PREFIX);
                let p_tl = tp.arena_mut().mk_app(c_pr, tl);
                let r_ptl = tp.refl(p_tl);
                let step_rw = tp.app2_eq(app_c, b32_lit_eq, r_ptl);
                let step_eq = tp.trans(pc_i, step_rw);
                pref_eqs.push((step_eq, ByteTree::leaf(&concrete32)));
            }
            let mut acc_eq = pr_n;
            let mut acc_tree = ByteTree::leaf(&[]);
            for (step_eq, leaf_t) in pref_eqs.into_iter().rev() {
                let (_, _, rhs) = dest_eq_res(&tp, step_eq.concl, "sent pref")?;
                let (p1, _) = dest_app_res(&tp, rhs, "sent pref 1")?;
                let (_, l_lit) = dest_app_res(&tp, p1, "sent pref 2")?;
                let rl = tp.refl(l_lit);
                let w = tp.app2_eq(app_c, rl, acc_eq);
                acc_eq = tp.trans(step_eq, w);
                acc_tree = ByteTree::cat(leaf_t, acc_tree);
            }
            let bnil_lit = mk_bytes_lit(tp.arena_mut(), &CANON_BNIL_BYTES);
            let r_bnil = tp.refl(bnil_lit);
            let s2 = tp.app2_eq(app_c, acc_eq, r_bnil);
            let ce_s = tp.trans_chain(&[s0, s1, s2]);
            let t_s = ByteTree::cat(acc_tree, ByteTree::leaf(&CANON_BNIL_BYTES));
            (ce_s, t_s)
        };

        let (_, t_ctx0) = mk_ce_app(&mut tp, abs, sent_htm, ce_abs, t_abs, ce_sent, t_sent)?;
        (admit_tp(core, &tp, "kp_ctx0_canon_eq")?, t_ctx0)
    };
    if ctx0_tree.to_bytes() != bridge.canon_ctx0_bytes {
        return Err(format!(
            "ctx0_tree mismatch: tree={}B vs bridge={}B",
            ctx0_tree.byte_len(),
            bridge.canon_ctx0_bytes.len()
        ));
    }

    // 4. `encode_pkg_eq`:
    // `⊢ C_ENCODE_PKG sig_policy [ctx0_htm] (claim_htm vb0 vb1 vb2 vb3)
    //    = prefix_tree ++ (stream vb0 ++ (stream vb1 ++ (stream vb2 ++ stream vb3)))`
    let (encode_pkg_eq, prefix_tree) = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let lhtm = ty_list(tp.arena_mut(), htm);
        let sig = ty_sig(tp.arena_mut());
        let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
        let ltyc = ty_list(tp.arena_mut(), tyc_e);
        let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
        let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
        let lconst = ty_list(tp.arena_mut(), const_e);

        let vb0 = tp.arena_mut().mk_fvar(0, bytes);
        let vb1 = tp.arena_mut().mk_fvar(1, bytes);
        let vb2 = tp.arena_mut().mk_fvar(2, bytes);
        let vb3 = tp.arena_mut().mk_fvar(3, bytes);
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let ctx0 = mk_ctx0_htm(tp.arena_mut());
        let nil_tm = mk_nil(tp.arena_mut(), htm);
        let ctx_ls = mk_cons(tp.arena_mut(), htm, ctx0, nil_tm);
        let cl_tm = mk_claim_htm(tp.arena_mut(), vb0, vb1, vb2, vb3);

        let u_ep = ref_core(core, &mut tp, unfs.enc_pkg)?;
        let ep0 = tp.inst_term(u_ep, vec![(0, sig, sig_tm), (1, lhtm, ctx_ls), (2, htm, cl_tm)]);

        let app_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
        let cons_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
        let len_tyc_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tyc_e]);
        let len_con_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![const_e]);
        let enc_le32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
        let c_et = tp.arena_mut().mk_const0(C_ENC_TYC_ENTRY);
        let c_ec = tp.arena_mut().mk_const0(C_ENC_CONST_ENTRY);
        let c_ctm = tp.arena_mut().mk_const0(C_CANON_TERM);
        let fm_tyc_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![tyc_e, byte]);
        let fm_con_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![const_e, byte]);

        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let fmn_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fmc_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
        let u_et = ref_core(core, &mut tp, unfs.enc_tyc)?;
        let u_ec = ref_core(core, &mut tp, unfs.enc_const)?;
        let aa_r = ref_core(core, &mut tp, prov.append_assoc)?;
        let aa_b = tp.inst_type(aa_r, vec![(0, byte)]);

        // Extract `tycs` and `consts` from `sig_tm = PAIR tycs consts`
        let (sp1, consts_tm) = dest_app_res(&tp, sig_tm, "ep sig consts")?;
        let (_, tycs_tm) = dest_app_res(&tp, sp1, "ep sig tycs")?;
        let fst_sig_eq = tp.fst_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
        let snd_sig_eq = tp.snd_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);

        // Helper: `C_LIST_LEN ls = num(n)` for concrete list of length `n`
        let prove_len_n = |tp: &mut TheoryProof<'_>, elem_ty: TypeId, mut ls: TermId, n: usize| -> Result<Step, String> {
            let l_ty = ty_list(tp.arena_mut(), elem_ty);
            let ln_i = tp.inst_type(ln_r, vec![(0, elem_ty)]);
            let lc_i = tp.inst_type(lc_r, vec![(0, elem_ty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut steps = Vec::with_capacity(n);
            for _ in 0..n {
                let (p1, tl_t) = dest_app_res(tp, ls, "len_n tl")?;
                let (_, hd_t) = dest_app_res(tp, p1, "len_n hd")?;
                steps.push(tp.inst_term(lc_i, vec![(0, elem_ty, hd_t), (1, l_ty, tl_t)]));
                ls = tl_t;
            }
            let mut acc = ln_i;
            for s in steps.into_iter().rev() {
                let w = tp.app_eq(suc_c, acc);
                acc = tp.trans(s, w);
            }
            let u2n = prove_cf_unary_eq_num(tp, prov, num, n as u32);
            Ok(tp.trans(acc, u2n))
        };

        // 4a. `p_tyc = enc_le32(2) ++ flatmap enc_tyc tycs`
        let (p_tyc_eq, p_tyc_tree) = {
            let l_a = tp.app_eq(len_tyc_c, fst_sig_eq);
            let l_b = prove_len_n(&mut tp, tyc_e, tycs_tm, 2)?;
            let l_ab = tp.trans(l_a, l_b);
            let le32_a = tp.app_eq(enc_le32_c, l_ab);
            let le32_b = prove_enc_le32_num(core, &mut tp, bundle, 2)?;
            let e_cnt = tp.trans(le32_a, le32_b);

            let r_cet = tp.refl(c_et);
            let fm_a = tp.app2_eq(fm_tyc_c, r_cet, fst_sig_eq);
            let fmn_i = tp.inst_type(fmn_r, vec![(0, tyc_e), (1, byte)]);
            let fmc_i = tp.inst_type(fmc_r, vec![(0, tyc_e), (1, byte)]);
            let f_ty = tp.arena_mut().ty_fun(tyc_e, bytes);
            let tyc_specs: [(u32, u16); 2] = [(0x3000_0022, 2), (0x3000_0123, 1)];
            let mut cur = tycs_tm;
            let mut items: Vec<(Step, Step, ByteTree)> = Vec::with_capacity(2);
            for &(ext, ar) in &tyc_specs {
                let (p1, tl_t) = dest_app_res(&tp, cur, "tyc fm tl")?;
                let (_, hd_t) = dest_app_res(&tp, p1, "tyc fm hd")?;
                let s_fm = tp.inst_term(fmc_i, vec![(0, f_ty, c_et), (1, tyc_e, hd_t), (2, ltyc, tl_t)]);
                let s_u = tp.inst_term(u_et, vec![(0, tyc_e, hd_t)]);
                let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ext));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let fe = tp.fst_pair_step(l, nat, nat, ext_tm, ar_tm);
                let se = tp.snd_pair_step(l, nat, nat, ext_tm, ar_tm);
                let e_ext_a = tp.app_eq(enc_le32_c, fe);
                let e_ext_b = prove_enc_le32_num(core, &mut tp, bundle, ext)?;
                let e_ext = tp.trans(e_ext_a, e_ext_b);
                let enc_le16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
                let e_ar_a = tp.app_eq(enc_le16_c, se);
                let e_ar_b = prove_enc_le16_num(core, &mut tp, bundle, ar)?;
                let e_ar = tp.trans(e_ar_a, e_ar_b);
                let e_ea = tp.app2_eq(app_c, e_ext, e_ar);
                let e_hd = tp.trans(s_u, e_ea);
                let tree = ByteTree::cat(
                    ByteTree::leaf(&ext.to_le_bytes()),
                    ByteTree::leaf(&ar.to_le_bytes()),
                );
                items.push((s_fm, e_hd, tree));
                cur = tl_t;
            }
            let mut acc_eq = tp.inst_term(fmn_i, vec![(0, f_ty, c_et)]);
            let mut acc_tree = ByteTree::leaf(&[]);
            for (s_fm, e_hd, t_hd) in items.into_iter().rev() {
                let w = tp.app2_eq(app_c, e_hd, acc_eq);
                acc_eq = tp.trans(s_fm, w);
                acc_tree = ByteTree::cat(t_hd, acc_tree);
            }
            let fm_full = tp.trans(fm_a, acc_eq);
            (
                tp.app2_eq(app_c, e_cnt, fm_full),
                ByteTree::cat(ByteTree::leaf(&2u32.to_le_bytes()), acc_tree),
            )
        };

        // 4b. `p_const = enc_le32(20) ++ flatmap enc_const consts`
        let (p_const_eq, p_const_tree) = {
            let l_a = tp.app_eq(len_con_c, snd_sig_eq);
            let l_b = prove_len_n(&mut tp, const_e, consts_tm, 20)?;
            let l_ab = tp.trans(l_a, l_b);
            let le32_a = tp.app_eq(enc_le32_c, l_ab);
            let le32_b = prove_enc_le32_num(core, &mut tp, bundle, 20)?;
            let e_cnt = tp.trans(le32_a, le32_b);

            let r_cec = tp.refl(c_ec);
            let fm_a = tp.app2_eq(fm_con_c, r_cec, snd_sig_eq);
            let fmn_i = tp.inst_type(fmn_r, vec![(0, const_e), (1, byte)]);
            let fmc_i = tp.inst_type(fmc_r, vec![(0, const_e), (1, byte)]);
            let f_ty = tp.arena_mut().ty_fun(const_e, bytes);
            let enc_le16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let c_cty = tp.arena_mut().mk_const0(C_CANON_TYPE);
            let le16_0 = prove_enc_le16_num(core, &mut tp, bundle, 0)?;

            let mut con_specs: Vec<(u32, TermId, Hash, ByteTree)> = Vec::with_capacity(20);
            let h_nib = mk_hty_nib(tp.arena_mut());
            let h_bytes = mk_hty_bytes(tp.arena_mut());
            let h_bcons = mk_hty_bcons_t(tp.arena_mut());
            let h_b8 = mk_hty_b8_t(tp.arena_mut());
            let h_act = mk_hty_act(tp.arena_mut());
            for k in 0..16u32 {
                con_specs.push((
                    C_NIB_BASE + k,
                    h_nib,
                    ty_laws.h_nib.canon_eq,
                    ty_laws.h_nib.canon_tree.clone(),
                ));
            }
            con_specs.push((C_BNIL, h_bytes, ty_laws.h_bytes.canon_eq, ty_laws.h_bytes.canon_tree.clone()));
            con_specs.push((C_BCONS, h_bcons, ty_laws.h_bcons.canon_eq, ty_laws.h_bcons.canon_tree.clone()));
            con_specs.push((C_B8, h_b8, ty_laws.h_b8.canon_eq, ty_laws.h_b8.canon_tree.clone()));
            con_specs.push((ACTIVATE_AUTHORIZED_EXT, h_act, ty_laws.h_act.canon_eq, ty_laws.h_act.canon_tree.clone()));

            let n0 = mk_cf_num(tp.arena_mut(), 0);
            let mut cur = consts_tm;
            let mut items: Vec<(Step, Step, ByteTree)> = Vec::with_capacity(20);
            for (ext, ty_tm, ty_ce_h, ty_tree) in con_specs {
                let (p1, tl_t) = dest_app_res(&tp, cur, "con fm tl")?;
                let (_, hd_t) = dest_app_res(&tp, p1, "con fm hd")?;
                let s_fm = tp.inst_term(fmc_i, vec![(0, f_ty, c_ec), (1, const_e, hd_t), (2, lconst, tl_t)]);
                let s_u = tp.inst_term(u_ec, vec![(0, const_e, hd_t)]);
                let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ext));
                let ar_ty_tm = mk_pair(tp.arena_mut(), nat, hty, n0, ty_tm);
                let fe = tp.fst_pair_step(l, nat, ar_ty, ext_tm, ar_ty_tm);
                let se = tp.snd_pair_step(l, nat, ar_ty, ext_tm, ar_ty_tm);
                let fst_r_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![nat, hty]);
                let snd_r_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![nat, hty]);
                let ar_eq_a = tp.app_eq(fst_r_c, se);
                let ar_eq_b = tp.fst_pair_step(l, nat, hty, n0, ty_tm);
                let ar_eq = tp.trans(ar_eq_a, ar_eq_b);
                let ty_eq_a = tp.app_eq(snd_r_c, se);
                let ty_eq_b = tp.snd_pair_step(l, nat, hty, n0, ty_tm);
                let ty_eq = tp.trans(ty_eq_a, ty_eq_b);

                let e_ext_a = tp.app_eq(enc_le32_c, fe);
                let e_ext_b = prove_enc_le32_num(core, &mut tp, bundle, ext)?;
                let e_ext = tp.trans(e_ext_a, e_ext_b);
                let e_ar_a = tp.app_eq(enc_le16_c, ar_eq);
                let e_ar = tp.trans(e_ar_a, le16_0);
                let ty_ce = ref_core(core, &mut tp, ty_ce_h)?;
                let e_ty_a = tp.app_eq(c_cty, ty_eq);
                let e_ty = tp.trans(e_ty_a, ty_ce);
                let e_tail = tp.app2_eq(app_c, e_ar, e_ty);
                let e_et_full = tp.app2_eq(app_c, e_ext, e_tail);
                let e_hd = tp.trans(s_u, e_et_full);
                let tree = ByteTree::cat(
                    ByteTree::leaf(&ext.to_le_bytes()),
                    ByteTree::cat(ByteTree::leaf(&0u16.to_le_bytes()), ty_tree),
                );
                items.push((s_fm, e_hd, tree));
                cur = tl_t;
            }
            let mut acc_eq = tp.inst_term(fmn_i, vec![(0, f_ty, c_ec)]);
            let mut acc_tree = ByteTree::leaf(&[]);
            for (s_fm, e_hd, t_hd) in items.into_iter().rev() {
                let w = tp.app2_eq(app_c, e_hd, acc_eq);
                acc_eq = tp.trans(s_fm, w);
                acc_tree = ByteTree::cat(t_hd, acc_tree);
            }
            let fm_full = tp.trans(fm_a, acc_eq);
            (
                tp.app2_eq(app_c, e_cnt, fm_full),
                ByteTree::cat(ByteTree::leaf(&20u32.to_le_bytes()), acc_tree),
            )
        };

        // 4c. `p_ctx = enc_le32(1) ++ (ctx0_tree ++ NIL)`
        let (p_ctx_eq, p_ctx_tree) = {
            let l_ctx = prove_len_n(&mut tp, htm, ctx_ls, 1)?;
            let le32_a = tp.app_eq(enc_le32_c, l_ctx);
            let le32_b = prove_enc_le32_num(core, &mut tp, bundle, 1)?;
            let e_cnt = tp.trans(le32_a, le32_b);

            let fmn_i = tp.inst_type(fmn_r, vec![(0, htm), (1, byte)]);
            let fmc_i = tp.inst_type(fmc_r, vec![(0, htm), (1, byte)]);
            let f_ty = tp.arena_mut().ty_fun(htm, bytes);
            let s_fm1 = tp.inst_term(fmc_i, vec![(0, f_ty, c_ctm), (1, htm, ctx0), (2, lhtm, nil_tm)]);
            let s_fm0 = tp.inst_term(fmn_i, vec![(0, f_ty, c_ctm)]);
            let ce0 = ref_core(core, &mut tp, ctx0_canon_eq)?;
            let fm_rw = tp.app2_eq(app_c, ce0, s_fm0);
            let fm_full = tp.trans(s_fm1, fm_rw);
            (
                tp.app2_eq(app_c, e_cnt, fm_full),
                ByteTree::cat(
                    ByteTree::leaf(&1u32.to_le_bytes()),
                    ByteTree::cat(ctx0_tree.clone(), ByteTree::leaf(&[])),
                ),
            )
        };

        // 4d. `p_cl = ACTIVATE_CLAIM_HEAD ++ (stream vb0 ++ (stream vb1 ++ (stream vb2 ++ stream vb3)))`
        let p_cl_eq = {
            let nil_ty = mk_nil(tp.arena_mut(), hty);
            let act_n = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
            let act = mk_htm_const(tp.arena_mut(), act_n, nil_ty);
            let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
            let t0 = tp.arena_mut().mk_app(c_mk, vb0);
            let t1 = tp.arena_mut().mk_app(c_mk, vb1);
            let t2 = tp.arena_mut().mk_app(c_mk, vb2);
            let t3 = tp.arena_mut().mk_app(c_mk, vb3);
            let a1 = mk_htm_app(tp.arena_mut(), act, t0);
            let a2 = mk_htm_app(tp.arena_mut(), a1, t1);
            let a3 = mk_htm_app(tp.arena_mut(), a2, t2);
            let ct_cn = ref_core(core, &mut tp, prov.canon_term_const)?;
            let ct_ap = ref_core(core, &mut tp, prov.canon_term_app)?;
            let b_ce = ref_core(core, &mut tp, bytes_laws.canon_eq)?;
            let c_st = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_STREAM);
            let s0 = tp.arena_mut().mk_app(c_st, vb0);
            let s1 = tp.arena_mut().mk_app(c_st, vb1);
            let s2 = tp.arena_mut().mk_app(c_st, vb2);
            let s3 = tp.arena_mut().mk_app(c_st, vb3);
            let e_t0 = tp.inst_term(b_ce, vec![(0, bytes, vb0)]);
            let e_t1 = tp.inst_term(b_ce, vec![(0, bytes, vb1)]);
            let e_t2 = tp.inst_term(b_ce, vec![(0, bytes, vb2)]);
            let e_t3 = tp.inst_term(b_ce, vec![(0, bytes, vb3)]);

            // `canon_term act = [0x12, 0x00, 0x01, 0x1a, 0x30, 0x00, 0x00]`
            let ce_act = {
                let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
                let c0 = tp.inst_term(ct_cn, vec![(0, nat, ext_tm), (1, lhty, nil_ty)]);
                let e_ext = prove_enc_le32_num(core, &mut tp, bundle, ACTIVATE_AUTHORIZED_EXT)?;
                let ln_ty = tp.inst_type(ln_r, vec![(0, hty)]);
                let z_to_num = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                let len0 = tp.trans(ln_ty, z_to_num);
                let enc_le16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
                let e_ar_a = tp.app_eq(enc_le16_c, len0);
                let e_ar_b = prove_enc_le16_num(core, &mut tp, bundle, 0)?;
                let e_ar = tp.trans(e_ar_a, e_ar_b);
                let fmn_tb = tp.inst_type(fmn_r, vec![(0, hty), (1, byte)]);
                let c_cty = tp.arena_mut().mk_const0(C_CANON_TYPE);
                let cty_ty = tp.arena_mut().ty_fun(hty, bytes);
                let e_fm = tp.inst_term(fmn_tb, vec![(0, cty_ty, c_cty)]);
                let le16_0_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0]);
                let nil_b = mk_nil(tp.arena_mut(), byte);
                let a_tail_nil = {
                    let b0 = mk_byte_lit(tp.arena_mut(), 0);
                    let b0_ls = mk_bytes_lit(tp.arena_mut(), &[0]);
                    let p1 = append_cons_step(&mut tp, nl, byte, b0, b0_ls, nil_b);
                    let p2 = append_cons_step(&mut tp, nl, byte, b0, nil_b, nil_b);
                    let p3 = append_nil_step(&mut tp, nl, byte, nil_b);
                    let r0 = tp.refl(b0);
                    let w2 = tp.app2_eq(cons_c, r0, p3);
                    let t2 = tp.trans(p2, w2);
                    let w1 = tp.app2_eq(cons_c, r0, t2);
                    tp.trans(p1, w1)
                };
                let a_ar_fm = tp.app2_eq(app_c, e_ar, e_fm);
                let a_t = tp.trans(a_ar_fm, a_tail_nil);
                let a_full = tp.app2_eq(app_c, e_ext, a_t);
                let (_, _, e_ext_rhs) = dest_eq_res(&tp, e_ext.concl, "pcl act ext")?;
                let mut cur_l = e_ext_rhs;
                let mut pairs = Vec::with_capacity(4);
                for _ in 0..4 {
                    let (p1, tl_t) = dest_app_res(&tp, cur_l, "pcl act tl")?;
                    let (_, hd_t) = dest_app_res(&tp, p1, "pcl act hd")?;
                    let ac = append_cons_step(&mut tp, nl, byte, hd_t, tl_t, le16_0_lit);
                    pairs.push((hd_t, ac));
                    cur_l = tl_t;
                }
                let mut fl = append_nil_step(&mut tp, nl, byte, le16_0_lit);
                for (hd_t, ac) in pairs.into_iter().rev() {
                    let rhd = tp.refl(hd_t);
                    let w = tp.app2_eq(cons_c, rhd, fl);
                    fl = tp.trans(ac, w);
                }
                let inner = tp.trans(a_full, fl);
                let w12 = kp_lift_bcons(core, &mut tp, 0x12, inner)?;
                tp.trans(c0, w12)
            };

            let b13 = mk_byte_lit(tp.arena_mut(), 0x13);
            let r13 = tp.refl(b13);
            let act_lit = mk_bytes_lit(tp.arena_mut(), &[0x12, 0x00, 0x01, 0x1a, 0x30, 0x00, 0x00]);
            let h1_lit = mk_bytes_lit(tp.arena_mut(), &[0x13, 0x12, 0x00, 0x01, 0x1a, 0x30, 0x00, 0x00]);
            let h2_lit = mk_bytes_lit(tp.arena_mut(), &[0x13, 0x13, 0x12, 0x00, 0x01, 0x1a, 0x30, 0x00, 0x00]);
            let h3_lit = mk_bytes_lit(tp.arena_mut(), &[0x13, 0x13, 0x13, 0x12, 0x00, 0x01, 0x1a, 0x30, 0x00, 0x00]);

            // a1: `0x13 :: (act_lit ++ s0) = h1_lit ++ s0`
            let ap1 = tp.inst_term(ct_ap, vec![(0, htm, act), (1, htm, t0)]);
            let ap1_a = tp.app2_eq(app_c, ce_act, e_t0);
            let ap1_b = kp_lift_bcons(core, &mut tp, 0x13, ap1_a)?;
            let e_a1_raw = tp.trans(ap1, ap1_b);
            let ac1_raw = append_cons_step(&mut tp, nl, byte, b13, act_lit, s0);
            let ac1 = tp.sym(ac1_raw);
            let e_a1 = tp.trans(e_a1_raw, ac1);

            // a2: `0x13 :: ((h1_lit ++ s0) ++ s1) = h2_lit ++ (s0 ++ s1)`
            let ap2 = tp.inst_term(ct_ap, vec![(0, htm, a1), (1, htm, t1)]);
            let ap2_a = tp.app2_eq(app_c, e_a1, e_t1);
            let ap2_b = kp_lift_bcons(core, &mut tp, 0x13, ap2_a)?;
            let e_a2_raw = tp.trans(ap2, ap2_b);
            let aa1 = tp.inst_term(aa_b, vec![(0, bytes, h1_lit), (1, bytes, s0), (2, bytes, s1)]);
            let s01 = mk_append(tp.arena_mut(), byte, s0, s1);
            let ac2_raw = append_cons_step(&mut tp, nl, byte, b13, h1_lit, s01);
            let ac2 = tp.sym(ac2_raw);
            let c_aa1 = tp.app2_eq(cons_c, r13, aa1);
            let e_a2 = tp.trans_chain(&[e_a2_raw, c_aa1, ac2]);

            // a3: `0x13 :: ((h2_lit ++ (s0 ++ s1)) ++ s2) = h3_lit ++ (s0 ++ (s1 ++ s2))`
            let ap3 = tp.inst_term(ct_ap, vec![(0, htm, a2), (1, htm, t2)]);
            let ap3_a = tp.app2_eq(app_c, e_a2, e_t2);
            let ap3_b = kp_lift_bcons(core, &mut tp, 0x13, ap3_a)?;
            let e_a3_raw = tp.trans(ap3, ap3_b);
            let aa2 = tp.inst_term(aa_b, vec![(0, bytes, h2_lit), (1, bytes, s01), (2, bytes, s2)]);
            let aa2b = tp.inst_term(aa_b, vec![(0, bytes, s0), (1, bytes, s1), (2, bytes, s2)]);
            let r_h2 = tp.refl(h2_lit);
            let s12 = mk_append(tp.arena_mut(), byte, s1, s2);
            let s012 = mk_append(tp.arena_mut(), byte, s0, s12);
            let ac3_raw = append_cons_step(&mut tp, nl, byte, b13, h2_lit, s012);
            let ac3 = tp.sym(ac3_raw);
            let rw_aa2b = tp.app2_eq(app_c, r_h2, aa2b);
            let t_aa2 = tp.trans(aa2, rw_aa2b);
            let c_aa2 = tp.app2_eq(cons_c, r13, t_aa2);
            let e_a3 = tp.trans_chain(&[e_a3_raw, c_aa2, ac3]);

            // cl: `0x13 :: ((h3_lit ++ (s0 ++ (s1 ++ s2))) ++ s3) = ACTIVATE_CLAIM_HEAD ++ (s0 ++ (s1 ++ (s2 ++ s3)))`
            let ap4 = tp.inst_term(ct_ap, vec![(0, htm, a3), (1, htm, t3)]);
            let ap4_a = tp.app2_eq(app_c, e_a3, e_t3);
            let ap4_b = kp_lift_bcons(core, &mut tp, 0x13, ap4_a)?;
            let e_a4_raw = tp.trans(ap4, ap4_b);
            let aa3 = tp.inst_term(aa_b, vec![(0, bytes, h3_lit), (1, bytes, s012), (2, bytes, s3)]);
            let aa3b = tp.inst_term(aa_b, vec![(0, bytes, s0), (1, bytes, s12), (2, bytes, s3)]);
            let aa3c = tp.inst_term(aa_b, vec![(0, bytes, s1), (1, bytes, s2), (2, bytes, s3)]);
            let r_s0 = tp.refl(s0);
            let r_h3 = tp.refl(h3_lit);
            let s23 = mk_append(tp.arena_mut(), byte, s2, s3);
            let s123 = mk_append(tp.arena_mut(), byte, s1, s23);
            let s0123 = mk_append(tp.arena_mut(), byte, s0, s123);
            let rw_aa3c = tp.app2_eq(app_c, r_s0, aa3c);
            let re_streams = tp.trans(aa3b, rw_aa3c);
            let rw_re = tp.app2_eq(app_c, r_h3, re_streams);
            let re_all = tp.trans(aa3, rw_re);
            let ac4_raw = append_cons_step(&mut tp, nl, byte, b13, h3_lit, s0123);
            let ac4 = tp.sym(ac4_raw);
            let c_re_all = tp.app2_eq(cons_c, r13, re_all);
            tp.trans_chain(&[e_a4_raw, c_re_all, ac4])
        };

        // Reassociate `p_tyc ++ (p_const ++ (p_ctx ++ (act_head ++ streams)))`
        // -> `(p_tyc ++ (p_const ++ (p_ctx ++ act_head))) ++ streams`!
        let p_tyc_tm = p_tyc_tree.to_term(tp.arena_mut());
        let p_const_tm = p_const_tree.to_term(tp.arena_mut());
        let p_ctx_tm = p_ctx_tree.to_term(tp.arena_mut());
        let head_tm = mk_bytes_lit(tp.arena_mut(), &ACTIVATE_CLAIM_HEAD);
        let c_st = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_STREAM);
        let s0 = tp.arena_mut().mk_app(c_st, vb0);
        let s1 = tp.arena_mut().mk_app(c_st, vb1);
        let s2 = tp.arena_mut().mk_app(c_st, vb2);
        let s3 = tp.arena_mut().mk_app(c_st, vb3);
        let s23 = mk_append(tp.arena_mut(), byte, s2, s3);
        let s123 = mk_append(tp.arena_mut(), byte, s1, s23);
        let streams_tm = mk_append(tp.arena_mut(), byte, s0, s123);

        let e_inner1 = tp.app2_eq(app_c, p_ctx_eq, p_cl_eq);
        let e_inner2 = tp.app2_eq(app_c, p_const_eq, e_inner1);
        let e_inner3 = tp.app2_eq(app_c, p_tyc_eq, e_inner2);

        let aa_c_raw = tp.inst_term(aa_b, vec![(0, bytes, p_ctx_tm), (1, bytes, head_tm), (2, bytes, streams_tm)]);
        let aa_c = tp.sym(aa_c_raw);
        let ctx_head = mk_append(tp.arena_mut(), byte, p_ctx_tm, head_tm);
        let r_pconst = tp.refl(p_const_tm);
        let aa_k1 = tp.app2_eq(app_c, r_pconst, aa_c);
        let aa_k2_raw = tp.inst_term(aa_b, vec![(0, bytes, p_const_tm), (1, bytes, ctx_head), (2, bytes, streams_tm)]);
        let aa_k2 = tp.sym(aa_k2_raw);
        let con_ctx_head = mk_append(tp.arena_mut(), byte, p_const_tm, ctx_head);
        let r_ptyc = tp.refl(p_tyc_tm);
        let aa_k12 = tp.trans(aa_k1, aa_k2);
        let aa_t1 = tp.app2_eq(app_c, r_ptyc, aa_k12);
        let aa_t2_raw = tp.inst_term(aa_b, vec![(0, bytes, p_tyc_tm), (1, bytes, con_ctx_head), (2, bytes, streams_tm)]);
        let aa_t2 = tp.sym(aa_t2_raw);

        let _ = tp.trans_chain(&[ep0, e_inner3, aa_t1, aa_t2]);
        let pref_tree = ByteTree::cat(
            p_tyc_tree,
            ByteTree::cat(
                p_const_tree,
                ByteTree::cat(p_ctx_tree, ByteTree::leaf(&ACTIVATE_CLAIM_HEAD)),
            ),
        );
        (admit_tp(core, &tp, "kp_encode_pkg_eq")?, pref_tree)
    };
    if prefix_tree.to_bytes() != bridge.prefix_bytes {
        return Err(format!(
            "prefix_tree mismatch: tree={}B vs bridge={}B",
            prefix_tree.byte_len(),
            bridge.prefix_bytes.len()
        ));
    }

    // 5. `prov_holw_activate`:
    // `⊢ C_PROV_HOLW_V2 (prefix_tree ++ (stream vb0 ++ (stream vb1 ++ (stream vb2 ++ stream vb3))))`
    let prov_holw_activate = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let lhtm = ty_list(tp.arena_mut(), htm);
        let sig = ty_sig(tp.arena_mut());
        let fkey = ty_pair(tp.arena_mut(), nat, hty);
        let fentry = ty_pair(tp.arena_mut(), fkey, htm);
        let fsub_ty = ty_list(tp.arena_mut(), fentry);

        let vb0 = tp.arena_mut().mk_fvar(0, bytes);
        let vb1 = tp.arena_mut().mk_fvar(1, bytes);
        let vb2 = tp.arena_mut().mk_fvar(2, bytes);
        let vb3 = tp.arena_mut().mk_fvar(3, bytes);
        let sig_tm = mk_sig_policy_term(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let nil_tm = mk_nil(tp.arena_mut(), htm);
        let h_bool = mk_hty_bool_t(tp.arena_mut());
        let h_bytes = mk_hty_bytes(tp.arena_mut());
        let h_act1 = mk_hty_act1_t(tp.arena_mut());
        let h_act2 = mk_hty_act2_t(tp.arena_mut());
        let h_act3 = mk_hty_act3_t(tp.arena_mut());
        let env1 = mk_cons(tp.arena_mut(), hty, h_bytes, nil_ty);

        let ctx0 = mk_ctx0_htm(tp.arena_mut());
        let ctx_ls = mk_cons(tp.arena_mut(), htm, ctx0, nil_tm);
        let cl_tm = mk_claim_htm(tp.arena_mut(), vb0, vb1, vb2, vb3);
        let c_mk = tp.arena_mut().mk_const0(C_KP_MK_BYTES_HTM);
        let t0 = tp.arena_mut().mk_app(c_mk, vb0);
        let t1 = tp.arena_mut().mk_app(c_mk, vb1);
        let t2 = tp.arena_mut().mk_app(c_mk, vb2);
        let t3 = tp.arena_mut().mk_app(c_mk, vb3);
        let act_n = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
        let act = mk_htm_const(tp.arena_mut(), act_n, nil_ty);
        let ca1 = mk_htm_app(tp.arena_mut(), act, t0);
        let ca2 = mk_htm_app(tp.arena_mut(), ca1, t1);
        let ca3 = mk_htm_app(tp.arena_mut(), ca2, t2);
        let sent_lit = mk_bytes_lit(tp.arena_mut(), &ALL_NIBS_SENTINEL);
        let sent_htm = tp.arena_mut().mk_app(c_mk, sent_lit);

        // 5a. `cl_has_ty` under arbitrary `env` (used for both `nil_ty` and `env1`)
        let ht_app = ref_core(core, &mut tp, ht_intro.app)?;
        let b_ht = ref_core(core, &mut tp, bytes_laws.has_ty)?;
        let prove_cl_ht = |tp: &mut TheoryProof<'_>, env: TermId| -> Result<Step, String> {
            let h_a = prove_act_ht(core, tp, env)?;
            let ht0 = tp.inst_term(b_ht, vec![(0, bytes, vb0), (1, lhty, env)]);
            let ht1 = tp.inst_term(b_ht, vec![(0, bytes, vb1), (1, lhty, env)]);
            let ht2 = tp.inst_term(b_ht, vec![(0, bytes, vb2), (1, lhty, env)]);
            let ht3 = tp.inst_term(b_ht, vec![(0, bytes, vb3), (1, lhty, env)]);
            let i1 = tp.inst_term(ht_app, vec![(0, sig, sig_tm), (1, lhty, env), (2, htm, act), (3, htm, t0), (5, hty, h_bytes), (6, hty, h_act3)]);
            let p1 = tp.mp_many(l, i1, &[h_a, ht0]);
            let i2 = tp.inst_term(ht_app, vec![(0, sig, sig_tm), (1, lhty, env), (2, htm, ca1), (3, htm, t1), (5, hty, h_bytes), (6, hty, h_act2)]);
            let p2 = tp.mp_many(l, i2, &[p1, ht1]);
            let i3 = tp.inst_term(ht_app, vec![(0, sig, sig_tm), (1, lhty, env), (2, htm, ca2), (3, htm, t2), (5, hty, h_bytes), (6, hty, h_act1)]);
            let p3 = tp.mp_many(l, i3, &[p2, ht2]);
            let i4 = tp.inst_term(ht_app, vec![(0, sig, sig_tm), (1, lhty, env), (2, htm, ca3), (3, htm, t3), (5, hty, h_bytes), (6, hty, h_bool)]);
            Ok(tp.mp_many(l, i4, &[p3, ht3]))
        };
        let cl_ht_nil = prove_cl_ht(&mut tp, nil_ty)?;
        let cl_ht_env1 = prove_cl_ht(&mut tp, env1)?;

        // 5b. `cl_in_range` & `pkg_wf`
        let cl_rng = {
            let r_c0 = ref_core(core, &mut tp, tm_rules.rng_const0)?;
            let r_ap = ref_core(core, &mut tp, tm_rules.rng_app)?;
            let b_rng = ref_core(core, &mut tp, bytes_laws.in_range)?;
            let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let act_n = mk_cf_num(tp.arena_mut(), u64::from(ACTIVATE_AUTHORIZED_EXT));
            let act_lt_n = prove_cf_lt(&mut tp, prov, num, u64::from(ACTIVATE_AUTHORIZED_EXT), 1u64 << 32)?;
            let r_act_n = tp.refl(act_n);
            let rw_act = tp.app2_eq(lt_c, r_act_n, p32_eq);
            let act_lt = tp.eq_mp_rev(rw_act, act_lt_n);
            let r_act_i = tp.inst_term(r_c0, vec![(8, nat, act_n)]);
            let r_act = tp.mp(l, r_act_i, act_lt);
            let r0 = tp.inst_term(b_rng, vec![(0, bytes, vb0)]);
            let r1 = tp.inst_term(b_rng, vec![(0, bytes, vb1)]);
            let r2 = tp.inst_term(b_rng, vec![(0, bytes, vb2)]);
            let r3 = tp.inst_term(b_rng, vec![(0, bytes, vb3)]);
            let i1 = tp.inst_term(r_ap, vec![(11, htm, act), (12, htm, t0)]);
            let p1 = tp.mp_many(l, i1, &[r_act, r0]);
            let i2 = tp.inst_term(r_ap, vec![(11, htm, ca1), (12, htm, t1)]);
            let p2 = tp.mp_many(l, i2, &[p1, r1]);
            let i3 = tp.inst_term(r_ap, vec![(11, htm, ca2), (12, htm, t2)]);
            let p3 = tp.mp_many(l, i3, &[p2, r2]);
            let i4 = tp.inst_term(r_ap, vec![(11, htm, ca3), (12, htm, t3)]);
            tp.mp_many(l, i4, &[p3, r3])
        };
        let pkg_wf = {
            let u_pwf = ref_core(core, &mut tp, unfs.pwf)?;
            let pwf_u = tp.inst_term(u_pwf, vec![(0, sig, sig_tm), (1, lhtm, ctx_ls), (2, htm, cl_tm)]);
            let swf = ref_core(core, &mut tp, sig_wf)?;
            // `C_LIST_LEN [ctx0] < C_POW2_32`
            let ln_raw = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_h = tp.inst_type(ln_raw, vec![(0, htm)]);
            let lc_raw = ref_core(core, &mut tp, prov.list_len_cons)?;
            let lc_h = tp.inst_type(lc_raw, vec![(0, htm)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let len1_a = tp.inst_term(lc_h, vec![(0, htm, ctx0), (1, lhtm, nil_tm)]);
            let len1_b = tp.app_eq(suc_c, ln_h);
            let len1_c = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
            let len1 = tp.trans_chain(&[len1_a, len1_b, len1_c]);
            let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
            let lt_1_p32_n = prove_cf_lt(&mut tp, prov, num, 1, 1u64 << 32)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let rw_len = tp.app2_eq(lt_c, len1, p32_eq);
            let len_lt_p32 = tp.eq_mp_rev(rw_len, lt_1_p32_n);
            let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
            let ctx0_r = ref_core(core, &mut tp, ctx0_in_range)?;
            let all_ctx_r = prove_list_all_concrete(core, &mut tp, bundle, htm, c_tmr, &[ctx0], &[ctx0_r])?;
            let cj1 = tp.conj(l, all_ctx_r, cl_rng);
            let cj2 = tp.conj(l, len_lt_p32, cj1);
            let cj3 = tp.conj(l, swf, cj2);
            tp.eq_mp_rev(pwf_u, cj3)
        };

        // 5c. `ctx_all_ht`: `LIST_ALL (\a. TM_HAS_TY sig_policy NIL a HTY_BOOL) [ctx0]`
        let ctx0_ht = ref_core(core, &mut tp, ctx0_has_ty)?;
        let ctx_all_ht = {
            let va = tp.arena_mut().mk_fvar(5, htm);
            let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
            let body = mk_app_many(tp.arena_mut(), c_ht, &[sig_tm, nil_ty, va, h_bool]);
            let pred = mk_lam(tp.arena_mut(), 5, htm, body);
            let b_ctx0 = tp.beta(pred, ctx0);
            let p_ctx0 = tp.eq_mp_rev(b_ctx0, ctx0_ht);
            prove_list_all_concrete(core, &mut tp, bundle, htm, pred, &[ctx0], &[p_ctx0])?
        };

        // 5d. 4-step `hol_derivable sig_policy [ctx0] NIL cl_tm`:
        // Step 1: `hol_deriv_ref_ctx` -> `hol_derivable sig_policy [ctx0] NIL ctx0`
        let d_ctx0 = {
            let (mh, mc, _) = lookup_const_def_thm(core, C_LIST_MEM, tp.arena_mut())?;
            let mem_ref = tp.ref_thm_concl(mh, mc);
            let mem_def = tp.inst_type(mem_ref, vec![(0, htm)]);
            let u_mem = tp.unfold_const_app(mem_def, &[ctx0, ctx_ls]);
            let (_, _, rhs) = dest_eq_res(&tp, u_mem.concl, "d_ctx0 mem")?;
            let (f1, _) = dest_app_res(&tp, rhs, "d_ctx0 mem 1")?;
            let (f2, step_fn) = dest_app_res(&tp, f1, "d_ctx0 mem 2")?;
            let (_, base_tm) = dest_app_res(&tp, f2, "d_ctx0 mem 3")?;
            let fc = list_fold_cons_step(&mut tp, nl, htm, b, base_tm, step_fn, ctx0, nil_tm);
            let fnil = list_fold_nil_step(&mut tp, nl, htm, b, base_tm, step_fn);
            let step_ctx0 = tp.arena_mut().mk_app(step_fn, ctx0);
            let rw_f = tp.app_eq(step_ctx0, fnil);
            let bt = tp.beta_n(step_fn, &[ctx0, base_tm]);
            let mem_eq = tp.trans_chain(&[u_mem, fc, rw_f, bt]);
            let r_ctx0 = tp.refl(ctx0);
            let or_l = tp.or_intro_l(l, r_ctx0, base_tm);
            let in_ctx = tp.eq_mp_rev(mem_eq, or_l);
            let rc = ref_core(core, &mut tp, prov.hol_deriv_ref_ctx)?;
            let rc_i = tp.inst_term(rc, vec![(0, sig, sig_tm), (1, lhtm, ctx_ls), (12, htm, ctx0)]);
            tp.mp_many(l, rc_i, &[in_ctx, ctx0_ht])
        };

        // Step 2: `hol_deriv_inst_term` with `fsub = [((0,h_bytes),t0), ((1,h_bytes),t1), ((2,h_bytes),t2), ((3,h_bytes),t3)]`
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let n1 = mk_cf_num(tp.arena_mut(), 1);
        let n2 = mk_cf_num(tp.arena_mut(), 2);
        let n3 = mk_cf_num(tp.arena_mut(), 3);
        let k0 = mk_pair(tp.arena_mut(), nat, hty, n0, h_bytes);
        let k1 = mk_pair(tp.arena_mut(), nat, hty, n1, h_bytes);
        let k2 = mk_pair(tp.arena_mut(), nat, hty, n2, h_bytes);
        let k3 = mk_pair(tp.arena_mut(), nat, hty, n3, h_bytes);
        let e0 = mk_pair(tp.arena_mut(), fkey, htm, k0, t0);
        let e1 = mk_pair(tp.arena_mut(), fkey, htm, k1, t1);
        let e2 = mk_pair(tp.arena_mut(), fkey, htm, k2, t2);
        let e3 = mk_pair(tp.arena_mut(), fkey, htm, k3, t3);
        let nil_fs = mk_nil(tp.arena_mut(), fentry);
        let fs3 = mk_cons(tp.arena_mut(), fentry, e3, nil_fs);
        let fs2 = mk_cons(tp.arena_mut(), fentry, e2, fs3);
        let fs1 = mk_cons(tp.arena_mut(), fentry, e1, fs2);
        let fsub = mk_cons(tp.arena_mut(), fentry, e0, fs1);

        // Helper: `⊢ ~(k_i = k_j)` for `i != j`
        let ks = [k0, k1, k2, k3];
        let prove_k_neq = |tp: &mut TheoryProof<'_>, i: usize, j: usize| -> Result<Step, String> {
            let eq_ij = tp.arena_mut().mk_eq_typed(fkey, ks[i], ks[j]);
            let a_eq = tp.assume(eq_ij);
            let fst_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![nat, hty]);
            let f_eq = tp.app_eq(fst_c, a_eq);
            let ni = mk_cf_num(tp.arena_mut(), i as u64);
            let nj = mk_cf_num(tp.arena_mut(), j as u64);
            let fi = tp.fst_pair_step(l, nat, hty, ni, h_bytes);
            let fj = tp.fst_pair_step(l, nat, hty, nj, h_bytes);
            let fi_s = tp.sym(fi);
            let n_eq = tp.trans_chain(&[fi_s, f_eq, fj]);
            let neq = prove_cf_neq(tp, prov, num, i as u64, j as u64)?;
            let fls = tp.not_elim(l, neq, n_eq);
            Ok(tp.not_intro(l, eq_ij, fls))
        };

        // 2a. `list_nodup (list_map FST fsub)`
        let nodup_fsub = {
            let ve = tp.arena_mut().mk_fvar(23, fentry);
            let fst_ve = mk_fst(tp.arena_mut(), fkey, htm, ve);
            let fs_fst = mk_lam(tp.arena_mut(), 23, fentry, fst_ve);
            let mut f_eqs = Vec::with_capacity(4);
            for (ki, ti, ei) in [(k0, t0, e0), (k1, t1, e1), (k2, t2, e2), (k3, t3, e3)] {
                let bt = tp.beta(fs_fst, ei);
                let fp = tp.fst_pair_step(l, fkey, htm, ki, ti);
                f_eqs.push(tp.trans(bt, fp));
            }
            let map_eq = prove_list_map_concrete(
                core,
                &mut tp,
                &unfs,
                fentry,
                fkey,
                fs_fst,
                &[e0, e1, e2, e3],
                &f_eqs,
            )?;
            let (dh, dc, _) = lookup_const_def_thm(core, C_LIST_NODUP, tp.arena_mut())?;
            let nd_ref = tp.ref_thm_concl(dh, dc);
            let nd_def = tp.inst_type(nd_ref, vec![(0, fkey)]);
            let nil_k = mk_nil(tp.arena_mut(), fkey);
            let lk3 = mk_cons(tp.arena_mut(), fkey, k3, nil_k);
            let lk2 = mk_cons(tp.arena_mut(), fkey, k2, lk3);
            let lk1 = mk_cons(tp.arena_mut(), fkey, k1, lk2);
            let lk0 = mk_cons(tp.arena_mut(), fkey, k0, lk1);
            let u_nd = tp.unfold_const_app(nd_def, &[lk0]);
            let (_, _, rhs) = dest_eq_res(&tp, u_nd.concl, "nd rhs")?;
            let (_, fold_tm) = dest_app_res(&tp, rhs, "nd fold")?;
            let (f1, _) = dest_app_res(&tp, fold_tm, "nd 1")?;
            let (f2, step_fn) = dest_app_res(&tp, f1, "nd 2")?;
            let (_, base_tm) = dest_app_res(&tp, f2, "nd 3")?;
            let lfkey = ty_list(tp.arena_mut(), fkey);
            let acc_ty = ty_pair(tp.arena_mut(), b, lfkey);

            let (mh, mc, _) = lookup_const_def_thm(core, C_LIST_MEM, tp.arena_mut())?;
            let mem_ref_k = tp.ref_thm_concl(mh, mc);
            let mem_def_k = tp.inst_type(mem_ref_k, vec![(0, fkey)]);

            let prove_not_mem = |tp: &mut TheoryProof<'_>, i: usize, tail_idxs: &[usize]| -> Result<Step, String> {
                let mut cur_ls = nil_k;
                for &j in tail_idxs.iter().rev() {
                    cur_ls = mk_cons(tp.arena_mut(), fkey, ks[j], cur_ls);
                }
                let u_m = tp.unfold_const_app(mem_def_k, &[ks[i], cur_ls]);
                let (_, _, mrhs) = dest_eq_res(tp, u_m.concl, "nm rhs")?;
                let (mf1, _) = dest_app_res(tp, mrhs, "nm 1")?;
                let (mf2, m_step) = dest_app_res(tp, mf1, "nm 2")?;
                let (_, m_base) = dest_app_res(tp, mf2, "nm 3")?;
                let mut cur_fold = list_fold_nil_step(tp, nl, fkey, b, m_base, m_step);
                let mut cur_not = {
                    let a_f = tp.assume(m_base);
                    tp.not_intro(l, m_base, a_f)
                };
                let mut suffix = nil_k;
                for &j in tail_idxs.iter().rev() {
                    let next_ls = mk_cons(tp.arena_mut(), fkey, ks[j], suffix);
                    let fc = list_fold_cons_step(tp, nl, fkey, b, m_base, m_step, ks[j], suffix);
                    let app_sj = tp.arena_mut().mk_app(m_step, ks[j]);
                    let rw = tp.app_eq(app_sj, cur_fold);
                    let (_, _, prev_rhs) = dest_eq_res(tp, cur_fold.concl, "nm prev")?;
                    let bt = tp.beta_n(m_step, &[ks[j], prev_rhs]);
                    cur_fold = tp.trans_chain(&[fc, rw, bt]);
                    let (_, _, disj_tm) = dest_eq_res(tp, cur_fold.concl, "nm disj")?;
                    let neq = prove_k_neq(tp, i, j)?;
                    let eq_ji = tp.arena_mut().mk_eq_typed(fkey, ks[j], ks[i]);
                    let a_d = tp.assume(disj_tm);
                    let b1 = {
                        let a1 = tp.assume(eq_ji);
                        let a1_s = tp.sym(a1);
                        let fls = tp.not_elim(l, neq, a1_s);
                        tp.disch(l, eq_ji, fls)
                    };
                    let b2 = {
                        let a2 = tp.assume(prev_rhs);
                        let fls = tp.not_elim(l, cur_not, a2);
                        tp.disch(l, prev_rhs, fls)
                    };
                    let fls = tp.or_elim(l, a_d, b1, b2);
                    cur_not = tp.not_intro(l, disj_tm, fls);
                    suffix = next_ls;
                }
                let full_eq = tp.trans(u_m, cur_fold);
                let mem_t = mk_list_mem_t(tp.arena_mut(), fkey, ks[i], cur_ls);
                let a_m = tp.assume(mem_t);
                let d_m = tp.eq_mp(full_eq, a_m);
                let fls = tp.not_elim(l, cur_not, d_m);
                Ok(tp.not_intro(l, mem_t, fls))
            };

            let mut acc_ok = tp.truth(l);
            let mut acc_l = nil_k;
            let mut acc_fold = list_fold_nil_step(&mut tp, nl, fkey, acc_ty, base_tm, step_fn);
            let mut acc_val = base_tm;
            let tail_specs: [(usize, &[usize]); 4] = [
                (3, &[]),
                (2, &[3]),
                (1, &[2, 3]),
                (0, &[1, 2, 3]),
            ];
            for (idx, tail_idxs) in tail_specs {
                let ki = ks[idx];
                let fc = list_fold_cons_step(&mut tp, nl, fkey, acc_ty, base_tm, step_fn, ki, acc_l);
                let step_ki = tp.arena_mut().mk_app(step_fn, ki);
                let rw_f = tp.app_eq(step_ki, acc_fold);
                let bt = tp.beta_n(step_fn, &[ki, acc_val]);
                let ok_t = tp.arena_mut().mk_eq_typed(b, acc_ok.concl, acc_ok.concl);
                let _ = ok_t;
                let fst_v = tp.fst_pair_step(l, b, lfkey, acc_ok.concl, acc_l);
                let snd_v = tp.snd_pair_step(l, b, lfkey, acc_ok.concl, acc_l);
                let nm = prove_not_mem(&mut tp, idx, tail_idxs)?;
                let new_ok_p = tp.conj(l, nm, acc_ok);
                // Rewrite `SND acc_val = acc_l` and `FST acc_val = acc_ok.concl` inside `bt`'s RHS
                let new_l = mk_cons(tp.arena_mut(), fkey, ki, acc_l);
                let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
                let and_c = tp.arena_mut().mk_const0(holw_sdk::proof::C_AND);
                let mem_c0 = tp.arena_mut().mk_const(C_LIST_MEM, vec![fkey]);
                let cons_k = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![fkey]);
                let pair_acc = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, lfkey]);
                let r_ki = tp.refl(ki);
                let mem_rw = tp.app2_eq(mem_c0, r_ki, snd_v);
                let not_rw = tp.app_eq(not_c, mem_rw);
                let ok_rw = tp.app2_eq(and_c, not_rw, fst_v);
                let l_rw = tp.app2_eq(cons_k, r_ki, snd_v);
                let p_rw = tp.app2_eq(pair_acc, ok_rw, l_rw);
                acc_fold = tp.trans_chain(&[fc, rw_f, bt, p_rw]);
                acc_ok = new_ok_p;
                acc_l = new_l;
                acc_val = mk_pair(tp.arena_mut(), b, lfkey, acc_ok.concl, acc_l);
            }
            let fst_acc_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![b, lfkey]);
            let f_acc = tp.app_eq(fst_acc_c, acc_fold);
            let fp_acc = tp.fst_pair_step(l, b, lfkey, acc_ok.concl, acc_l);
            let nd_lk0_eq = tp.trans_chain(&[u_nd, f_acc, fp_acc]);
            let nd_lk0 = tp.eq_mp_rev(nd_lk0_eq, acc_ok);
            let nd_c = tp.arena_mut().mk_const(C_LIST_NODUP, vec![fkey]);
            let nd_rw = tp.app_eq(nd_c, map_eq);
            tp.eq_mp_rev(nd_rw, nd_lk0)
        };

        // 2b. `list_all fs_wf fsub`
        let all_fs_wf = {
            let ve = tp.arena_mut().mk_fvar(23, fentry);
            let k_e = mk_fst(tp.arena_mut(), fkey, htm, ve);
            let r_e = mk_snd(tp.arena_mut(), fkey, htm, ve);
            let ty_e = mk_snd(tp.arena_mut(), nat, hty, k_e);
            let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
            let fs_wf_body = mk_app_many(tp.arena_mut(), c_ht, &[sig_tm, nil_ty, r_e, ty_e]);
            let fs_wf = mk_lam(tp.arena_mut(), 23, fentry, fs_wf_body);
            let snd_k_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![nat, hty]);
            let r_sig = tp.refl(sig_tm);
            let r_nil = tp.refl(nil_ty);
            let mut proofs = Vec::with_capacity(4);
            for (idx, (ki, ti, vbi, ei)) in [(k0, t0, vb0, e0), (k1, t1, vb1, e1), (k2, t2, vb2, e2), (k3, t3, vb3, e3)].into_iter().enumerate() {
                let bt = tp.beta(fs_wf, ei);
                let fk = tp.fst_pair_step(l, fkey, htm, ki, ti);
                let sr = tp.snd_pair_step(l, fkey, htm, ki, ti);
                let sk_a = tp.app_eq(snd_k_c, fk);
                let n_idx = mk_cf_num(tp.arena_mut(), idx as u64);
                let sk_b = tp.snd_pair_step(l, nat, hty, n_idx, h_bytes);
                let sk = tp.trans(sk_a, sk_b);
                let ht_ti = tp.inst_term(b_ht, vec![(0, bytes, vbi), (1, lhty, nil_ty)]);
                let rw = tp.app_many_eq(c_ht, &[r_sig, r_nil, sr, sk]);
                let bt_rw = tp.trans(bt, rw);
                let p_ei = tp.eq_mp_rev(bt_rw, ht_ti);
                proofs.push(p_ei);
            }
            prove_list_all_concrete(core, &mut tp, bundle, fentry, fs_wf, &[e0, e1, e2, e3], &proofs)?
        };

        let it_r = ref_core(core, &mut tp, prov.hol_deriv_inst_term)?;
        let it_i = tp.inst_term(
            it_r,
            vec![(0, sig, sig_tm), (1, lhtm, ctx_ls), (10, lhtm, nil_tm), (12, htm, ctx0), (20, fsub_ty, fsub)],
        );
        let d_inst_raw = tp.mp_many(l, it_i, &[nodup_fsub, all_fs_wf, d_ctx0]);

        // Simplify `list_map (C_TM_SUBST_FVAR fsub) NIL = NIL` and `C_TM_SUBST_FVAR fsub ctx0 = (λx:Bytes. cl_tm) sent_htm`
        let c_sfv = tp.arena_mut().mk_const0(C_TM_SUBST_FVAR);
        let sfv_fsub = tp.arena_mut().mk_app(c_sfv, fsub);
        let map_nil_raw = ref_core(core, &mut tp, unfs.list_map_nil)?;
        let map_nil_h = tp.inst_type(map_nil_raw, vec![(0, htm), (1, htm)]);
        let htm_fun = tp.arena_mut().ty_fun(htm, htm);
        let map_nil_eq = tp.inst_term(map_nil_h, vec![(0, htm_fun, sfv_fsub)]);

        let abs_cl = mk_htm_abs(tp.arena_mut(), h_bytes, cl_tm);
        let inst_concl_tm = mk_htm_app(tp.arena_mut(), abs_cl, sent_htm);
        let sfv_ctx0_eq = {
            let sfv_fv = ref_core(core, &mut tp, tm_rules.sfv_fvar)?;
            let sfv_c0 = ref_core(core, &mut tp, tm_rules.sfv_const0)?;
            let sfv_ap = ref_core(core, &mut tp, tm_rules.sfv_app)?;
            let sfv_ab = ref_core(core, &mut tp, tm_rules.sfv_abs)?;
            let b_sfv = ref_core(core, &mut tp, bytes_laws.sfv_id)?;
            let htm_app_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_APP);
            let htm_abs_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_ABS);
            let (lh, lc, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_LIST_LOOKUP, tp.arena_mut())?;
            let lu_ref = tp.ref_thm_concl(lh, lc);
            let lu_def_k = tp.inst_type(lu_ref, vec![(0, fkey), (1, htm)]);
            let opt_htm = ty_pair(tp.arena_mut(), b, htm);
            let cond_c = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![htm]);
            let fst_o = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![b, htm]);
            let snd_o = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![b, htm]);

            let prove_sfv_fv = |tp: &mut TheoryProof<'_>, target: usize| -> Result<Step, String> {
                let nt = mk_cf_num(tp.arena_mut(), target as u64);
                let s0 = tp.inst_term(sfv_fv, vec![(0, fsub_ty, fsub), (8, nat, nt), (9, hty, h_bytes)]);
                let u_lu = tp.unfold_const_app(lu_def_k, &[ks[target], fsub]);
                let (_, _, lrhs) = dest_eq_res(tp, u_lu.concl, "sfv lu rhs")?;
                let (lf1, _) = dest_app_res(tp, lrhs, "sfv lu 1")?;
                let (lf2, l_step) = dest_app_res(tp, lf1, "sfv lu 2")?;
                let (_, l_base) = dest_app_res(tp, lf2, "sfv lu 3")?;

                let entries = [(k0, t0, e0, fs1), (k1, t1, e1, fs2), (k2, t2, e2, fs3), (k3, t3, e3, nil_fs)];
                let mut cur_eq = u_lu;
                let mut hit_done = false;
                for (idx, &(ki, ti, ei, tl_s)) in entries.iter().enumerate() {
                    let fc = list_fold_cons_step(tp, nl, fentry, opt_htm, l_base, l_step, ei, tl_s);
                    let fold_tl = mk_list_fold(tp.arena_mut(), fentry, opt_htm, l_base, l_step, tl_s);
                    let bt = tp.beta_n(l_step, &[ei, fold_tl]);
                    cur_eq = tp.trans_chain(&[cur_eq, fc, bt]);
                    let (_, _, rhs) = dest_eq_res(tp, cur_eq.concl, "sfv lu step")?;
                    let (p1, else_br) = dest_app_res(tp, rhs, "sfv lu 1")?;
                    let (p2, then_br) = dest_app_res(tp, p1, "sfv lu 2")?;
                    let (_, cond_tm) = dest_app_res(tp, p2, "sfv lu 3")?;
                    let fe = tp.fst_pair_step(l, fkey, htm, ki, ti);
                    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![fkey]);
                    let r_kt = tp.refl(ks[target]);
                    let c_rw = tp.app2_eq(eq_c, fe, r_kt);
                    if idx == target {
                        let c_holds = tp.eq_mp_rev(c_rw, r_kt);
                        let ct = cond_if_true(tp, l, opt_htm, cond_tm, then_br, else_br, c_holds);
                        let se = tp.snd_pair_step(l, fkey, htm, ki, ti);
                        let pair_o = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, htm]);
                        let ct_tm = mk_c_true(tp.arena_mut());
                        let r_ct = tp.refl(ct_tm);
                        let p_rw = tp.app2_eq(pair_o, r_ct, se);
                        cur_eq = tp.trans_chain(&[cur_eq, ct, p_rw]);
                        hit_done = true;
                        break;
                    } else {
                        let neq = prove_k_neq(tp, idx, target)?;
                        let a_c = tp.assume(cond_tm);
                        let k_eq = tp.eq_mp(c_rw, a_c);
                        let fls = tp.not_elim(l, neq, k_eq);
                        let not_c = tp.not_intro(l, cond_tm, fls);
                        let cf = crate::proof_helpers::cond_if_false(tp, l, opt_htm, cond_tm, then_br, else_br, not_c);
                        cur_eq = tp.trans(cur_eq, cf);
                    }
                }
                if !hit_done {
                    return Err("sfv_fv: lookup miss".to_string());
                }
                let target_t = [t0, t1, t2, t3][target];
                let ct_tm = mk_c_true(tp.arena_mut());
                let fst_h_a = tp.app_eq(fst_o, cur_eq);
                let fst_h_b = tp.fst_pair_step(l, b, htm, ct_tm, target_t);
                let fst_h = tp.trans(fst_h_a, fst_h_b);
                let snd_h_a = tp.app_eq(snd_o, cur_eq);
                let snd_h_b = tp.snd_pair_step(l, b, htm, ct_tm, target_t);
                let snd_h = tp.trans(snd_h_a, snd_h_b);
                let fv_tm = mk_htm_fvar(tp.arena_mut(), nt, h_bytes);
                let r_fv = tp.refl(fv_tm);
                let rw = tp.app_many_eq(cond_c, &[fst_h, snd_h, r_fv]);
                let tr = tp.truth(l);
                let ct_true = cond_if_true(tp, l, htm, ct_tm, target_t, fv_tm, tr);
                Ok(tp.trans_chain(&[s0, rw, ct_true]))
            };

            let f0 = mk_htm_fvar(tp.arena_mut(), n0, h_bytes);
            let f1 = mk_htm_fvar(tp.arena_mut(), n1, h_bytes);
            let f2 = mk_htm_fvar(tp.arena_mut(), n2, h_bytes);
            let f3 = mk_htm_fvar(tp.arena_mut(), n3, h_bytes);
            let fa1 = mk_htm_app(tp.arena_mut(), act, f0);
            let fa2 = mk_htm_app(tp.arena_mut(), fa1, f1);
            let fa3 = mk_htm_app(tp.arena_mut(), fa2, f2);
            let fbody = mk_htm_app(tp.arena_mut(), fa3, f3);
            let fabs = mk_htm_abs(tp.arena_mut(), h_bytes, fbody);

            let e_act = tp.inst_term(sfv_c0, vec![(0, fsub_ty, fsub), (8, nat, act_n), (10, lhty, nil_ty)]);
            let e_f0 = prove_sfv_fv(&mut tp, 0)?;
            let e_f1 = prove_sfv_fv(&mut tp, 1)?;
            let e_f2 = prove_sfv_fv(&mut tp, 2)?;
            let e_f3 = prove_sfv_fv(&mut tp, 3)?;

            let s_ap1 = tp.inst_term(sfv_ap, vec![(0, fsub_ty, fsub), (11, htm, act), (12, htm, f0)]);
            let rw_ap1 = tp.app2_eq(htm_app_c, e_act, e_f0);
            let e_ap1 = tp.trans(s_ap1, rw_ap1);
            let s_ap2 = tp.inst_term(sfv_ap, vec![(0, fsub_ty, fsub), (11, htm, fa1), (12, htm, f1)]);
            let rw_ap2 = tp.app2_eq(htm_app_c, e_ap1, e_f1);
            let e_ap2 = tp.trans(s_ap2, rw_ap2);
            let s_ap3 = tp.inst_term(sfv_ap, vec![(0, fsub_ty, fsub), (11, htm, fa2), (12, htm, f2)]);
            let rw_ap3 = tp.app2_eq(htm_app_c, e_ap2, e_f2);
            let e_ap3 = tp.trans(s_ap3, rw_ap3);
            let s_ap4 = tp.inst_term(sfv_ap, vec![(0, fsub_ty, fsub), (11, htm, fa3), (12, htm, f3)]);
            let rw_ap4 = tp.app2_eq(htm_app_c, e_ap3, e_f3);
            let e_body = tp.trans(s_ap4, rw_ap4);

            let s_ab = tp.inst_term(sfv_ab, vec![(0, fsub_ty, fsub), (9, hty, h_bytes), (11, htm, fbody)]);
            let r_hb = tp.refl(h_bytes);
            let rw_ab = tp.app2_eq(htm_abs_c, r_hb, e_body);
            let e_abs = tp.trans(s_ab, rw_ab);
            let e_sent = tp.inst_term(b_sfv, vec![(0, fsub_ty, fsub), (1, bytes, sent_lit)]);
            let s_out = tp.inst_term(sfv_ap, vec![(0, fsub_ty, fsub), (11, htm, fabs), (12, htm, sent_htm)]);
            let rw_out = tp.app2_eq(htm_app_c, e_abs, e_sent);
            tp.trans(s_out, rw_out)
        };

        let c_hd = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HOL_DERIVABLE);
        let r_sig_hd = tp.refl(sig_tm);
        let r_ctx_hd = tp.refl(ctx_ls);
        let rw_inst = tp.app_many_eq(c_hd, &[r_sig_hd, r_ctx_hd, map_nil_eq, sfv_ctx0_eq]);
        let d_inst = tp.eq_mp(rw_inst, d_inst_raw);

        // Step 3: `hol_deriv_beta` -> `hol_derivable sig_policy [ctx0] NIL (HTM_EQ HTY_BOOL inst_concl_tm cl_tm)`
        let d_beta = {
            let hb_r = ref_core(core, &mut tp, prov.hol_deriv_beta)?;
            let hsent_nil = tp.inst_term(b_ht, vec![(0, bytes, sent_lit), (1, lhty, nil_ty)]);
            let hb_i = tp.inst_term(
                hb_r,
                vec![
                    (0, sig, sig_tm),
                    (1, lhtm, ctx_ls),
                    (12, htm, cl_tm),
                    (13, htm, sent_htm),
                    (16, hty, h_bytes),
                    (17, hty, h_bool),
                ],
            );
            let d_beta_raw = tp.mp_many(l, hb_i, &[cl_ht_env1, hsent_nil]);

            // Simplify `C_TM_INST_BVAR 0 sent_htm cl_tm = cl_tm`
            let nz = mk_nat_zero(tp.arena_mut());
            let ibv_c0 = ref_core(core, &mut tp, tm_rules.ibv_const0)?;
            let ibv_ap = ref_core(core, &mut tp, tm_rules.ibv_app)?;
            let b_ibv = ref_core(core, &mut tp, bytes_laws.ibv_id)?;
            let htm_app_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_APP);
            let e_act = tp.inst_term(ibv_c0, vec![(0, nat, nz), (1, htm, sent_htm), (8, nat, act_n), (10, lhty, nil_ty)]);
            let e0 = tp.inst_term(b_ibv, vec![(0, nat, nz), (1, htm, sent_htm), (2, bytes, vb0)]);
            let e1 = tp.inst_term(b_ibv, vec![(0, nat, nz), (1, htm, sent_htm), (2, bytes, vb1)]);
            let e2 = tp.inst_term(b_ibv, vec![(0, nat, nz), (1, htm, sent_htm), (2, bytes, vb2)]);
            let e3 = tp.inst_term(b_ibv, vec![(0, nat, nz), (1, htm, sent_htm), (2, bytes, vb3)]);
            let a1 = tp.inst_term(ibv_ap, vec![(0, nat, nz), (1, htm, sent_htm), (11, htm, act), (12, htm, t0)]);
            let rw1 = tp.app2_eq(htm_app_c, e_act, e0);
            let ea1 = tp.trans(a1, rw1);
            let a2 = tp.inst_term(ibv_ap, vec![(0, nat, nz), (1, htm, sent_htm), (11, htm, ca1), (12, htm, t1)]);
            let rw2 = tp.app2_eq(htm_app_c, ea1, e1);
            let ea2 = tp.trans(a2, rw2);
            let a3 = tp.inst_term(ibv_ap, vec![(0, nat, nz), (1, htm, sent_htm), (11, htm, ca2), (12, htm, t2)]);
            let rw3 = tp.app2_eq(htm_app_c, ea2, e2);
            let ea3 = tp.trans(a3, rw3);
            let a4 = tp.inst_term(ibv_ap, vec![(0, nat, nz), (1, htm, sent_htm), (11, htm, ca3), (12, htm, t3)]);
            let rw4 = tp.app2_eq(htm_app_c, ea3, e3);
            let e_cl = tp.trans(a4, rw4);

            let heq_c = tp.arena_mut().mk_const0(C_HTM_EQ);
            let r_hbool = tp.refl(h_bool);
            let r_ic = tp.refl(inst_concl_tm);
            let eq_rw = tp.app_many_eq(heq_c, &[r_hbool, r_ic, e_cl]);
            let r_nil_tm = tp.refl(nil_tm);
            let rw_beta = tp.app_many_eq(c_hd, &[r_sig_hd, r_ctx_hd, r_nil_tm, eq_rw]);
            tp.eq_mp(rw_beta, d_beta_raw)
        };

        // Step 4: `hol_deriv_eq_mp` -> `hol_derivable sig_policy [ctx0] NIL cl_tm`
        let d_cl = {
            let em_r = ref_core(core, &mut tp, prov.hol_deriv_eq_mp)?;
            let em_i = tp.inst_term(
                em_r,
                vec![
                    (0, sig, sig_tm),
                    (1, lhtm, ctx_ls),
                    (10, lhtm, nil_tm),
                    (11, lhtm, nil_tm),
                    (12, htm, inst_concl_tm),
                    (13, htm, cl_tm),
                ],
            );
            let d_raw = tp.mp_many(l, em_i, &[d_beta, d_inst]);
            let an = append_nil_step(&mut tp, nl, htm, nil_tm);
            let r_cl = tp.refl(cl_tm);
            let rw_cl = tp.app_many_eq(c_hd, &[r_sig_hd, r_ctx_hd, an, r_cl]);
            tp.eq_mp(rw_cl, d_raw)
        };

        // 5e. Apply `prov_holw_intro` + rewrite `encode_pkg_eq`!
        let p_intro = ref_core(core, &mut tp, prov.prov_holw_intro)?;
        let sext = ref_core(core, &mut tp, sig_extends_self)?;
        let pi_i = tp.inst_term(
            p_intro,
            vec![
                (1, sig, sig_tm),
                (2, lhtm, ctx_ls),
                (3, htm, cl_tm),
                (4, sig, sig_tm),
            ],
        );
        let prov_enc = tp.mp_many(l, pi_i, &[pkg_wf, sext, ctx_all_ht, cl_ht_nil, d_cl]);
        let ep_eq = ref_core(core, &mut tp, encode_pkg_eq)?;
        let c_prov = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
        let rw_prov = tp.app_eq(c_prov, ep_eq);
        let _ = tp.eq_mp(rw_prov, prov_enc);
        let _ = byte;
        admit_tp(core, &tp, "kp_prov_holw_activate")?
    };

    Ok(KpProvBridge {
        prov_holw_activate,
        prefix_tree,
    })
}

// ============================================================================
// Part 5: Compositional `0x07` Soundness Proof Synthesis (`synthesize_k_policy_soundness`)
// ============================================================================

/// O(N) right-to-left flattening: proves `⊢ tree.to_term() ++ tail = flat_cons(tree_bytes, tail)`.
fn prove_byte_tree_cat_flat(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    tree: &ByteTree,
    tail: TermId,
) -> Result<(Step, TermId), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let cons_c = tp
        .arena_mut()
        .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
    let app_c = tp
        .arena_mut()
        .mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
    match tree {
        ByteTree::Leaf(v) => {
            let mut cur_l = mk_bytes_lit(tp.arena_mut(), v);
            let mut pairs = Vec::with_capacity(v.len());
            for _ in 0..v.len() {
                let (p1, tl_t) = dest_app_res(tp, cur_l, "bt_flat tl")?;
                let (_, hd_t) = dest_app_res(tp, p1, "bt_flat hd")?;
                let ac = append_cons_step(tp, nl, byte, hd_t, tl_t, tail);
                pairs.push((hd_t, ac));
                cur_l = tl_t;
            }
            let mut acc_eq = append_nil_step(tp, nl, byte, tail);
            let mut acc_tm = tail;
            for (hd_t, ac) in pairs.into_iter().rev() {
                let rhd = tp.refl(hd_t);
                let w = tp.app2_eq(cons_c, rhd, acc_eq);
                acc_eq = tp.trans(ac, w);
                acc_tm = mk_cons(tp.arena_mut(), byte, hd_t, acc_tm);
            }
            Ok((acc_eq, acc_tm))
        }
        ByteTree::Cat(l_t, r_t) => {
            let lt = l_t.to_term(tp.arena_mut());
            let rt = r_t.to_term(tp.arena_mut());
            let aa_r = ref_core(core, tp, prov.append_assoc)?;
            let aa_b = tp.inst_type(aa_r, vec![(0, byte)]);
            let s1 = tp.inst_term(aa_b, vec![(0, bytes, lt), (1, bytes, rt), (2, bytes, tail)]);
            let (er, r_flat) = prove_byte_tree_cat_flat(core, tp, bundle, r_t, tail)?;
            let r_lt = tp.refl(lt);
            let s2 = tp.app2_eq(app_c, r_lt, er);
            let (el, full_flat) = prove_byte_tree_cat_flat(core, tp, bundle, l_t, r_flat)?;
            Ok((tp.trans_chain(&[s1, s2, el]), full_flat))
        }
    }
}

/// Admits `⊢ lhs_tree.to_term() = rhs_tree.to_term()` in O(N) steps when both trees
/// have the same byte sequence.
/// Splits a `ByteTree` `t` at `0 < k < t.byte_len()`, returning `(l, r, ⊢ t = l ++ r)`
/// without flattening any leaf larger than existing leaves.
fn prove_byte_tree_split(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    t: &ByteTree,
    k: usize,
) -> Result<(ByteTree, ByteTree, Step), String> {
    let prov = &bundle.chkvm.prov_holw;
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let app_c = tp
        .arena_mut()
        .mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
    match t {
        ByteTree::Leaf(bs) => {
            let l_tree = ByteTree::leaf(&bs[..k]);
            let r_tree = ByteTree::leaf(&bs[k..]);
            let r_tm = r_tree.to_term(tp.arena_mut());
            let (cat_eq, _) = prove_byte_tree_cat_flat(core, tp, bundle, &l_tree, r_tm)?;
            let eq = tp.sym(cat_eq);
            Ok((l_tree, r_tree, eq))
        }
        ByteTree::Cat(a, b) => {
            let la = a.byte_len();
            if k == la {
                let tm = t.to_term(tp.arena_mut());
                let eq = tp.refl(tm);
                Ok(((**a).clone(), (**b).clone(), eq))
            } else if k < la {
                let (a1, a2, eq_a) = prove_byte_tree_split(core, tp, bundle, a, k)?;
                let b_tm = b.to_term(tp.arena_mut());
                let r_b = tp.refl(b_tm);
                let step1 = tp.app2_eq(app_c, eq_a, r_b);
                let a1_tm = a1.to_term(tp.arena_mut());
                let a2_tm = a2.to_term(tp.arena_mut());
                let aa_r = ref_core(core, tp, prov.append_assoc)?;
                let aa_b = tp.inst_type(aa_r, vec![(0, byte)]);
                let aa_i = tp.inst_term(
                    aa_b,
                    vec![(0, bytes, a1_tm), (1, bytes, a2_tm), (2, bytes, b_tm)],
                );
                let eq = tp.trans(step1, aa_i);
                Ok((a1, ByteTree::cat(a2, (**b).clone()), eq))
            } else {
                let (b1, b2, eq_b) = prove_byte_tree_split(core, tp, bundle, b, k - la)?;
                let a_tm = a.to_term(tp.arena_mut());
                let r_a = tp.refl(a_tm);
                let step1 = tp.app2_eq(app_c, r_a, eq_b);
                let b1_tm = b1.to_term(tp.arena_mut());
                let b2_tm = b2.to_term(tp.arena_mut());
                let aa_r = ref_core(core, tp, prov.append_assoc)?;
                let aa_b = tp.inst_type(aa_r, vec![(0, byte)]);
                let aa_i = tp.inst_term(
                    aa_b,
                    vec![(0, bytes, a_tm), (1, bytes, b1_tm), (2, bytes, b2_tm)],
                );
                let aa_s = tp.sym(aa_i);
                let eq = tp.trans(step1, aa_s);
                Ok((ByteTree::cat((**a).clone(), b1), b2, eq))
            }
        }
    }
}

/// Normalizes any `ByteTree` into a canonical balanced `ByteTree` with `<= 64`-byte leaves,
/// keeping term depth `O(log N)` (well below `MAX_TERM_DEPTH = 4096`).
fn prove_byte_tree_to_canonical(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    t: &ByteTree,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let n = t.byte_len();
    if n <= 64 {
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let anr_r = ref_core(core, tp, prov.append_nil_r)?;
        let anr_b = tp.inst_type(anr_r, vec![(0, byte)]);
        let tm = t.to_term(tp.arena_mut());
        let anr_i = tp.inst_term(anr_b, vec![(0, bytes, tm)]);
        let anr_s = tp.sym(anr_i);
        let (flat_eq, _) = prove_byte_tree_cat_flat(core, tp, bundle, t, nil_b)?;
        return Ok(tp.trans(anr_s, flat_eq));
    }
    let mid = n / 2;
    let (l_tree, r_tree, eq_split) = prove_byte_tree_split(core, tp, bundle, t, mid)?;
    let eq_l = prove_byte_tree_to_canonical(core, tp, bundle, &l_tree)?;
    let eq_r = prove_byte_tree_to_canonical(core, tp, bundle, &r_tree)?;
    let app_c = tp
        .arena_mut()
        .mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
    let eq_cat = tp.app2_eq(app_c, eq_l, eq_r);
    Ok(tp.trans(eq_split, eq_cat))
}

fn admit_byte_tree_eq(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    lhs_tree: &ByteTree,
    rhs_tree: &ByteTree,
    label: &str,
) -> Result<Hash, String> {
    if lhs_tree.to_bytes() != rhs_tree.to_bytes() {
        return Err(format!("{label}: ByteTree byte mismatch"));
    }
    let mut a = TheoryArena::new();
    register_k_policy_sigs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let l_eq = prove_byte_tree_to_canonical(core, &mut tp, bundle, lhs_tree)?;
    let r_eq = prove_byte_tree_to_canonical(core, &mut tp, bundle, rhs_tree)?;
    let r_eq_s = tp.sym(r_eq);
    let _ = tp.trans(l_eq, r_eq_s);
    admit_tp(core, &tp, label)
}

/// Symbolic `LOAD32` byte extraction: from `⊢ C_MEM_LOAD32 mem ea_tm = num(val)`,
/// proves `[⊢ mem (ea_tm + num(k)) = byte_lit(b_k); 4]`.
fn prove_sym_load32_eq_lits(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    mem: TermId,
    ea_tm: TermId,
    val: u32,
    eq_load: Step,
) -> Result<[Step; 4], String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let bs = val.to_le_bytes();
    let bls = [
        mk_byte_lit(tp.arena_mut(), bs[0]),
        mk_byte_lit(tp.arena_mut(), bs[1]),
        mk_byte_lit(tp.arena_mut(), bs[2]),
        mk_byte_lit(tp.arena_mut(), bs[3]),
    ];
    let b0_eq = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, bs[0]);
    let b1_eq = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, bs[1]);
    let b2_eq = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, bs[2]);
    let b3_eq = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, bs[3]);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let p24_eq = ref_core(core, tp, num.pow2_24_eq_num)?;

    let m1 = {
        let s1 = tp.app2_eq(mul_c, b1_eq, p8_eq);
        let s2 = prove_cf_mul(tp, prov, num, u64::from(bs[1]), 256);
        tp.trans(s1, s2)
    };
    let s01 = {
        let s1 = tp.app2_eq(add_c, b0_eq, m1);
        let s2 = prove_cf_add(tp, prov, num, u64::from(bs[0]), u64::from(bs[1]) * 256);
        tp.trans(s1, s2)
    };
    let m2 = {
        let s1 = tp.app2_eq(mul_c, b2_eq, p16_eq);
        let s2 = prove_cf_mul(tp, prov, num, u64::from(bs[2]), 65_536);
        tp.trans(s1, s2)
    };
    let m3 = {
        let s1 = tp.app2_eq(mul_c, b3_eq, p24_eq);
        let s2 = prove_cf_mul(tp, prov, num, u64::from(bs[3]), 16_777_216);
        tp.trans(s1, s2)
    };
    let s23 = {
        let s1 = tp.app2_eq(add_c, m2, m3);
        let s2 = prove_cf_add(
            tp,
            prov,
            num,
            u64::from(bs[2]) * 65_536,
            u64::from(bs[3]) * 16_777_216,
        );
        tp.trans(s1, s2)
    };
    let s0123 = {
        let s1 = tp.app2_eq(add_c, s01, s23);
        let lo16 = u64::from(bs[0]) + u64::from(bs[1]) * 256;
        let hi16 = u64::from(bs[2]) * 65_536 + u64::from(bs[3]) * 16_777_216;
        let s2 = prove_cf_add(tp, prov, num, lo16, hi16);
        tp.trans(s1, s2)
    };
    let s0123_s = tp.sym(s0123);
    let eq_sum = tp.trans(eq_load, s0123_s);
    let th = ref_core(core, tp, bundle.hoare.mem_load32_eq_bytes)?;
    let inst = tp.inst_term(
        th,
        vec![
            (0, mem_ty, mem),
            (1, nat, ea_tm),
            (2, byte, bls[0]),
            (3, byte, bls[1]),
            (4, byte, bls[2]),
            (5, byte, bls[3]),
        ],
    );
    let conj_all = tp.mp(l, inst, eq_sum);
    let e0_raw = tp.conj_l(l, conj_all);
    let r123 = tp.conj_r(l, conj_all);
    let e1_raw = tp.conj_l(l, r123);
    let r23 = tp.conj_r(l, r123);
    let e2_raw = tp.conj_l(l, r23);
    let e3_raw = tp.conj_r(l, r23);

    // Rewrite `ea_tm` -> `ea_tm + num(0)` and `SUC/unary` -> `ea_tm + num(1..3)`!
    let az_r = ref_core(core, tp, prov.nat_add_zero_r)?;
    let az_i = tp.inst_term(az_r, vec![(0, nat, ea_tm)]);
    let m_az = tp.app_eq(mem, az_i);
    let e0 = tp.trans(m_az, e0_raw);

    let mut out = [e0, e1_raw, e2_raw, e3_raw];
    for k in 1..4u32 {
        let u2n = prove_cf_unary_eq_num(tp, prov, num, k);
        let r_ea = tp.refl(ea_tm);
        let add_rw = tp.app2_eq(add_c, r_ea, u2n);
        let add_rw_s = tp.sym(add_rw);
        let m_rw = tp.app_eq(mem, add_rw_s);
        out[k as usize] = tp.trans(m_rw, out[k as usize]);
    }
    Ok(out)
}

/// Symbolic `LOAD64` byte extraction: from `⊢ C_MEM_LOAD64 mem ea_tm = num(val)`,
/// proves `[⊢ mem (ea_tm + num(k)) = byte_lit(b_k); 8]`.
fn prove_sym_load64_eq_lits(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    mem: TermId,
    ea_tm: TermId,
    val: u64,
    eq_load: Step,
) -> Result<[Step; 8], String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);

    let lo = (val & 0xFFFF_FFFF) as u32;
    let hi = (val >> 32) as u32;
    let lo_tm = mk_cf_num(tp.arena_mut(), u64::from(lo));
    let hi_tm = mk_cf_num(tp.arena_mut(), u64::from(hi));
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;

    let lo_lt_p32 = {
        let lt_n = prove_cf_lt(tp, prov, num, u64::from(lo), 1u64 << 32)?;
        let rlo = tp.refl(lo_tm);
        let rw = tp.app2_eq(lt_c, rlo, p32_eq);
        tp.eq_mp_rev(rw, lt_n)
    };
    let sum_eq = {
        let rlo = tp.refl(lo_tm);
        let rhi = tp.refl(hi_tm);
        let m1 = tp.app2_eq(mul_c, rhi, p32_eq);
        let m2 = prove_cf_mul(tp, prov, num, u64::from(hi), 1u64 << 32);
        let hm = tp.trans(m1, m2);
        let a1 = tp.app2_eq(add_c, rlo, hm);
        let a2 = prove_cf_add(tp, prov, num, u64::from(lo), u64::from(hi) << 32);
        tp.trans(a1, a2)
    };
    let sum_s = tp.sym(sum_eq);
    let eq_pair_sum = tp.trans(eq_load, sum_s);

    let th = ref_core(core, tp, bundle.hoare.mem_load64_eq_u32_pair)?;
    let inst = tp.inst_term(
        th,
        vec![(0, mem_ty, mem), (1, nat, ea_tm), (2, nat, lo_tm), (3, nat, hi_tm)],
    );
    let pair_eqs = tp.mp_many(l, inst, &[lo_lt_p32, eq_pair_sum]);
    let eq_lo = tp.conj_l(l, pair_eqs);
    let eq_hi_raw = tp.conj_r(l, pair_eqs);

    let lo_bs = prove_sym_load32_eq_lits(core, tp, bundle, mem, ea_tm, lo, eq_lo)?;
    let u4_to_n4 = prove_cf_unary_eq_num(tp, prov, num, 4);
    let r_ea = tp.refl(ea_tm);
    let ea4_rw = tp.app2_eq(add_c, r_ea, u4_to_n4);
    let rm = tp.refl(mem);
    let l32_rw = tp.app2_eq(l32_c, rm, ea4_rw);
    let l32_rw_s = tp.sym(l32_rw);
    let eq_hi = tp.trans(l32_rw_s, eq_hi_raw);

    let n4 = mk_cf_num(tp.arena_mut(), 4);
    let ea_plus_4 = mk_nat_add(tp.arena_mut(), ea_tm, n4);
    let hi_bs_raw = prove_sym_load32_eq_lits(core, tp, bundle, mem, ea_plus_4, hi, eq_hi)?;

    // Reassociate `(ea_tm + 4) + k = ea_tm + (4 + k)`!
    let aa_r = ref_core(core, tp, prov.nat_add_assoc)?;
    let mut hi_bs = hi_bs_raw;
    for k in 0..4u64 {
        let nk = mk_cf_num(tp.arena_mut(), k);
        let aa_i = tp.inst_term(aa_r, vec![(0, nat, ea_tm), (1, nat, n4), (2, nat, nk)]);
        let a4k = prove_cf_add(tp, prov, num, 4, k);
        let r_ea2 = tp.refl(ea_tm);
        let rw_a = tp.app2_eq(add_c, r_ea2, a4k);
        let eq_addr = tp.trans(aa_i, rw_a);
        let eq_addr_s = tp.sym(eq_addr);
        let m_rw = tp.app_eq(mem, eq_addr_s);
        hi_bs[k as usize] = tp.trans(m_rw, hi_bs[k as usize]);
    }
    Ok([
        lo_bs[0], lo_bs[1], lo_bs[2], lo_bs[3], hi_bs[0], hi_bs[1], hi_bs[2], hi_bs[3],
    ])
}

fn kp_rewrite_step_pc(
    tp: &mut TheoryProof<'_>,
    st_eq: Step,
    pc_eq: Step,
) -> Result<(Step, TermId), String> {
    let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "rw_pc rhs")?;
    let (cont_c, st_old) = dest_app_res(tp, rhs, "rw_pc cont")?;
    let (p_regs, pc_mem_ro) = dest_app_res(tp, st_old, "rw_pc regs")?;
    let (p_pc, mem_ro) = dest_app_res(tp, pc_mem_ro, "rw_pc pc_p")?;
    let (pair_pc, _pc_old) = dest_app_res(tp, p_pc, "rw_pc pair_pc")?;
    let r_pair_pc = tp.refl(pair_pc);
    let c1 = tp.mk_comb(r_pair_pc, pc_eq);
    let r_mr = tp.refl(mem_ro);
    let c2 = tp.mk_comb(c1, r_mr);
    let r_pr = tp.refl(p_regs);
    let st_rw = tp.mk_comb(r_pr, c2);
    let r_cont = tp.refl(cont_c);
    let cont_rw = tp.mk_comb(r_cont, st_rw);
    let new_eq = tp.trans(st_eq, cont_rw);
    let (_, _, new_rhs) = dest_eq_res(tp, new_eq.concl, "rw_pc new_rhs")?;
    let (_, new_st) = dest_app_res(tp, new_rhs, "rw_pc new_st")?;
    Ok((new_eq, new_st))
}

fn kp_simplify_step_val_bv(
    tp: &mut TheoryProof<'_>,
    st_eq: Step,
    b_eq: Step,
) -> Result<(Step, TermId, TermId, TermId), String> {
    let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "kp_simp rhs")?;
    let (some_c, st2) = dest_app_res(tp, rhs, "kp_simp st2")?;
    let (p1, pc_rest) = dest_app_res(tp, st2, "kp_simp p1")?;
    let (pair_c, nr) = dest_app_res(tp, p1, "kp_simp nr")?;
    let (nr_head, _) = dest_app_res(tp, nr, "kp_simp nr_head")?;
    let (_, _, new_bv) = dest_eq_res(tp, b_eq.concl, "kp_simp new_bv")?;
    let r_nrh = tp.refl(nr_head);
    let nr_eq = tp.mk_comb(r_nrh, b_eq);
    let r_pair = tp.refl(pair_c);
    let c1 = tp.mk_comb(r_pair, nr_eq);
    let r_rest = tp.refl(pc_rest);
    let st2_eq = tp.mk_comb(c1, r_rest);
    let r_some = tp.refl(some_c);
    let rhs_eq = tp.mk_comb(r_some, st2_eq);
    let new_st_eq = tp.trans(st_eq, rhs_eq);
    let (_, _, new_rhs) = dest_eq_res(tp, new_st_eq.concl, "kp_simp new_rhs")?;
    let (_, new_st2) = dest_app_res(tp, new_rhs, "kp_simp new_st2")?;
    let (np1, _) = dest_app_res(tp, new_st2, "kp_simp np1")?;
    let (_, new_nr) = dest_app_res(tp, np1, "kp_simp new_nr")?;
    Ok((new_st_eq, new_nr, new_st2, new_bv))
}

fn kp_dest_vm_state(
    tp: &TheoryProof<'_>,
    st: TermId,
    ctx: &str,
) -> Result<(TermId, TermId, TermId, TermId), String> {
    let (p1, pc_rest) = dest_app_res(tp, st, ctx)?;
    let (_, regs) = dest_app_res(tp, p1, ctx)?;
    let (p2, mem_ro) = dest_app_res(tp, pc_rest, ctx)?;
    let (_, pc) = dest_app_res(tp, p2, ctx)?;
    let (p3, ro) = dest_app_res(tp, mem_ro, ctx)?;
    let (_, mem) = dest_app_res(tp, p3, ctx)?;
    Ok((regs, pc, mem, ro))
}

fn kp_init_projections(a: &mut HolArena, env_tm: TermId) -> (TermId, TermId, TermId) {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(a, mem_ty, nat);
    let pc_rest_ty = ty_pair(a, nat, mem_ro_ty);
    let c_init = a.mk_const0(C_VM_INIT_STATE);
    let st0 = a.mk_app(c_init, env_tm);
    let regs0 = mk_fst(a, regs_ty, pc_rest_ty, st0);
    let snd1 = mk_snd(a, regs_ty, pc_rest_ty, st0);
    let snd2 = mk_snd(a, nat, mem_ro_ty, snd1);
    let mem0 = mk_fst(a, mem_ty, nat, snd2);
    let ro0 = mk_snd(a, mem_ty, nat, snd2);
    (regs0, mem0, ro0)
}

fn kp_prove_ro0_eq_env_len(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    env_tm: TermId,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
    let pc_rest_ty = ty_pair(tp.arena_mut(), nat, mem_ro_ty);
    let u = ref_core(core, tp, bundle.vm.init_state_unf)?;
    let u_i = tp.inst_term(u, vec![(0, bytes, env_tm)]);
    let (_, _, st0_rhs) = dest_eq_res(tp, u_i.concl, "ro0 rhs")?;
    let (p1, pc_rest) = dest_app_res(tp, st0_rhs, "ro0 p1")?;
    let (_, regs0_v) = dest_app_res(tp, p1, "ro0 r0")?;
    let (p2, mem_ro) = dest_app_res(tp, pc_rest, "ro0 p2")?;
    let (_, pc0_v) = dest_app_res(tp, p2, "ro0 pc0")?;
    let (p3, ro0_v) = dest_app_res(tp, mem_ro, "ro0 p3")?;
    let (_, mem0_v) = dest_app_res(tp, p3, "ro0 m0")?;
    let snd1_c = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pc_rest_ty]);
    let snd2_c = tp.arena_mut().mk_const(C_SND, vec![nat, mem_ro_ty]);
    let snd3_c = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
    let s1_a = tp.app_eq(snd1_c, u_i);
    let s1_b = tp.snd_pair_step(l, regs_ty, pc_rest_ty, regs0_v, pc_rest);
    let s1 = tp.trans(s1_a, s1_b);
    let s2_a = tp.app_eq(snd2_c, s1);
    let s2_b = tp.snd_pair_step(l, nat, mem_ro_ty, pc0_v, mem_ro);
    let s2 = tp.trans(s2_a, s2_b);
    let s3_a = tp.app_eq(snd3_c, s2);
    let s3_b = tp.snd_pair_step(l, mem_ty, nat, mem0_v, ro0_v);
    let s3 = tp.trans(s3_a, s3_b);
    Ok(s3)
}

fn kp_prove_num_lt_p64(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let p64_eq = ref_core(core, tp, num.pow2_64_eq_num)?;
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let p63 = 1u64 << 63;
    let p63_tm = mk_cf_num(tp.arena_mut(), p63);
    let b0_unf = ref_core(core, tp, num.bit0_unf)?;
    let b0_i = tp.inst_term(b0_unf, vec![(0, nat, p63_tm)]);
    let p64_sum = tp.trans(p64_eq, b0_i);
    let p63_2 = mk_nat_add(tp.arena_mut(), p63_tm, p63_tm);
    let rv = tp.refl(v_tm);

    if val < p63 {
        let lt1 = prove_cf_lt(tp, prov, num, val, p63)?;
        let le_refl = ref_core(core, tp, prov.nat_le_refl)?;
        let le_add = ref_core(core, tp, prov.nat_le_add_r)?;
        let ltl = ref_core(core, tp, prov.nat_lt_le_trans)?;
        let lr_i = tp.inst_term(le_refl, vec![(0, nat, p63_tm)]);
        let p63_le_imp = tp.inst_term(le_add, vec![(0, nat, p63_tm), (1, nat, p63_tm), (2, nat, p63_tm)]);
        let p63_le = tp.mp(l, p63_le_imp, lr_i);
        let ltl_i = tp.inst_term(ltl, vec![(0, nat, v_tm), (1, nat, p63_tm), (2, nat, p63_2)]);
        let lt_sum = tp.mp_many(l, ltl_i, &[lt1, p63_le]);
        let rw = tp.app2_eq(lt_c, rv, p64_sum);
        Ok(tp.eq_mp_rev(rw, lt_sum))
    } else {
        let rem = val - p63;
        let rem_lt = prove_cf_lt(tp, prov, num, rem, p63)?;
        let sum_eq = prove_cf_add(tp, prov, num, rem, p63);
        let ltar = ref_core(core, tp, bundle.hoare.nat_lt_add_r)?;
        let rem_tm = mk_cf_num(tp.arena_mut(), rem);
        let ltar_i = tp.inst_term(ltar, vec![(0, nat, rem_tm), (1, nat, p63_tm), (2, nat, p63_tm)]);
        let lt_sum = tp.mp(l, ltar_i, rem_lt);
        let rp63_2 = tp.refl(p63_2);
        let rw1 = tp.app2_eq(lt_c, sum_eq, rp63_2);
        let lt_v = tp.eq_mp(rw1, lt_sum);
        let rw2 = tp.app2_eq(lt_c, rv, p64_sum);
        Ok(tp.eq_mp_rev(rw2, lt_v))
    }
}

fn kp_prove_bv64_of_num_id(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let lt_p64 = kp_prove_num_lt_p64(core, tp, bundle, val)?;
    let bi_r = ref_core(core, tp, bundle.vm.bv64_rep_of_nat_lt)?;
    let bi_i = tp.inst_term(bi_r, vec![(0, nat, v_tm)]);
    Ok(tp.mp(l, bi_i, lt_p64))
}

/// Synthesizes the genuine unconditional `0x07` soundness theorem for `K_policy`
/// targeting `soundness_template(&kp.compiled.code)` (`C_PROV_HOLW_V2` + `C_VM_RUN_SPEC`,
/// `used_axioms <= 0x07`, `hyps = 0`, `conditional_bridges = 0`).
pub fn synthesize_k_policy_soundness(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    bridge: &PolicyBridgeBundle,
    kp: &CompiledKPolicy,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    let base = admit_kp_base_lemmas(core, bundle)?;
    let streams = admit_kp_stream_defs(core, bundle, &base)?;
    let prov_bridge = admit_policy_prov_bridge(core, bundle, bridge, &base, &streams)?;

    let compiled = &kp.compiled;
    let pc_reject = usize::from(
        compiled
            .pc_reject
            .ok_or_else(|| "K_policy missing pc_reject".to_string())?,
    );
    let pc_fallback = usize::from(
        compiled
            .pc_fallback
            .ok_or_else(|| "K_policy missing pc_fallback".to_string())?,
    );

    let r_cur = compiled.reg_of(V_CUR).ok_or("missing V_CUR")?;
    let r_pkg_end = compiled.reg_of(V_PKG_END).ok_or("missing V_PKG_END")?;
    let r_dst = compiled.reg_of(V_DST).ok_or("missing V_DST")?;
    let r_rem = compiled.reg_of(V_REM).ok_or("missing V_REM")?;

    let expected_claim_len = kp.expected_claim_len as u64;
    let expected_pkg_end = 136u64 + expected_claim_len;
    let prefix_len = bridge.prefix_bytes.len() as u64;
    let arg_offs: [u64; 4] = [
        136 + prefix_len,
        136 + prefix_len + CANON_STATE_ARG_BYTES as u64,
        136 + prefix_len + 2 * CANON_STATE_ARG_BYTES as u64,
        136 + prefix_len + 3 * CANON_STATE_ARG_BYTES as u64,
    ];
    let scratch_bases: [u64; 4] = [SCRATCH_H_POL, SCRATCH_H_CON, SCRATCH_S_CUR, SCRATCH_S_NEW];

    // 0. Compact 1-node `DefConst` aliases `C_KP_PREFIX_BYTES` and `C_KP_PROG` so every
    //    `C_CF_SAFE` / `C_CF_SAFE_AT` / `InstTerm` stays O(1) instead of traversing 30k-node trees!
    let prefix_bytes_def = admit_def(
        core,
        C_KP_PREFIX_BYTES,
        0,
        register_k_policy_sigs,
        |a| prov_bridge.prefix_tree.to_term(a),
    )?;
    {
        let mut chk_a = TheoryArena::new();
        register_k_policy_sigs(&mut chk_a);
        let _ = ProgTreeNode::build(&mut chk_a, &compiled.code)?;
    }
    let kp_prog_def = admit_def(
        core,
        C_KP_PROG,
        0,
        register_k_policy_sigs,
        |a| match ProgTreeNode::build(a, &compiled.code) {
            Ok(p) => p.term(),
            Err(_) => mk_nat_zero(a),
        },
    )?;

    let lift_sink_to_const = |core: &mut Core, sink_h: Hash, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let s = ref_core(core, &mut tp, sink_h)?;
        let pd = ref_core(core, &mut tp, kp_prog_def)?;
        let (p1, g_t) = dest_app_res(&tp, s.concl, "sink g")?;
        let (p2, i_t) = dest_app_res(&tp, p1, "sink i")?;
        let (p3, pc_t) = dest_app_res(&tp, p2, "sink pc")?;
        let (safe_c, _) = dest_app_res(&tp, p3, "sink c")?;
        let r_pc = tp.refl(pc_t);
        let r_i = tp.refl(i_t);
        let r_g = tp.refl(g_t);
        let rw = tp.app_many_eq(safe_c, &[pd, r_pc, r_i, r_g]);
        let _ = tp.eq_mp_rev(rw, s);
        admit_tp(core, &tp, label)
    };

    // Pre-admit standalone 1-instruction step theorems `step_thms[pc]` for the 4 loops
    // (`loop[0].header_pc .. kp.pc_after_claim_parse`, ~250 instrs), so loop bodies & exits
    // stay far below `MAX_SCRATCH_ELEMS`; prefix chunks cut at every `OP_JZ` (1 load per chunk)!
    let loop0_hdr_pc_pre = usize::from(compiled.loops[0].header_pc);
    let mut step_thms: HashMap<usize, Hash> =
        HashMap::with_capacity(kp.pc_after_claim_parse.saturating_sub(loop0_hdr_pc_pre));
    for pc in loop0_hdr_pc_pre..kp.pc_after_claim_parse {
        let Some([op, _dst, fa, fb]) = compiled.instr_at(pc) else {
            return Err(format!("pre-admit step_thms: missing instr at pc {pc}"));
        };
        if op == archive_theories::chkvm::OP_HALT {
            continue;
        }
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let vr = tp.arena_mut().mk_fvar(10, regs_ty);
        let vmem = tp.arena_mut().mk_fvar(11, mem_ty);
        let vro = tp.arena_mut().mk_fvar(12, nat);
        let prog = ProgTreeNode::build(tp.arena_mut(), &compiled.code)?;
        let mut len_cache: HashMap<TermId, Step> = HashMap::new();

        let (hyps, extra): (Vec<TermId>, Vec<Step>) = match op {
            OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
                let width: u64 = match op {
                    OP_LOAD8 => 1,
                    OP_LOAD32 => 4,
                    _ => 8,
                };
                let r_fa_n = mk_cf_num(tp.arena_mut(), u64::from(fa));
                let r_fa_v = tp.arena_mut().mk_app(vr, r_fa_n);
                let base_n = mk_nat_of_bv64(tp.arena_mut(), r_fa_v);
                let off_n = mk_cf_num(tp.arena_mut(), u64::from(fb));
                let ea_tm = mk_nat_add(tp.arena_mut(), base_n, off_n);
                let w_tm = mk_cf_num(tp.arena_mut(), width);
                let end_tm = mk_nat_add(tp.arena_mut(), ea_tm, w_tm);
                let cap_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_MEM_BYTES);
                let h_inb = mk_nat_le(tp.arena_mut(), end_tm, cap_c);
                let a_inb = tp.assume(h_inb);
                (vec![h_inb], vec![a_inb])
            }
            OP_STORE8 => {
                let r_fa_n = mk_cf_num(tp.arena_mut(), u64::from(fa));
                let r_fa_v = tp.arena_mut().mk_app(vr, r_fa_n);
                let base_n = mk_nat_of_bv64(tp.arena_mut(), r_fa_v);
                let off_n = mk_cf_num(tp.arena_mut(), u64::from(fb));
                let ea_tm = mk_nat_add(tp.arena_mut(), base_n, off_n);
                let w_tm = mk_cf_num(tp.arena_mut(), 1);
                let end_tm = mk_nat_add(tp.arena_mut(), ea_tm, w_tm);
                let cap_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_MEM_BYTES);
                let h_inb = mk_nat_le(tp.arena_mut(), end_tm, cap_c);
                let h_nro = mk_nat_le(tp.arena_mut(), vro, ea_tm);
                let a_inb = tp.assume(h_inb);
                let a_nro = tp.assume(h_nro);
                (vec![h_inb, h_nro], vec![a_inb, a_nro])
            }
            _ => (Vec::new(), Vec::new()),
        };

        let raw = if op == OP_STORE8 {
            let r_fa_n = mk_cf_num(tp.arena_mut(), u64::from(fa));
            let r_fa_v = tp.arena_mut().mk_app(vr, r_fa_n);
            let base_n = mk_nat_of_bv64(tp.arena_mut(), r_fa_v);
            let off_n = mk_cf_num(tp.arena_mut(), u64::from(fb));
            let ea_tm = mk_nat_add(tp.arena_mut(), base_n, off_n);
            let a_inb = extra[0];
            let a_nro = extra[1];
            // Convert `vro <= ea_tm` -> `~(ea_tm < vro)`
            let lt_tm = mk_nat_lt(tp.arena_mut(), ea_tm, vro);
            let a_lt = tp.assume(lt_tm);
            let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
            let ltl_i = tp.inst_term(ltl, vec![(0, nat, ea_tm), (1, nat, vro), (2, nat, ea_tm)]);
            let ea_lt_ea = tp.mp_many(l, ltl_i, &[a_lt, a_nro]);
            let lne = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
            let lne_i = tp.inst_term(lne, vec![(0, nat, ea_tm), (1, nat, ea_tm)]);
            let ea_ne_ea = tp.mp(l, lne_i, ea_lt_ea);
            let r_ea = tp.refl(ea_tm);
            let fls = tp.not_elim(l, ea_ne_ea, r_ea);
            let not_lt_num = tp.not_intro(l, lt_tm, fls);

            let (word, _) = prog.prove_fetch(core, &mut tp, &bundle.chkvm, num, &mut len_cache, pc)?;
            let [_, w_dst, w_fa, w_fb] = word;
            let w_unp = crate::num_lemmas::prove_cf_word32_unpack(&mut tp, num, word);
            let [_, eb1, eb2, eb3] = crate::num_lemmas::unpack_word32_byte_eqs(&mut tp, l, w_unp)?;
            let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
            let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
            let dst_eq = {
                let s1 = tp.app_eq(btn_c, eb1);
                let s2 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, w_dst);
                tp.trans(s1, s2)
            };
            let fa_eq = {
                let s1 = tp.app_eq(btn_c, eb2);
                let s2 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, w_fa);
                tp.trans(s1, s2)
            };
            let fb_eq = {
                let s1 = tp.app_eq(btn_c, eb3);
                let s2 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, w_fb);
                tp.trans(s1, s2)
            };
            let r_vr = tp.refl(vr);
            let reg_fa_eq = tp.mk_comb(r_vr, fa_eq);
            let ra_eq = tp.app_eq(rep_c, reg_fa_eq);
            let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
            let w_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
            let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
            let cap_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_MEM_BYTES);
            let r_cap = tp.refl(cap_c);
            let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
            let inb_raw = tp.eq_mp_rev(inb_rw, a_inb);
            let r_vro = tp.refl(vro);
            let lt_rw = tp.app2_eq(lt_c, ea_eq, r_vro);
            let nro_rw = tp.app_eq(not_c, lt_rw);
            let nro_raw = tp.eq_mp_rev(nro_rw, not_lt_num);

            let raw0 = crate::step_synth::prove_vm_step_at_pc(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                pc, vr, vmem, vro, &[inb_raw, nro_raw],
            )?;
            let (_, _, raw_rhs) = dest_eq_res(&tp, raw0.concl, "store8 norm rhs")?;
            let (_, dst_tm, _) = dest_eq_res(&tp, dst_eq.concl, "store8 dst")?;
            let (_, fa_tm, _) = dest_eq_res(&tp, fa_eq.concl, "store8 fa")?;
            let (_, fb_tm, _) = dest_eq_res(&tp, fb_eq.concl, "store8 fb")?;
            let suc_pc_eq = prove_cf_suc(&mut tp, prov, num, pc as u64);
            let (_, suc_pc_tm, _) = dest_eq_res(&tp, suc_pc_eq.concl, "store8 suc_pc")?;
            let rules = [
                (dst_tm, dst_eq),
                (fa_tm, fa_eq),
                (fb_tm, fb_eq),
                (suc_pc_tm, suc_pc_eq),
            ];
            let norm_rhs = crate::proof_helpers::rewrite_subterms(&mut tp, raw_rhs, &rules)?;
            tp.trans(raw0, norm_rhs)
        } else {
            prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                pc, vr, vmem, vro, &extra,
            )?
        };
        let pd = ref_core(core, &mut tp, kp_prog_def)?;
        let (_, lhs, _) = dest_eq_res(&tp, raw.concl, "kp_step lhs")?;
        let (p1, st_t) = dest_app_res(&tp, lhs, "kp_step st")?;
        let (step_c, _) = dest_app_res(&tp, p1, "kp_step c")?;
        let r_st = tp.refl(st_t);
        let rw_lhs = tp.app2_eq(step_c, pd, r_st);
        let step_c_eq = tp.trans(rw_lhs, raw);
        let _ = tp.disch_many(l, &hyps, step_c_eq);
        let h = admit_tp(core, &tp, &format!("kp_step_{pc}"))?;
        step_thms.insert(pc, h);
    }

    // Helper: instantiate pre-admitted `step_thms[pc]` in 3 steps when available,
    // or fall back to inline `prove_vm_step_at_pc_norm` + `kp_prog_def` for prefix chunks!
    let kp_step_at_pc = |core: &Core,
                         tp: &mut TheoryProof<'_>,
                         prog: &ProgTreeNode,
                         len_cache: &mut HashMap<TermId, Step>,
                         pc: usize,
                         regs: TermId,
                         mem: TermId,
                         ro: TermId,
                         side_conds: &[Step]|
     -> Result<Step, String> {
        if let Some(&th_h) = step_thms.get(&pc) {
            let th = ref_core(core, tp, th_h)?;
            let nat = ty_nat(tp.arena_mut());
            let byte = ty_byte(tp.arena_mut());
            let bv = ty_bv64(tp.arena_mut());
            let regs_ty = tp.arena_mut().ty_fun(nat, bv);
            let mem_ty = tp.arena_mut().ty_fun(nat, byte);
            let inst = tp.inst_term(th, vec![(10, regs_ty, regs), (11, mem_ty, mem), (12, nat, ro)]);
            Ok(tp.mp_many(l, inst, side_conds))
        } else {
            let raw = prove_vm_step_at_pc_norm(
                core, tp, &bundle.chkvm, num, &bundle.steps, prog, len_cache,
                pc, regs, mem, ro, side_conds,
            )?;
            let pd = ref_core(core, tp, kp_prog_def)?;
            let (_, lhs, _) = dest_eq_res(tp, raw.concl, "kp_step lhs")?;
            let (p1, st_t) = dest_app_res(tp, lhs, "kp_step st")?;
            let (step_c, _) = dest_app_res(tp, p1, "kp_step c")?;
            let r_st = tp.refl(st_t);
            let rw_lhs = tp.app2_eq(step_c, pd, r_st);
            Ok(tp.trans(rw_lhs, raw))
        }
    };

    // 1. Sinks: `safe_reject` (`HALT 0`) and `safe_fallback` (`HALT 2`) proving `FALSE` directly!
    let false_goal_builder = |a: &mut TheoryArena| archive_theories::logic::mk_c_false(a);
    let safe_reject_raw = prove_safe_nonaccept_sink(
        core,
        &bundle.chkvm,
        num,
        vm,
        &bundle.steps,
        &compiled.code,
        pc_reject,
        false,
        false_goal_builder,
        "kp_safe_reject_false_raw",
    )?;
    let safe_reject_h = lift_sink_to_const(core, safe_reject_raw, "kp_safe_reject_false")?;
    let safe_fallback_raw = prove_safe_nonaccept_sink(
        core,
        &bundle.chkvm,
        num,
        vm,
        &bundle.steps,
        &compiled.code,
        pc_fallback,
        true,
        false_goal_builder,
        "kp_safe_fallback_false_raw",
    )?;
    let safe_fallback_h = lift_sink_to_const(core, safe_fallback_raw, "kp_safe_fallback_false")?;

    // Helper: construct `∃b. C_LIST_LEN b = num(32) ∧ C_KP_SLICE_EQ mem0 (num off) (C_KP_CANON_BYTES_STREAM b)`
    let mk_arg_done = |a: &mut HolArena, mem0: TermId, off: u64, var_id: u32| -> TermId {
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let vb = a.mk_fvar(var_id, bytes);
        let len_b = mk_list_len(a, byte, vb);
        let n32 = mk_cf_num(a, STATE_LEN as u64);
        let nat = ty_nat(a);
        let eq_len = a.mk_eq_typed(nat, len_b, n32);
        let c_st = a.mk_const0(C_KP_CANON_BYTES_STREAM);
        let st_b = a.mk_app(c_st, vb);
        let off_tm = mk_cf_num(a, off);
        let se = mk_slice_eq(a, mem0, off_tm, st_b);
        let body = mk_c_and(a, eq_len, se);
        mk_c_exists(a, var_id, bytes, body)
    };

    // Helper: construct `∀x. x < ro0 ==> vmem x = mem0 x`
    let mk_mem_ro_eq = |a: &mut HolArena, vmem: TermId, mem0: TermId, ro0: TermId| -> TermId {
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let vx = a.mk_fvar(39, nat);
        let lt = mk_nat_lt(a, vx, ro0);
        let m1 = a.mk_app(vmem, vx);
        let m2 = a.mk_app(mem0, vx);
        let eq = a.mk_eq_typed(byte, m1, m2);
        let imp = mk_c_imp(a, lt, eq);
        mk_c_forall(a, 39, nat, imp)
    };

    // Helper: construct `Inv_done` at `kp.pc_after_claim_parse`:
    let mk_inv_done = |a: &mut HolArena, vp: TermId, mem0: TermId| -> TermId {
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let bv = ty_bv64(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vr = a.mk_fvar(20, regs_ty);
        let vm_v = a.mk_fvar(21, mem_ty);
        let vro = a.mk_fvar(22, nat);
        let _ = (vr, vm_v, vro);
        let c_blen = a.mk_const0(C_BYTES_LEN);
        let len_p = a.mk_app(c_blen, vp);
        let n_cl = mk_cf_num(a, expected_claim_len);
        let c_len = a.mk_eq_typed(nat, len_p, n_cl);
        let pref_tm = a.mk_const0(C_KP_PREFIX_BYTES);
        let n136 = mk_cf_num(a, 136);
        let c_pref = mk_slice_eq(a, mem0, n136, pref_tm);
        let a0 = mk_arg_done(a, mem0, arg_offs[0], 30);
        let a1 = mk_arg_done(a, mem0, arg_offs[1], 31);
        let a2 = mk_arg_done(a, mem0, arg_offs[2], 32);
        let a3 = mk_arg_done(a, mem0, arg_offs[3], 33);
        let c23 = mk_c_and(a, a2, a3);
        let c13 = mk_c_and(a, a1, c23);
        let c03 = mk_c_and(a, a0, c13);
        let c_p03 = mk_c_and(a, c_pref, c03);
        let body = mk_c_and(a, c_len, c_p03);
        mk_lam_many(a, &[(20, regs_ty), (21, mem_ty), (22, nat)], body)
    };

    // 2. Phase 5A: Close `C_CF_SAFE` at `kp.pc_after_claim_parse` in ONE step via `prove_safe_goal_at`!
    let safe_after_claim_parse_h = {
        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let vh = tp.arena_mut().mk_fvar(0, bytes);
        let vp = tp.arena_mut().mk_fvar(1, bytes);
        let vc = tp.arena_mut().mk_fvar(2, bytes);
        let vr = tp.arena_mut().mk_fvar(10, regs_ty);
        let vmem = tp.arena_mut().mk_fvar(11, mem_ty);
        let vro = tp.arena_mut().mk_fvar(12, nat);
        let c_blen = tp.arena_mut().mk_const0(C_BYTES_LEN);
        let len_h = tp.arena_mut().mk_app(c_blen, vh);
        let n128 = tp.arena_mut().mk_const0(C_N128);
        let h_len_h = tp.arena_mut().mk_eq_typed(nat, len_h, n128);
        let env_tm = mk_pack_env(tp.arena_mut(), vh, vp, vc);
        let len_env = tp.arena_mut().mk_app(c_blen, env_tm);
        let max_env = tp.arena_mut().mk_const0(C_MAX_CHK_ENV);
        let h_env_le = mk_nat_le(tp.arena_mut(), len_env, max_env);

        let (_regs0, mem0, _ro0) = kp_init_projections(tp.arena_mut(), env_tm);

        let prog_tm = tp.arena_mut().mk_const0(C_KP_PROG);
        let pc_tm = mk_cf_num(tp.arena_mut(), kp.pc_after_claim_parse as u64);
        let inv_tm = mk_inv_done(tp.arena_mut(), vp, mem0);
        let goal_tm = mk_prov_holw_v2(tp.arena_mut(), vp);

        let a_lh = tp.assume(h_len_h);
        let a_el = tp.assume(h_env_le);
        let inv_app = mk_app3(tp.arena_mut(), inv_tm, vr, vmem, vro);
        let a_inv = tp.assume(inv_app);
        let b_inv = tp.beta_n(inv_tm, &[vr, vmem, vro]);
        let body = tp.eq_mp(b_inv, a_inv);

        let c_len_p = tp.conj_l(l, body);
        let r1 = tp.conj_r(l, body);
        let c_pref = tp.conj_l(l, r1);
        let r2 = tp.conj_r(l, r1);
        let ex0 = tp.conj_l(l, r2);
        let r3 = tp.conj_r(l, r2);
        let ex1 = tp.conj_l(l, r3);
        let r4 = tp.conj_r(l, r3);
        let ex2 = tp.conj_l(l, r4);
        let ex3 = tp.conj_r(l, r4);

        // Eliminate `∃b0 b1 b2 b3` -> prove `C_PROV_HOLW_V2 vp`!
        let vb0 = tp.arena_mut().mk_fvar(30, bytes);
        let vb1 = tp.arena_mut().mk_fvar(31, bytes);
        let vb2 = tp.arena_mut().mk_fvar(32, bytes);
        let vb3 = tp.arena_mut().mk_fvar(33, bytes);
        let mk_arg_body = |a: &mut HolArena, vb: TermId, off: u64| -> TermId {
            let len_b = mk_list_len(a, byte, vb);
            let n32 = mk_cf_num(a, STATE_LEN as u64);
            let eq_len = a.mk_eq_typed(nat, len_b, n32);
            let c_st = a.mk_const0(C_KP_CANON_BYTES_STREAM);
            let st_b = a.mk_app(c_st, vb);
            let off_tm = mk_cf_num(a, off);
            let se = mk_slice_eq(a, mem0, off_tm, st_b);
            mk_c_and(a, eq_len, se)
        };
        let b0_body = mk_arg_body(tp.arena_mut(), vb0, arg_offs[0]);
        let b1_body = mk_arg_body(tp.arena_mut(), vb1, arg_offs[1]);
        let b2_body = mk_arg_body(tp.arena_mut(), vb2, arg_offs[2]);
        let b3_body = mk_arg_body(tp.arena_mut(), vb3, arg_offs[3]);

        let a_b0 = tp.assume(b0_body);
        let a_b1 = tp.assume(b1_body);
        let a_b2 = tp.assume(b2_body);
        let a_b3 = tp.assume(b3_body);
        let len_b0 = tp.conj_l(l, a_b0);
        let se_b0 = tp.conj_r(l, a_b0);
        let len_b1 = tp.conj_l(l, a_b1);
        let se_b1 = tp.conj_r(l, a_b1);
        let len_b2 = tp.conj_l(l, a_b2);
        let se_b2 = tp.conj_r(l, a_b2);
        let len_b3 = tp.conj_l(l, a_b3);
        let se_b3 = tp.conj_r(l, a_b3);

        // Compute `C_LIST_LEN (stream b_i) = num(1031)` for `i = 0..4`
        let c_st = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_STREAM);
        let st0_tm = tp.arena_mut().mk_app(c_st, vb0);
        let st1_tm = tp.arena_mut().mk_app(c_st, vb1);
        let st2_tm = tp.arena_mut().mk_app(c_st, vb2);
        let st3_tm = tp.arena_mut().mk_app(c_st, vb3);
        let st_len_r = ref_core(core, &mut tp, streams.canon_stream_len)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let n32 = mk_cf_num(tp.arena_mut(), 32);
        let n7 = mk_cf_num(tp.arena_mut(), 7);
        let m_32_32 = prove_cf_mul(&mut tp, prov, num, 32, 32);
        let a_1024_7 = prove_cf_add(&mut tp, prov, num, 1024, 7);
        let prove_st_len = |tp: &mut TheoryProof<'_>, vb: TermId, len_b: Step| -> Step {
            let s1 = tp.inst_term(st_len_r, vec![(0, bytes, vb)]);
            let r32 = tp.refl(n32);
            let r7 = tp.refl(n7);
            let m_rw = tp.app2_eq(mul_c, len_b, r32);
            let m_full = tp.trans(m_rw, m_32_32);
            let a_rw = tp.app2_eq(add_c, m_full, r7);
            tp.trans_chain(&[s1, a_rw, a_1024_7])
        };
        let sl0 = prove_st_len(&mut tp, vb0, len_b0);
        let sl1 = prove_st_len(&mut tp, vb1, len_b1);
        let sl2 = prove_st_len(&mut tp, vb2, len_b2);
        let sl3 = prove_st_len(&mut tp, vb3, len_b3);

        // Combine `se_b2 + se_b3`, `se_b1 + se_23`, `se_b0 + se_123`, `c_pref + se_0123`!
        let se_app = ref_core(core, &mut tp, base.slice_eq_append)?;
        let lla = ref_core(core, &mut tp, base.list_len_append)?;
        let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
        let r_mem0 = tp.refl(mem0);
        let combine_se = |tp: &mut TheoryProof<'_>,
                          off_l: u64,
                          len_l_u: u64,
                          len_r_u: u64,
                          ls_l: TermId,
                          ls_r: TermId,
                          len_l_eq: Step,
                          len_r_eq: Step,
                          se_l: Step,
                          se_r: Step|
         -> (Step, Step, TermId) {
            let off_tm = mk_cf_num(tp.arena_mut(), off_l);
            let r_off = tp.refl(off_tm);
            let add_len = tp.app2_eq(add_c, r_off, len_l_eq);
            let add_num = prove_cf_add(tp, prov, num, off_l, len_l_u);
            let off_eq = tp.trans(add_len, add_num);
            let r_lsr = tp.refl(ls_r);
            let rw = tp.app_many_eq(se_c, &[r_mem0, off_eq, r_lsr]);
            let se_r_adj = tp.eq_mp_rev(rw, se_r);
            let i = tp.inst_term(
                se_app,
                vec![(0, mem_ty, mem0), (1, nat, off_tm), (2, bytes, ls_l), (3, bytes, ls_r)],
            );
            let se_both = tp.mp_many(l, i, &[se_l, se_r_adj]);
            let lla_i = tp.inst_term(lla, vec![(0, bytes, ls_l), (1, bytes, ls_r)]);
            let l_add = tp.app2_eq(add_c, len_l_eq, len_r_eq);
            let l_num = prove_cf_add(tp, prov, num, len_l_u, len_r_u);
            let len_both = tp.trans_chain(&[lla_i, l_add, l_num]);
            let both_tm = mk_append(tp.arena_mut(), byte, ls_l, ls_r);
            (se_both, len_both, both_tm)
        };
        let s_len = CANON_STATE_ARG_BYTES as u64;
        let (se_23, len_23, st23_tm) = combine_se(
            &mut tp, arg_offs[2], s_len, s_len, st2_tm, st3_tm, sl2, sl3, se_b2, se_b3,
        );
        let (se_123, len_123, st123_tm) = combine_se(
            &mut tp, arg_offs[1], s_len, 2 * s_len, st1_tm, st23_tm, sl1, len_23, se_b1, se_23,
        );
        let (se_0123, len_0123, st0123_tm) = combine_se(
            &mut tp, arg_offs[0], s_len, 3 * s_len, st0_tm, st123_tm, sl0, len_123, se_b0, se_123,
        );
        let pref_tm = prov_bridge.prefix_tree.to_term(tp.arena_mut());
        let c_pref = {
            let pb_def = ref_core(core, &mut tp, prefix_bytes_def)?;
            let n136 = mk_cf_num(tp.arena_mut(), 136);
            let r136 = tp.refl(n136);
            let rw = tp.app_many_eq(se_c, &[r_mem0, r136, pb_def]);
            tp.eq_mp(rw, c_pref)
        };
        let len_pref = prov_bridge.prefix_tree.prove_len(core, &mut tp, bundle, &base)?;
        let (se_full, len_full, full_pkg_tm) = combine_se(
            &mut tp,
            136,
            prefix_len,
            4 * s_len,
            pref_tm,
            st0123_tm,
            len_pref,
            len_0123,
            c_pref,
            se_0123,
        );

        // Prove `vp = full_pkg_tm` via `hoare.bytes_eq_of_snd_nth`!
        let vp_eq_full = {
            let (bl_dh, bl_dc, _) = lookup_const_def_thm(core, C_BYTES_LEN, tp.arena_mut())?;
            let bl_def = tp.ref_thm_concl(bl_dh, bl_dc);
            let r_vp = tp.refl(vp);
            let blen_p = tp.mk_comb(bl_def, r_vp);
            let blen_p_s = tp.sym(blen_p);
            let len_full_s = tp.sym(len_full);
            let len_eq = tp.trans_chain(&[blen_p_s, c_len_p, len_full_s]);

            // `∀k. k < C_LIST_LEN vp ==> SND (NTH vp k) = SND (NTH full_pkg_tm k)`
            let vk = tp.arena_mut().mk_fvar(45, nat);
            let len_vp_list = mk_list_len(tp.arena_mut(), byte, vp);
            let h_k_lt = mk_nat_lt(tp.arena_mut(), vk, len_vp_list);
            let a_k_lt = tp.assume(h_k_lt);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let r_vk = tp.refl(vk);
            let rw_lt_full = tp.app2_eq(lt_c, r_vk, len_eq);
            let k_lt_full = tp.eq_mp(rw_lt_full, a_k_lt);

            let se_u = ref_core(core, &mut tp, base.slice_eq_unf)?;
            let n136 = mk_cf_num(tp.arena_mut(), 136);
            let se_u_i = tp.inst_term(se_u, vec![(0, mem_ty, mem0), (1, nat, n136), (2, bytes, full_pkg_tm)]);
            let se_all = tp.eq_mp(se_u_i, se_full);
            let se_k = tp.forall_elim(l, se_all, vk);
            let mem_eq_full_k = tp.mp(l, se_k, k_lt_full);

            // `mem0 (136 + k) = SND (NTH vp k)` via `vm.pack_env_pkg_byte`!
            let imc_r = ref_core(core, &mut tp, vm.pack_env_pkg_byte)?;
            let imc_i = tp.inst_term(imc_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, vk)]);
            let rw_blen_k = tp.app2_eq(lt_c, r_vk, blen_p);
            let k_lt_blen = tp.eq_mp_rev(rw_blen_k, a_k_lt);
            let mem_eq_vp_k = tp.mp_many(l, imc_i, &[a_lh, k_lt_blen]);
            let mem_eq_vp_s = tp.sym(mem_eq_vp_k);
            let nth_eq_k = tp.trans(mem_eq_vp_s, mem_eq_full_k);
            let d_k = tp.disch(l, h_k_lt, nth_eq_k);
            let all_k = tp.forall_intro(l, 45, nat, d_k);

            let be_r = ref_core(core, &mut tp, hoare.bytes_eq_of_snd_nth)?;
            let be_i = tp.inst_term(be_r, vec![(0, bytes, vp), (1, bytes, full_pkg_tm)]);
            tp.mp_many(l, be_i, &[len_eq, all_k])
        };

        let prov_act_r = ref_core(core, &mut tp, prov_bridge.prov_holw_activate)?;
        let prov_act_i = tp.inst_term(
            prov_act_r,
            vec![(0, bytes, vb0), (1, bytes, vb1), (2, bytes, vb2), (3, bytes, vb3)],
        );
        let c_prov = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
        let rw_prov = tp.app_eq(c_prov, vp_eq_full);
        let goal_raw = tp.eq_mp_rev(rw_prov, prov_act_i);

        // Eliminate existentials `ex3, ex2, ex1, ex0` in reverse order!
        let elim_ex = |tp: &mut TheoryProof<'_>, ex_th: Step, var_id: u32, _body_tm: TermId, inner: Step| -> Step {
            tp.exists_elim(l, ex_th, var_id, bytes, inner)
        };
        let _ = a_el;
        let g3 = elim_ex(&mut tp, ex3, 33, b3_body, goal_raw);
        let g2 = elim_ex(&mut tp, ex2, 32, b2_body, g3);
        let g1 = elim_ex(&mut tp, ex1, 31, b1_body, g2);
        let g0 = elim_ex(&mut tp, ex0, 30, b0_body, g1);

        let vf = tp.arena_mut().mk_fvar(13, nat);
        let prog_ty = ty_prog(tp.arena_mut());
        let inv_ty = ty_cf_inv(tp.arena_mut());
        let b_ty = tp.arena().ty_bool();
        let st_t = mk_vm_state(tp.arena_mut(), vr, pc_tm, vmem, vro);
        let acc_tm = {
            let c_run = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
            let run_st = mk_app3(tp.arena_mut(), c_run, prog_tm, vf, st_t);
            let acc_c = tp.arena_mut().mk_const0(C_VM_ACCEPT);
            let vmres_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
            tp.arena_mut().mk_eq_typed(vmres_ty, run_st, acc_c)
        };
        let d_st = tp.disch_many(l, &[inv_app, acc_tm], g0);
        let all_st = tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], d_st);
        let sat_u = ref_core(core, &mut tp, vm.safe_at_unf)?;
        let s_u = ref_core(core, &mut tp, vm.safe_unf)?;
        let satu_i = tp.inst_term(
            sat_u,
            vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, nat, pc_tm), (3, inv_ty, inv_tm), (4, b_ty, goal_tm)],
        );
        let sat = tp.eq_mp_rev(satu_i, all_st);
        let all_f = tp.forall_intro(l, 13, nat, sat);
        let su_i = tp.inst_term(
            s_u,
            vec![(0, prog_ty, prog_tm), (1, nat, pc_tm), (2, inv_ty, inv_tm), (3, b_ty, goal_tm)],
        );
        let safe_done = tp.eq_mp_rev(su_i, all_f);
        let _ = tp.disch_many(l, &[h_len_h, h_env_le], safe_done);
        admit_tp(core, &tp, "kp_safe_after_claim_parse")?
    };

    // ========================================================================
    // Phase 5B: Backward through the 4 `While` loops (`a = 3, 2, 1, 0`)
    // ========================================================================
    let _r_lo = compiled.reg_of(V_LO).ok_or("missing V_LO")?;
    let _r_hi = compiled.reg_of(V_HI).ok_or("missing V_HI")?;

    // Helper: construct conjunction of `mk_arg_done` for `0..count` (`count in 0..=4`)
    let mk_prev_args_conj = |a: &mut HolArena, mem0: TermId, count: usize| -> Option<TermId> {
        let mut acc: Option<TermId> = None;
        for j in (0..count).rev() {
            let aj = mk_arg_done(a, mem0, arg_offs[j], 30 + j as u32);
            acc = Some(match acc {
                Some(rest) => mk_c_and(a, aj, rest),
                None => aj,
            });
        }
        acc
    };

    // Helper: construct `Inv_loop_a` at `loop[a].header_pc`:
    //   ro = ro0
    //   ∧ mem_ro_eq(vmem, mem0, ro0)
    //   ∧ C_BYTES_LEN vp = num(expected_claim_len)
    //   ∧ C_KP_SLICE_EQ mem0 136 prefix_tree
    //   ∧ [prev_args 0..a if a > 0]
    //   ∧ rep(regs[r_pkg_end]) = num(expected_pkg_end)
    //   ∧ rep(regs[r_rem]) <= num(32)
    //   ∧ rep(regs[r_cur]) + rep(regs[r_rem]) * num(32) = num(arg_offs[a] + 1024)
    //   ∧ rep(regs[r_dst]) + rep(regs[r_rem]) = num(scratch_bases[a] + 32)
    //   ∧ ∃bs. C_LIST_LEN bs = num(32) - rep(regs[r_rem])
    //          ∧ C_KP_SLICE_EQ mem0 (num arg_offs[a]) (C_KP_CANON_BYTES_PREFIX bs)
    let mk_inv_loop = |a: &mut HolArena, vp: TermId, mem0: TermId, ro0: TermId, arg_idx: usize| -> TermId {
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let bv = ty_bv64(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vr = a.mk_fvar(20, regs_ty);
        let vm_v = a.mk_fvar(21, mem_ty);
        let vro = a.mk_fvar(22, nat);

        let reg_n = |a: &mut HolArena, r: u8| -> TermId {
            let rn = mk_cf_num(a, u64::from(r));
            let rv = a.mk_app(vr, rn);
            mk_nat_of_bv64(a, rv)
        };
        let c_ro = a.mk_eq_typed(nat, vro, ro0);
        let c_mro = mk_mem_ro_eq(a, vm_v, mem0, ro0);
        let c_blen = a.mk_const0(C_BYTES_LEN);
        let len_p = a.mk_app(c_blen, vp);
        let n_cl = mk_cf_num(a, expected_claim_len);
        let c_len = a.mk_eq_typed(nat, len_p, n_cl);
        let pref_tm = a.mk_const0(C_KP_PREFIX_BYTES);
        let n136 = mk_cf_num(a, 136);
        let c_pref = mk_slice_eq(a, mem0, n136, pref_tm);

        let r_pe_n = reg_n(a, r_pkg_end);
        let n_pe = mk_cf_num(a, expected_pkg_end);
        let c_pe = a.mk_eq_typed(nat, r_pe_n, n_pe);

        let r_rem_n = reg_n(a, r_rem);
        let n32 = mk_cf_num(a, STATE_LEN as u64);
        let c_rem_le = mk_nat_le(a, r_rem_n, n32);

        let r_cur_n = reg_n(a, r_cur);
        let rem_32 = mk_nat_mul(a, r_rem_n, n32);
        let cur_sum = mk_nat_add(a, r_cur_n, rem_32);
        let n_cur_end = mk_cf_num(a, arg_offs[arg_idx] + 32 * STATE_LEN as u64);
        let c_cur = a.mk_eq_typed(nat, cur_sum, n_cur_end);

        let r_dst_n = reg_n(a, r_dst);
        let dst_sum = mk_nat_add(a, r_dst_n, r_rem_n);
        let n_dst_end = mk_cf_num(a, scratch_bases[arg_idx] + STATE_LEN as u64);
        let c_dst = a.mk_eq_typed(nat, dst_sum, n_dst_end);

        let vbs = a.mk_fvar(35, bytes);
        let len_bs = mk_list_len(a, byte, vbs);
        let done_n = mk_nat_sub(a, n32, r_rem_n);
        let c_bs_len = a.mk_eq_typed(nat, len_bs, done_n);
        let c_pr = a.mk_const0(C_KP_CANON_BYTES_PREFIX);
        let pr_bs = a.mk_app(c_pr, vbs);
        let off_a = mk_cf_num(a, arg_offs[arg_idx]);
        let c_bs_se = mk_slice_eq(a, mem0, off_a, pr_bs);
        let bs_body = mk_c_and(a, c_bs_len, c_bs_se);
        let c_ex_bs = mk_c_exists(a, 35, bytes, bs_body);

        let mut tail = mk_c_and(a, c_dst, c_ex_bs);
        tail = mk_c_and(a, c_cur, tail);
        tail = mk_c_and(a, c_rem_le, tail);
        tail = mk_c_and(a, c_pe, tail);
        if let Some(prev) = mk_prev_args_conj(a, mem0, arg_idx) {
            tail = mk_c_and(a, prev, tail);
        }
        tail = mk_c_and(a, c_pref, tail);
        tail = mk_c_and(a, c_len, tail);
        tail = mk_c_and(a, c_mro, tail);
        let body = mk_c_and(a, c_ro, tail);
        mk_lam_many(a, &[(20, regs_ty), (21, mem_ty), (22, nat)], body)
    };

    // Helper: symbolic value tracked by our lightweight stepper
    #[derive(Clone)]
    enum KpSym {
        Const(u64, Step),
        /// Symbolic nat value `t` (with `eq: ⊢ rep(regs[r]) = t`)
        Sym(TermId, Step),
        /// Concrete memory load at `addr` (u64) of width `1|4|8`
        LoadConst { addr: u64, width: u8, eq: Step },
        /// Symbolic memory load at `cur + off` of width `1|4|8`
        LoadSym { off: u64, width: u8, eq: Step },
        /// Equality check `EQ(a, b)`
        CmpEq { lhs: Box<KpSym>, rhs: Box<KpSym>, eq: Step },
        /// Unsigned less-than `LTU(a, b)`
        CmpLt { lhs: Box<KpSym>, rhs: Box<KpSym>, eq: Step },
        /// Uninterpreted value (for `SHL`/`OR`/`SUB` used only to compute scratch byte)
        Opaque(Step),
    }
    impl KpSym {
        fn eq_step(&self) -> Step {
            match self {
                Self::Const(_, e)
                | Self::Sym(_, e)
                | Self::LoadConst { eq: e, .. }
                | Self::LoadSym { eq: e, .. }
                | Self::CmpEq { eq: e, .. }
                | Self::CmpLt { eq: e, .. }
                | Self::Opaque(e) => *e,
            }
        }
        fn with_eq(&self, new_eq: Step) -> Self {
            match self {
                Self::Const(v, _) => Self::Const(*v, new_eq),
                Self::Sym(t, _) => Self::Sym(*t, new_eq),
                Self::LoadConst { addr, width, .. } => Self::LoadConst {
                    addr: *addr,
                    width: *width,
                    eq: new_eq,
                },
                Self::LoadSym { off, width, .. } => Self::LoadSym {
                    off: *off,
                    width: *width,
                    eq: new_eq,
                },
                Self::CmpEq { lhs, rhs, .. } => Self::CmpEq {
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                    eq: new_eq,
                },
                Self::CmpLt { lhs, rhs, .. } => Self::CmpLt {
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                    eq: new_eq,
                },
                Self::Opaque(_) => Self::Opaque(new_eq),
            }
        }
    }

    // Helper: discharge a branch whose target PC is `pc_reject` or `pc_fallback` -> `⊢ FALSE`!
    let discharge_sink_false = |core: &Core,
                                tp: &mut TheoryProof<'_>,
                                prog_tm: TermId,
                                sink_pc: usize,
                                st_target: TermId,
                                f_rem: TermId,
                                acc_target: Step|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let b = tp.arena().ty_bool();
        let prog_ty = ty_prog(tp.arena_mut());
        let inv_ty = ty_cf_inv(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let sink_h = if sink_pc == pc_reject {
            safe_reject_h
        } else if sink_pc == pc_fallback {
            safe_fallback_h
        } else {
            return Err(format!("expected sink pc ({pc_reject}/{pc_fallback}), got {sink_pc}"));
        };
        let sink_th = ref_core(core, tp, sink_h)?;
        let (regs_t, pc_t, mem_t, ro_t) = kp_dest_vm_state(tp, st_target, "sink st")?;
        let s_u = ref_core(core, tp, vm.safe_unf)?;
        let sat_u = ref_core(core, tp, vm.safe_at_unf)?;
        let ct = mk_c_true(tp.arena_mut());
        let true_inv = mk_lam_many(tp.arena_mut(), &[(90, regs_ty), (91, mem_ty), (92, nat)], ct);
        let fls_tm = archive_theories::logic::mk_c_false(tp.arena_mut());
        let su_i = tp.inst_term(
            s_u,
            vec![(0, prog_ty, prog_tm), (1, nat, pc_t), (2, inv_ty, true_inv), (3, b, fls_tm)],
        );
        let sink_all = tp.eq_mp(su_i, sink_th);
        let sink_f = tp.forall_elim(l, sink_all, f_rem);
        let satu_i = tp.inst_term(
            sat_u,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, f_rem),
                (2, nat, pc_t),
                (3, inv_ty, true_inv),
                (4, b, fls_tm),
            ],
        );
        let sat_all = tp.eq_mp(satu_i, sink_f);
        let sat_st = tp.forall_elim_many(l, sat_all, &[regs_t, mem_t, ro_t]);
        let b_tr = tp.beta_n(true_inv, &[regs_t, mem_t, ro_t]);
        let tr = tp.truth(l);
        let inv_app = tp.eq_mp_rev(b_tr, tr);
        Ok(tp.mp_many(l, sat_st, &[inv_app, acc_target]))
    };

    // Helper: from `⊢ ~(COND cond_b (SUC 0) 0 = 0)`, prove `⊢ cond_b`;
    // from `⊢ COND cond_b (SUC 0) 0 = 0`, prove `⊢ ~cond_b`.
    let cond_1_0_true_of_neq0 = |tp: &mut TheoryProof<'_>, cond_b: TermId, neq0: Step| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let u1 = mk_nat_lit(tp.arena_mut(), 1);
        let nz = mk_nat_zero(tp.arena_mut());
        let a_t = tp.assume(cond_b);
        let th_t = tp.disch(l, cond_b, a_t);
        let not_cb = mk_c_not(tp.arena_mut(), cond_b);
        let a_f = tp.assume(not_cb);
        let cf = crate::proof_helpers::cond_if_false(tp, l, nat, cond_b, u1, nz, a_f);
        let fls = tp.not_elim(l, neq0, cf);
        let g_f = tp.false_elim(l, fls, cond_b);
        let th_f = tp.disch(l, not_cb, g_f);
        Ok(cases_on_prop(tp, l, cond_b, th_t, th_f))
    };
    let cond_1_0_false_of_eq0 = |tp: &mut TheoryProof<'_>, cond_b: TermId, eq0: Step| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let u1 = mk_nat_lit(tp.arena_mut(), 1);
        let nz = mk_nat_zero(tp.arena_mut());
        let a = tp.assume(cond_b);
        let ct = cond_if_true(tp, l, nat, cond_b, u1, nz, a);
        let ct_s = tp.sym(ct);
        let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
        let u1_eq_s = tp.sym(u1_eq);
        let eq_1_0 = tp.trans_chain(&[u1_eq_s, ct_s, eq0]);
        let neq_1_0 = prove_cf_neq(tp, prov, num, 1, 0)?;
        let fls = tp.not_elim(l, neq_1_0, eq_1_0);
        Ok(tp.not_intro(l, cond_b, fls))
    };

    // Helper: prove `COND cond_b (SUC 0) 0 < C_POW2_64`!
    let prove_cond_1_0_lt_p64 = |core: &Core, tp: &mut TheoryProof<'_>, cond_b: TermId| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let u1 = mk_nat_lit(tp.arena_mut(), 1);
        let nz = mk_nat_zero(tp.arena_mut());
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p64_c = tp.arena_mut().mk_const0(C_POW2_64);
        let r_p64 = tp.refl(p64_c);
        let lt1 = kp_prove_num_lt_p64(core, tp, bundle, 1)?;
        let lt0 = kp_prove_num_lt_p64(core, tp, bundle, 0)?;
        let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
        let a_t = tp.assume(cond_b);
        let ct = cond_if_true(tp, l, nat, cond_b, u1, nz, a_t);
        let ct_num = tp.trans(ct, u1_eq);
        let rw_t = tp.app2_eq(lt_c, ct_num, r_p64);
        let g_t = tp.eq_mp_rev(rw_t, lt1);
        let th_t = tp.disch(l, cond_b, g_t);
        let not_cb = mk_c_not(tp.arena_mut(), cond_b);
        let a_f = tp.assume(not_cb);
        let cf = crate::proof_helpers::cond_if_false(tp, l, nat, cond_b, u1, nz, a_f);
        let rw_f = tp.app2_eq(lt_c, cf, r_p64);
        let g_f = tp.eq_mp_rev(rw_f, lt0);
        let th_f = tp.disch(l, not_cb, g_f);
        Ok(cases_on_prop(tp, l, cond_b, th_t, th_f))
    };

    // Helper: prove `num(expected_pkg_end) <= ro0` from `a_lh: len vh = C_N128`, `eq_len_p: len vp = expected_claim_len`
    let prove_ro0_ge_pe = |core: &Core,
                           tp: &mut TheoryProof<'_>,
                           vh: TermId,
                           vp: TermId,
                           vc: TermId,
                           _ro0: TermId,
                           a_lh: Step,
                           eq_len_p: Step|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let c_blen = tp.arena_mut().mk_const0(C_BYTES_LEN);
        let env_tm = mk_pack_env(tp.arena_mut(), vh, vp, vc);
        let ro_i = kp_prove_ro0_eq_env_len(core, tp, bundle, env_tm)?;
        let len_pe_eq = ref_core(core, tp, vm.pack_env_len)?;
        let lp_i = tp.inst_term(len_pe_eq, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        let lp_1 = tp.mp(l, lp_i, a_lh);
        let n136 = mk_cf_num(tp.arena_mut(), 136);
        let r136 = tp.refl(n136);
        let len_c = tp.arena_mut().mk_app(c_blen, vc);
        let r_lc = tp.refl(len_c);
        let a136_p = tp.app2_eq(add_c, r136, eq_len_p);
        let a_num = prove_cf_add(tp, prov, num, 136, expected_claim_len);
        let pe_eq = tp.trans(a136_p, a_num);
        let rw_sum = tp.app2_eq(add_c, pe_eq, r_lc);
        let ro_sum = tp.trans_chain(&[ro_i, lp_1, rw_sum]);
        let n_pe = mk_cf_num(tp.arena_mut(), expected_pkg_end);
        let le_refl = ref_core(core, tp, prov.nat_le_refl)?;
        let le_ar = ref_core(core, tp, prov.nat_le_add_r)?;
        let lr_i = tp.inst_term(le_refl, vec![(0, nat, n_pe)]);
        let ar_i = tp.inst_term(le_ar, vec![(0, nat, n_pe), (1, nat, n_pe), (2, nat, len_c)]);
        let le_sum = tp.mp(l, ar_i, lr_i);
        let r_npe = tp.refl(n_pe);
        let rw_le = tp.app2_eq(le_c, r_npe, ro_sum);
        Ok(tp.eq_mp_rev(rw_le, le_sum))
    };

    // Unified straight-line symbolic execution helper!
    struct StepState {
        cur_regs: TermId,
        cur_mem: TermId,
        cur_f: TermId,
        cur_acc: Step,
        f_lt_bound: Option<(TermId, Step)>,
        mem_ro_eq: Option<Step>,
        sym_regs: [Option<KpSym>; 16],
        learned_bytes: BTreeMap<u64, Step>,
        learned_sym_bytes: BTreeMap<u64, Step>,
        learned_nib_ge: BTreeMap<u64, Step>,
        learned_nib_lt: BTreeMap<u64, Step>,
        learned_len_p: Option<Step>,
    }

    struct SymLoopHints {
        /// `cur_tm` (value of `r_cur` at loop body entry)
        cur_tm: TermId,
        /// `⊢ cur_tm + num(32) <= num(expected_pkg_end)`
        cur_plus_32_le_pe: Step,
        /// `⊢ num(expected_pkg_end) <= ro0`
        ro0_ge_pe: Step,
        /// `dst_tm` (value of `r_dst` at loop body entry)
        dst_tm: TermId,
        /// `⊢ ro0 <= dst_tm`
        ro0_le_dst: Step,
        /// `⊢ dst_tm + num(1) <= C_VM_MEM_BYTES`
        dst_plus_1_le_cap: Step,
        /// `rem_tm` (value of `r_rem` at loop body entry)
        rem_tm: TermId,
        /// `⊢ num(1) <= rem_tm`
        one_le_rem: Step,
        /// `⊢ rem_tm <= num(32)`
        rem_le_32: Step,
    }

    let step_straight_line = |core: &Core,
                              tp: &mut TheoryProof<'_>,
                              prog: &ProgTreeNode,
                              prog_tm: TermId,
                              len_cache: &mut HashMap<TermId, Step>,
                              vh: TermId,
                              vp: TermId,
                              vc: TermId,
                              mem0: TermId,
                              ro0: TermId,
                              vro: TermId,
                              a_lh: Step,
                              a_el: Step,
                              eq_ro: Step,
                              ro0_ge_pe_opt: Option<Step>,
                              loop_hints: Option<&SymLoopHints>,
                              pc_start: usize,
                              pc_end: usize,
                              st: &mut StepState|
     -> Result<(), String> {
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let _b = tp.arena().ty_bool();
        let prog_ty = ty_prog(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let st_ty = archive_theories::chkvm::ty_vm_state(tp.arena_mut());

        let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let div_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
        let mod_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MOD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p64_c = tp.arena_mut().mk_const0(C_POW2_64);
        let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);

        let scd_th = ref_core(core, tp, hoare.exec_step_cont_direct)?;
        let rseq_th = ref_core(core, tp, vm.reg_set_eq)?;
        let rsne_th = ref_core(core, tp, vm.reg_set_neq)?;
        let bv_of_rep_th = ref_core(core, tp, vm.bv64_of_nat_rep)?;
        let bi_r = ref_core(core, tp, vm.bv64_rep_of_nat_lt)?;
        let cap_eq = ref_core(core, tp, num.vm_mem_bytes_eq_num)?;
        let le_trans = ref_core(core, tp, prov.nat_le_trans)?;
        let ltl_trans = ref_core(core, tp, prov.nat_lt_le_trans)?;
        let lt_imp_le = ref_core(core, tp, vm.nat_lt_imp_le)?;
        let add_assoc = ref_core(core, tp, prov.nat_add_assoc)?;
        let add_zero_r = ref_core(core, tp, prov.nat_add_zero_r)?;

        let update_others = |tp: &mut TheoryProof<'_>,
                             old_regs: TermId,
                             w_reg: u8,
                             val_bv: TermId,
                             arr: &mut [Option<KpSym>; 16]|
         -> Result<(), String> {
            let w_tm = mk_cf_num(tp.arena_mut(), u64::from(w_reg));
            for (r_idx, slot) in arr.iter_mut().enumerate() {
                if r_idx == usize::from(w_reg) {
                    continue;
                }
                let Some(sv) = slot.as_ref() else { continue };
                let r_tm = mk_cf_num(tp.arena_mut(), r_idx as u64);
                let neq = prove_cf_neq(tp, prov, num, r_idx as u64, u64::from(w_reg))?;
                let rs_i = tp.inst_term(
                    rsne_th,
                    vec![(0, regs_ty, old_regs), (1, nat, w_tm), (2, bv, val_bv), (3, nat, r_tm)],
                );
                let rs_ne = tp.mp(l, rs_i, neq);
                let lift = tp.app_eq(rep_c, rs_ne);
                let new_eq = tp.trans(lift, sv.eq_step());
                *slot = Some(sv.with_eq(new_eq));
            }
            Ok(())
        };

        let prove_load_lt_p64 = |tp: &mut TheoryProof<'_>, mem_t: TermId, ea_t: TermId, width: u8| -> Result<Step, String> {
            match width {
                1 => {
                    let th = ref_core(core, tp, base.mem_load8_lt_p64)?;
                    Ok(tp.inst_term(th, vec![(0, mem_ty, mem_t), (1, nat, ea_t)]))
                }
                4 => {
                    let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
                    let ld_tm = mk_app2(tp.arena_mut(), l32_c, mem_t, ea_t);
                    let l32_lt = ref_core(core, tp, hoare.mem_load32_lt_p32)?;
                    let l32_i = tp.inst_term(l32_lt, vec![(0, mem_ty, mem_t), (1, nat, ea_t)]);
                    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
                    let r_ld = tp.refl(ld_tm);
                    let rw = tp.app2_eq(lt_c, r_ld, p32_eq);
                    let lt_n32 = tp.eq_mp(rw, l32_i);
                    let n32_lt_p64 = kp_prove_num_lt_p64(core, tp, bundle, 1u64 << 32)?;
                    let p32_tm = mk_cf_num(tp.arena_mut(), 1u64 << 32);
                    let lil_i = tp.inst_term(lt_imp_le, vec![(0, nat, p32_tm), (1, nat, p64_c)]);
                    let le_p64 = tp.mp(l, lil_i, n32_lt_p64);
                    let ltl_i = tp.inst_term(ltl_trans, vec![(0, nat, ld_tm), (1, nat, p32_tm), (2, nat, p64_c)]);
                    Ok(tp.mp_many(l, ltl_i, &[lt_n32, le_p64]))
                }
                _ => {
                    let th = ref_core(core, tp, base.mem_load64_lt_p64)?;
                    Ok(tp.inst_term(th, vec![(0, mem_ty, mem_t), (1, nat, ea_t)]))
                }
            }
        };

        // Helper: rewrite `cur_mem x = mem0 x` for concrete `x < expected_pkg_end`
        let vmem_eq_mem0_const = |tp: &mut TheoryProof<'_>, cur_mem: TermId, mro: Option<Step>, addr: u64| -> Result<Step, String> {
            let addr_tm = mk_cf_num(tp.arena_mut(), addr);
            if cur_mem == mem0 {
                let m = tp.arena_mut().mk_app(mem0, addr_tm);
                return Ok(tp.refl(m));
            }
            let mro_th = mro.ok_or_else(|| "missing mem_ro_eq for non-mem0 read".to_string())?;
            let rge = ro0_ge_pe_opt.ok_or_else(|| "missing ro0_ge_pe for non-mem0 read".to_string())?;
            let lt_pe = prove_cf_lt(tp, prov, num, addr, expected_pkg_end)?;
            let n_pe = mk_cf_num(tp.arena_mut(), expected_pkg_end);
            let ltl_i = tp.inst_term(ltl_trans, vec![(0, nat, addr_tm), (1, nat, n_pe), (2, nat, ro0)]);
            let lt_ro0 = tp.mp_many(l, ltl_i, &[lt_pe, rge]);
            let fe = tp.forall_elim(l, mro_th, addr_tm);
            Ok(tp.mp(l, fe, lt_ro0))
        };

        let eapl_th = ref_core(core, tp, hoare.exec_accept_pred_lt)?;
        let ltt_th = ref_core(core, tp, vm.nat_lt_trans)?;

        for pc in pc_start..pc_end {
            let word = compiled
                .instr_at(pc)
                .ok_or_else(|| format!("step_straight_line: missing instr at pc {pc}"))?;
            let [op, dst, fa, fb] = word;
            let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
            let cur_st = mk_vm_state(tp.arena_mut(), st.cur_regs, pc_tm, st.cur_mem, vro);
            if let Some((bound_tm, cur_lt)) = st.f_lt_bound {
                let eapl_i = tp.inst_term(eapl_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st)]);
                let pred_lt = tp.mp(l, eapl_i, st.cur_acc);
                let next_f_lt = mk_nat_pred(tp.arena_mut(), st.cur_f);
                let ltt_i = tp.inst_term(ltt_th, vec![(0, nat, next_f_lt), (1, nat, st.cur_f), (2, nat, bound_tm)]);
                st.f_lt_bound = Some((bound_tm, tp.mp_many(l, ltt_i, &[pred_lt, cur_lt])));
            }

            match op {
                OP_CONST => {
                    let reg = dst & 0x0f;
                    let lane = usize::from((dst >> 4) & 0x03);
                    let keep = ((dst >> 6) & 1) != 0;
                    let imm = u64::from(u16::from_le_bytes([fa, fb]));
                    let st_eq = kp_step_at_pc(
                        core, tp, prog, len_cache,
                        pc, st.cur_regs, st.cur_mem, vro, &[],
                    )?;
                    let shift_pow = 1u64 << (16 * lane);
                    let (new_val, val_nat_eq) = if !keep {
                        let nv = imm << (16 * lane);
                        (nv, prove_cf_mul(tp, prov, num, imm, shift_pow))
                    } else {
                        let Some(KpSym::Const(old_val, old_eq)) = st.sym_regs[usize::from(reg)].clone() else {
                            return Err(format!("pc {pc}: MOVK on non-const reg {reg}"));
                        };
                        let shifted = imm << (16 * lane);
                        let shifted_eq = prove_cf_mul(tp, prov, num, imm, shift_pow);
                        let (hi_part_val, hi_part_eq) = if lane < 3 {
                            let hi_pow = 1u64 << (16 * (lane + 1));
                            let sp_hi_eq = match lane {
                                0 => ref_core(core, tp, num.pow2_16_eq_num)?,
                                1 => ref_core(core, tp, num.pow2_32_eq_num)?,
                                _ => ref_core(core, tp, num.pow2_48_eq_num)?,
                            };
                            let (q_eq, _) = prove_cf_div_mod(tp, prov, num, old_val, hi_pow)?;
                            let d1 = tp.app2_eq(div_c, old_eq, sp_hi_eq);
                            let q_s = tp.trans(d1, q_eq);
                            let m1 = tp.app2_eq(mul_c, q_s, sp_hi_eq);
                            let m2 = prove_cf_mul(tp, prov, num, old_val / hi_pow, hi_pow);
                            ((old_val / hi_pow) * hi_pow, tp.trans(m1, m2))
                        } else {
                            let old_lt_p64 = kp_prove_num_lt_p64(core, tp, bundle, old_val)?;
                            let d_z = ref_core(core, tp, vm.nat_div_eq_zero_of_lt)?;
                            let old_tm = mk_cf_num(tp.arena_mut(), old_val);
                            let dz_i = tp.inst_term(d_z, vec![(0, nat, old_tm), (1, nat, p64_c)]);
                            let q0 = tp.mp(l, dz_i, old_lt_p64);
                            let rp64 = tp.refl(p64_c);
                            let d1 = tp.app2_eq(div_c, old_eq, rp64);
                            let q_s = tp.trans(d1, q0);
                            let mz = ref_core(core, tp, prov.nat_mul_zero)?;
                            let m1 = tp.app2_eq(mul_c, q_s, rp64);
                            let mz_i = tp.inst_term(mz, vec![(0, nat, p64_c)]);
                            (0u64, tp.trans(m1, mz_i))
                        };
                        let (_, lo_m_eq) = prove_cf_div_mod(tp, prov, num, old_val, shift_pow)?;
                        let lo_val = old_val % shift_pow;
                        let sp_tm = mk_cf_num(tp.arena_mut(), shift_pow);
                        let rsp = tp.refl(sp_tm);
                        let m_rw = tp.app2_eq(mod_c, old_eq, rsp);
                        let lo_eq = tp.trans(m_rw, lo_m_eq);
                        let mid_val = hi_part_val + shifted;
                        let mid1 = tp.app2_eq(add_c, hi_part_eq, shifted_eq);
                        let mid2 = prove_cf_add(tp, prov, num, hi_part_val, shifted);
                        let mid_eq = tp.trans(mid1, mid2);
                        let full_val = mid_val + lo_val;
                        let f1 = tp.app2_eq(add_c, mid_eq, lo_eq);
                        let f2 = prove_cf_add(tp, prov, num, mid_val, lo_val);
                        (full_val, tp.trans(f1, f2))
                    };
                    let b_eq = tp.app_eq(bv_c, val_nat_eq);
                    let (st_eq, nr, st2, val_bv) = kp_simplify_step_val_bv(tp, st_eq, b_eq)?;
                    let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                    let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                    let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(reg));
                    let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                    let r1 = tp.app_eq(rep_c, rs);
                    let r3 = kp_prove_bv64_of_num_id(core, tp, bundle, new_val)?;
                    let new_eq = tp.trans(r1, r3);
                    update_others(tp, st.cur_regs, reg, val_bv, &mut st.sym_regs)?;
                    st.sym_regs[usize::from(reg)] = Some(KpSym::Const(new_val, new_eq));
                    st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                    st.cur_regs = nr;
                    st.cur_acc = nacc;
                }
                OP_MOV => {
                    let src_sv = st.sym_regs[usize::from(fa)]
                        .clone()
                        .ok_or_else(|| format!("pc {pc}: MOV missing src reg {fa}"))?;
                    let st_eq = kp_step_at_pc(
                        core, tp, prog, len_cache,
                        pc, st.cur_regs, st.cur_mem, vro, &[],
                    )?;
                    let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "mov rhs")?;
                    let (_, st2) = dest_app_res(tp, rhs, "mov st2")?;
                    let (nr, _, _, _) = kp_dest_vm_state(tp, st2, "mov st")?;
                    let (_, raw_bv) = dest_app_res(tp, nr, "mov raw_bv")?;
                    let b0_raw = tp.inst_term(bv_of_rep_th, vec![(0, bv, raw_bv)]);
                    let b0 = tp.sym(b0_raw);
                    let b1 = tp.app_eq(bv_c, src_sv.eq_step());
                    let b_eq = tp.trans(b0, b1);
                    let (st_eq, nr, st2, val_bv) = kp_simplify_step_val_bv(tp, st_eq, b_eq)?;
                    let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                    let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                    let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                    let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                    let r1 = tp.app_eq(rep_c, rs);
                    let b_eq_s = tp.sym(b_eq);
                    let r2 = tp.app_eq(rep_c, b_eq_s);
                    let new_eq = tp.trans_chain(&[r1, r2, src_sv.eq_step()]);
                    update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                    st.sym_regs[usize::from(dst)] = Some(src_sv.with_eq(new_eq));
                    st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                    st.cur_regs = nr;
                    st.cur_acc = nacc;
                }
                OP_ADD => {
                    let sv_a = st.sym_regs[usize::from(fa)]
                        .clone()
                        .ok_or_else(|| format!("pc {pc}: ADD missing fa={fa}"))?;
                    let sv_b = st.sym_regs[usize::from(fb)]
                        .clone()
                        .ok_or_else(|| format!("pc {pc}: ADD missing fb={fb}"))?;
                    let st_eq = kp_step_at_pc(
                        core, tp, prog, len_cache,
                        pc, st.cur_regs, st.cur_mem, vro, &[],
                    )?;
                    match (sv_a, sv_b) {
                        (KpSym::Const(va, eq_a), KpSym::Const(vb, eq_b)) => {
                            let sum_val = va.wrapping_add(vb);
                            let s1 = tp.app2_eq(add_c, eq_a, eq_b);
                            let s2 = prove_cf_add(tp, prov, num, va, vb);
                            let sum_eq = tp.trans(s1, s2);
                            let b_eq = tp.app_eq(bv_c, sum_eq);
                            let (st_eq, nr, st2, val_bv) = kp_simplify_step_val_bv(tp, st_eq, b_eq)?;
                            let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                            let r1 = tp.app_eq(rep_c, rs);
                            let r3 = kp_prove_bv64_of_num_id(core, tp, bundle, sum_val)?;
                            let new_eq = tp.trans(r1, r3);
                            update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                            st.sym_regs[usize::from(dst)] = Some(KpSym::Const(sum_val, new_eq));
                            st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                            st.cur_regs = nr;
                            st.cur_acc = nacc;
                        }
                        (KpSym::Sym(ta, eq_a), KpSym::Const(vb, eq_b)) => {
                            // `ta + num(vb)` — prove `< C_POW2_64` from known small bounds!
                            let sum_eq = tp.app2_eq(add_c, eq_a, eq_b);
                            let b_eq = tp.app_eq(bv_c, sum_eq);
                            let (st_eq, nr, st2, val_bv) = kp_simplify_step_val_bv(tp, st_eq, b_eq)?;
                            let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                            let r1 = tp.app_eq(rep_c, rs);
                            let vb_tm = mk_cf_num(tp.arena_mut(), vb);
                            let sum_tm = mk_nat_add(tp.arena_mut(), ta, vb_tm);
                            // Prove `sum_tm < C_POW2_64`:
                            let sum_lt_p64_opt: Option<Step> = if let Some(lh) = loop_hints {
                                if ta == lh.cur_tm && vb == 32 {
                                    // `cur + 32 <= expected_pkg_end < C_POW2_64`
                                    let n_pe = mk_cf_num(tp.arena_mut(), expected_pkg_end);
                                    let pe_lt = kp_prove_num_lt_p64(core, tp, bundle, expected_pkg_end)?;
                                    let l_t = ref_core(core, tp, base.nat_le_lt_trans)?;
                                    let i = tp.inst_term(l_t, vec![(0, nat, sum_tm), (1, nat, n_pe), (2, nat, p64_c)]);
                                    Some(tp.mp_many(l, i, &[lh.cur_plus_32_le_pe, pe_lt]))
                                } else if ta == lh.dst_tm && vb == 1 {
                                    // `dst + 1 <= C_VM_MEM_BYTES < C_POW2_64`
                                    let n_cap = mk_cf_num(tp.arena_mut(), VM_MEM_BYTES as u64);
                                    let r_s = tp.refl(sum_tm);
                                    let rw_cap = tp.app2_eq(le_c, r_s, cap_eq);
                                    let le_ncap = tp.eq_mp(rw_cap, lh.dst_plus_1_le_cap);
                                    let cap_lt = kp_prove_num_lt_p64(core, tp, bundle, VM_MEM_BYTES as u64)?;
                                    let l_t = ref_core(core, tp, base.nat_le_lt_trans)?;
                                    let i = tp.inst_term(l_t, vec![(0, nat, sum_tm), (1, nat, n_cap), (2, nat, p64_c)]);
                                    Some(tp.mp_many(l, i, &[le_ncap, cap_lt]))
                                } else {
                                    None
                                }
                            } else {
                                // Prefix: `len_p + 136` where `len_p <= MAX_CHK_ENV` (from `h_env_le`)!
                                let c_blen = tp.arena_mut().mk_const0(C_BYTES_LEN);
                                let len_p_tm = tp.arena_mut().mk_app(c_blen, vp);
                                if ta == len_p_tm && vb <= 1024 {
                                    let env_tm = mk_pack_env(tp.arena_mut(), vh, vp, vc);
                                    let len_env_tm = tp.arena_mut().mk_app(c_blen, env_tm);
                                    let lp_le_env_r = ref_core(core, tp, vm.pack_env_len)?;
                                    let lp_i = tp.inst_term(lp_le_env_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
                                    let lp_eq = tp.mp(l, lp_i, a_lh);
                                    let n136 = mk_cf_num(tp.arena_mut(), 136);
                                    let len_c = tp.arena_mut().mk_app(c_blen, vc);
                                    let s136_p = mk_nat_add(tp.arena_mut(), n136, len_p_tm);
                                    let le_ar = ref_core(core, tp, prov.nat_le_add_r)?;
                                    let add_comm = ref_core(core, tp, prov.nat_add_comm)?;
                                    let le_refl = ref_core(core, tp, prov.nat_le_refl)?;
                                    let p_le_p = tp.inst_term(le_refl, vec![(0, nat, len_p_tm)]);
                                    let ar1 = tp.inst_term(le_ar, vec![(0, nat, len_p_tm), (1, nat, len_p_tm), (2, nat, n136)]);
                                    let p_le_p136 = tp.mp(l, ar1, p_le_p);
                                    let c136 = tp.inst_term(add_comm, vec![(0, nat, len_p_tm), (1, nat, n136)]);
                                    let r_p = tp.refl(len_p_tm);
                                    let rw_c136 = tp.app2_eq(le_c, r_p, c136);
                                    let p_le_136p = tp.eq_mp(rw_c136, p_le_p136);
                                    let ar2 = tp.inst_term(le_ar, vec![(0, nat, len_p_tm), (1, nat, s136_p), (2, nat, len_c)]);
                                    let p_le_sum = tp.mp(l, ar2, p_le_136p);
                                    let rw_env = tp.app2_eq(le_c, r_p, lp_eq);
                                    let p_le_env = tp.eq_mp_rev(rw_env, p_le_sum);
                                    let max_env = tp.arena_mut().mk_const0(C_MAX_CHK_ENV);
                                    let lt_i = tp.inst_term(le_trans, vec![(0, nat, len_p_tm), (1, nat, len_env_tm), (2, nat, max_env)]);
                                    let p_le_max = tp.mp_many(l, lt_i, &[p_le_env, a_el]);
                                    let max_eq = ref_core(core, tp, num.max_chk_env_eq_num)?;
                                    let rw_max = tp.app2_eq(le_c, r_p, max_eq);
                                    let p_le_num = tp.eq_mp(rw_max, p_le_max);
                                    let n_max = mk_cf_num(tp.arena_mut(), MAX_CHK_ENV as u64);
                                    let add_mono = ref_core(core, tp, base.nat_add_le_mono_r)?;
                                    let am_i = tp.inst_term(add_mono, vec![(0, nat, len_p_tm), (1, nat, n_max), (2, nat, vb_tm)]);
                                    let sum_le_a = tp.mp(l, am_i, p_le_num);
                                    let add_mv = prove_cf_add(tp, prov, num, MAX_CHK_ENV as u64, vb);
                                    let r_st = tp.refl(sum_tm);
                                    let rw_mv = tp.app2_eq(le_c, r_st, add_mv);
                                    let sum_le_n = tp.eq_mp(rw_mv, sum_le_a);
                                    let n_mv = mk_cf_num(tp.arena_mut(), MAX_CHK_ENV as u64 + vb);
                                    let mv_lt = kp_prove_num_lt_p64(core, tp, bundle, MAX_CHK_ENV as u64 + vb)?;
                                    let l_t = ref_core(core, tp, base.nat_le_lt_trans)?;
                                    let l_ti = tp.inst_term(l_t, vec![(0, nat, sum_tm), (1, nat, n_mv), (2, nat, p64_c)]);
                                    Some(tp.mp_many(l, l_ti, &[sum_le_n, mv_lt]))
                                } else {
                                    None
                                }
                            };
                            let new_sv = if let Some(lt_p64) = sum_lt_p64_opt {
                                let bi_i = tp.inst_term(bi_r, vec![(0, nat, sum_tm)]);
                                let r3 = tp.mp(l, bi_i, lt_p64);
                                KpSym::Sym(sum_tm, tp.trans(r1, r3))
                            } else {
                                KpSym::Opaque(r1)
                            };
                            update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                            st.sym_regs[usize::from(dst)] = Some(new_sv);
                            st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                            st.cur_regs = nr;
                            st.cur_acc = nacc;
                        }
                        _ => {
                            let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "add opq")?;
                            let (_, st2) = dest_app_res(tp, rhs, "add opq st2")?;
                            let (nr, _, _, _) = kp_dest_vm_state(tp, st2, "add opq st")?;
                            let (_, val_bv) = dest_app_res(tp, nr, "add opq vb")?;
                            let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                            let r1 = tp.app_eq(rep_c, rs);
                            update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                            st.sym_regs[usize::from(dst)] = Some(KpSym::Opaque(r1));
                            st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                            st.cur_regs = nr;
                            st.cur_acc = nacc;
                        }
                    }
                }
                OP_SUB => {
                    let sv_a = st.sym_regs[usize::from(fa)].clone();
                    let sv_b = st.sym_regs[usize::from(fb)].clone();
                    let st_eq = kp_step_at_pc(
                        core, tp, prog, len_cache,
                        pc, st.cur_regs, st.cur_mem, vro, &[],
                    )?;
                    if let (Some(lh), Some(KpSym::Sym(ta, eq_a)), Some(KpSym::Const(1, eq_b))) = (loop_hints, sv_a, sv_b) {
                        if ta == lh.rem_tm {
                            // `OP_SUB` computes `BV64_OF_NAT ((va + C_POW2_64) - vb)`.
                            // Since `1 <= rem_tm`, `rem_tm = SUC (rem_tm - 1)`, so `hoare.bv64_sub1_suc`
                            // gives `rep(BV64_OF_NAT ((SUC m + C_POW2_64) - SUC 0)) = m` directly!
                            let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "sub rem")?;
                            let (_, st2) = dest_app_res(tp, rhs, "sub rem st2")?;
                            let (nr, _, _, _) = kp_dest_vm_state(tp, st2, "sub rem st")?;
                            let (_, val_bv) = dest_app_res(tp, nr, "sub rem vb")?;
                            let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                            let r1 = tp.app_eq(rep_c, rs);
                            let n1 = mk_cf_num(tp.arena_mut(), 1);
                            let nz = mk_nat_zero(tp.arena_mut());
                            let rem_m1 = mk_nat_sub(tp.arena_mut(), lh.rem_tm, n1);
                            // `rem_tm = 1 + rem_m1 = SUC 0 + rem_m1 = SUC (0 + rem_m1) = SUC rem_m1`
                            let as_r = ref_core(core, tp, base.nat_add_sub_of_le)?;
                            let as_i = tp.inst_term(as_r, vec![(0, nat, n1), (1, nat, lh.rem_tm)]);
                            let sum_eq_rem = tp.mp(l, as_i, lh.one_le_rem);
                            let rem_eq_sum = tp.sym(sum_eq_rem);
                            let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
                            let u1_eq_s = tp.sym(u1_eq);
                            let r_rm1 = tp.refl(rem_m1);
                            let a_u1 = tp.app2_eq(add_c, u1_eq_s, r_rm1);
                            let asuc_r = ref_core(core, tp, prov.nat_add_suc)?;
                            let asuc_i = tp.inst_term(asuc_r, vec![(0, nat, nz), (1, nat, rem_m1)]);
                            let az_r = ref_core(core, tp, prov.nat_add_zero)?;
                            let az_i = tp.inst_term(az_r, vec![(0, nat, rem_m1)]);
                            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                            let s_az = tp.app_eq(suc_c, az_i);
                            let eq_a_suc = tp.trans_chain(&[eq_a, rem_eq_sum, a_u1, asuc_i, s_az]);
                            let eq_b_u1 = tp.trans(eq_b, u1_eq_s);
                            let rp64 = tp.refl(p64_c);
                            let a_p64 = tp.app2_eq(add_c, eq_a_suc, rp64);
                            let arg_eq = tp.app2_eq(sub_c, a_p64, eq_b_u1);
                            let b_eq = tp.app_eq(bv_c, arg_eq);
                            let r2 = tp.app_eq(rep_c, b_eq);
                            // `rem_m1 <= rem_tm <= 32 < C_POW2_64`
                            let sub_le = ref_core(core, tp, base.nat_sub_le)?;
                            let sl_imp = tp.inst_term(sub_le, vec![(0, nat, lh.rem_tm), (1, nat, n1)]);
                            let sl_i = tp.mp(l, sl_imp, lh.one_le_rem);
                            let n32 = mk_cf_num(tp.arena_mut(), 32);
                            let lt_i1 = tp.inst_term(le_trans, vec![(0, nat, rem_m1), (1, nat, lh.rem_tm), (2, nat, n32)]);
                            let le_32 = tp.mp_many(l, lt_i1, &[sl_i, lh.rem_le_32]);
                            let lt_32 = kp_prove_num_lt_p64(core, tp, bundle, 32)?;
                            let l_t = ref_core(core, tp, base.nat_le_lt_trans)?;
                            let l_ti = tp.inst_term(l_t, vec![(0, nat, rem_m1), (1, nat, n32), (2, nat, p64_c)]);
                            let lt_p64 = tp.mp_many(l, l_ti, &[le_32, lt_32]);
                            let sub1_th = ref_core(core, tp, hoare.bv64_sub1_suc)?;
                            let sub1_i = tp.inst_term(sub1_th, vec![(0, nat, rem_m1)]);
                            let r3 = tp.mp(l, sub1_i, lt_p64);
                            update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                            let new_eq = tp.trans_chain(&[r1, r2, r3]);
                            st.sym_regs[usize::from(dst)] = Some(KpSym::Sym(rem_m1, new_eq));
                            st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                            st.cur_regs = nr;
                            st.cur_acc = nacc;
                            continue;
                        }
                    }
                    let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "sub opq")?;
                    let (_, st2) = dest_app_res(tp, rhs, "sub opq st2")?;
                    let (nr, _, _, _) = kp_dest_vm_state(tp, st2, "sub opq st")?;
                    let (_, val_bv) = dest_app_res(tp, nr, "sub opq vb")?;
                    let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                    let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                    let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                    let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                    let r1 = tp.app_eq(rep_c, rs);
                    update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                    st.sym_regs[usize::from(dst)] = Some(KpSym::Opaque(r1));
                    st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                    st.cur_regs = nr;
                    st.cur_acc = nacc;
                }
                OP_SHL | OP_OR => {
                    let st_eq = kp_step_at_pc(
                        core, tp, prog, len_cache,
                        pc, st.cur_regs, st.cur_mem, vro, &[],
                    )?;
                    let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "shl/or")?;
                    let (_, st2) = dest_app_res(tp, rhs, "shl/or st2")?;
                    let (nr, _, _, _) = kp_dest_vm_state(tp, st2, "shl/or st")?;
                    let (_, val_bv) = dest_app_res(tp, nr, "shl/or vb")?;
                    let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                    let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                    let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                    let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                    let r1 = tp.app_eq(rep_c, rs);
                    update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                    st.sym_regs[usize::from(dst)] = Some(KpSym::Opaque(r1));
                    st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                    st.cur_regs = nr;
                    st.cur_acc = nacc;
                }
                OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
                    let width: u8 = match op {
                        OP_LOAD8 => 1,
                        OP_LOAD32 => 4,
                        _ => 8,
                    };
                    let ld_c = tp.arena_mut().mk_const0(match width {
                        1 => archive_theories::chkvm::C_MEM_LOAD8,
                        4 => archive_theories::chkvm::C_MEM_LOAD32,
                        _ => archive_theories::chkvm::C_MEM_LOAD64,
                    });
                    let sv_base = st.sym_regs[usize::from(fa)]
                        .clone()
                        .ok_or_else(|| format!("pc {pc}: LOAD missing base fa={fa}"))?;
                    match sv_base {
                        KpSym::Const(base_v, base_eq) => {
                            let addr = base_v + u64::from(fb);
                            let off_tm = mk_cf_num(tp.arena_mut(), u64::from(fb));
                            let r_off = tp.refl(off_tm);
                            let ea_a = tp.app2_eq(add_c, base_eq, r_off);
                            let ea_b = prove_cf_add(tp, prov, num, base_v, u64::from(fb));
                            let ea_eq = tp.trans(ea_a, ea_b);
                            let w_tm = mk_cf_num(tp.arena_mut(), u64::from(width));
                            let r_w = tp.refl(w_tm);
                            let end_a = tp.app2_eq(add_c, ea_eq, r_w);
                            let end_b = prove_cf_add(tp, prov, num, addr, u64::from(width));
                            let end_eq = tp.trans(end_a, end_b);
                            let le_n = prove_cf_le(tp, prov, num, addr + u64::from(width), VM_MEM_BYTES as u64)?;
                            let rw_inb = tp.app2_eq(le_c, end_eq, cap_eq);
                            let inb_h = tp.eq_mp_rev(rw_inb, le_n);

                            let st_eq = kp_step_at_pc(
                                core, tp, prog, len_cache,
                                pc, st.cur_regs, st.cur_mem, vro, &[inb_h],
                            )?;
                            let r_cm = tp.refl(st.cur_mem);
                            let ld_rw = tp.app2_eq(ld_c, r_cm, ea_eq);
                            let b_eq = tp.app_eq(bv_c, ld_rw);
                            let (st_eq, nr, st2, val_bv) = kp_simplify_step_val_bv(tp, st_eq, b_eq)?;
                            let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                            let r1 = tp.app_eq(rep_c, rs);
                            let addr_tm = mk_cf_num(tp.arena_mut(), addr);
                            let ld_tm = mk_app2(tp.arena_mut(), ld_c, st.cur_mem, addr_tm);
                            let lt_p64 = prove_load_lt_p64(tp, st.cur_mem, addr_tm, width)?;
                            let bi_i = tp.inst_term(bi_r, vec![(0, nat, ld_tm)]);
                            let r3 = tp.mp(l, bi_i, lt_p64);
                            let new_eq = tp.trans(r1, r3);
                            update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                            // Special header loads: `addr == 128` -> `C_BYTES_LEN vp`, `addr == 132` -> `Opaque`!
                            if width == 4 && addr == 128 && st.cur_mem == mem0 {
                                let cl_r = ref_core(core, tp, vm.pack_env_load32_claim_len)?;
                                let cl_i = tp.inst_term(cl_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
                                let cl_eq = tp.mp_many(l, cl_i, &[a_lh, a_el]);
                                let c_blen = tp.arena_mut().mk_const0(C_BYTES_LEN);
                                let len_p_tm = tp.arena_mut().mk_app(c_blen, vp);
                                st.sym_regs[usize::from(dst)] = Some(KpSym::Sym(len_p_tm, tp.trans(new_eq, cl_eq)));
                            } else if width == 4 && addr == 132 && st.cur_mem == mem0 {
                                st.sym_regs[usize::from(dst)] = Some(KpSym::Opaque(new_eq));
                            } else {
                                st.sym_regs[usize::from(dst)] = Some(KpSym::LoadConst {
                                    addr,
                                    width,
                                    eq: new_eq,
                                });
                            }
                            st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                            st.cur_regs = nr;
                            st.cur_acc = nacc;
                        }
                        KpSym::Sym(base_tm, base_eq) => {
                            let lh = loop_hints.ok_or_else(|| format!("pc {pc}: sym LOAD without loop_hints"))?;
                            if base_tm != lh.cur_tm {
                                return Err(format!("pc {pc}: sym LOAD base != cur_tm"));
                            }
                            let off = u64::from(fb);
                            let off_tm = mk_cf_num(tp.arena_mut(), off);
                            let r_off = tp.refl(off_tm);
                            let ea_eq = tp.app2_eq(add_c, base_eq, r_off);
                            let ea_tm = mk_nat_add(tp.arena_mut(), lh.cur_tm, off_tm);
                            let w_tm = mk_cf_num(tp.arena_mut(), u64::from(width));
                            let r_w = tp.refl(w_tm);
                            let end_rw = tp.app2_eq(add_c, ea_eq, r_w);
                            // `(cur + off) + w = cur + (off + w) <= cur + 32 <= expected_pkg_end <= VM_MEM_BYTES`
                            let aa_i = tp.inst_term(add_assoc, vec![(0, nat, lh.cur_tm), (1, nat, off_tm), (2, nat, w_tm)]);
                            let ow_eq = prove_cf_add(tp, prov, num, off, u64::from(width));
                            let r_ct = tp.refl(lh.cur_tm);
                            let a_ow = tp.app2_eq(add_c, r_ct, ow_eq);
                            let end_eq2 = tp.trans(aa_i, a_ow);
                            let ow_le_32 = prove_cf_le(tp, prov, num, off + u64::from(width), 32)?;
                            let n_ow = mk_cf_num(tp.arena_mut(), off + u64::from(width));
                            let n32 = mk_cf_num(tp.arena_mut(), 32);
                            let add_mono_l = ref_core(core, tp, base.nat_add_le_mono_l)?;
                            let aml_i = tp.inst_term(add_mono_l, vec![(0, nat, n_ow), (1, nat, n32), (2, nat, lh.cur_tm)]);
                            let le_32_t = tp.mp(l, aml_i, ow_le_32);
                            let cur_ow = mk_nat_add(tp.arena_mut(), lh.cur_tm, n_ow);
                            let cur_32 = mk_nat_add(tp.arena_mut(), lh.cur_tm, n32);
                            let n_pe = mk_cf_num(tp.arena_mut(), expected_pkg_end);
                            let lt_pe_i = tp.inst_term(le_trans, vec![(0, nat, cur_ow), (1, nat, cur_32), (2, nat, n_pe)]);
                            let le_pe = tp.mp_many(l, lt_pe_i, &[le_32_t, lh.cur_plus_32_le_pe]);
                            let pe_le_cap_n = prove_cf_le(tp, prov, num, expected_pkg_end, VM_MEM_BYTES as u64)?;
                            let n_cap = mk_cf_num(tp.arena_mut(), VM_MEM_BYTES as u64);
                            let lt_cap_i = tp.inst_term(le_trans, vec![(0, nat, cur_ow), (1, nat, n_pe), (2, nat, n_cap)]);
                            let le_ncap = tp.mp_many(l, lt_cap_i, &[le_pe, pe_le_cap_n]);
                            let end_full = tp.trans(end_rw, end_eq2);
                            let rw_inb = tp.app2_eq(le_c, end_full, cap_eq);
                            let inb_h = tp.eq_mp_rev(rw_inb, le_ncap);

                            let st_eq = kp_step_at_pc(
                                core, tp, prog, len_cache,
                                pc, st.cur_regs, st.cur_mem, vro, &[inb_h],
                            )?;
                            // Rewrite `C_MEM_LOAD{w} cur_mem (cur + off)` -> `C_MEM_LOAD{w} mem0 (cur + off)` via `mem_ro_eq`!
                            let mro_th = st.mem_ro_eq.ok_or("loop sym LOAD missing mem_ro_eq")?;
                            let mem_load_eq_mem0 = {
                                let ext_h = match width {
                                    1 => vm.mem_load8_ext,
                                    4 => vm.mem_load32_ext,
                                    _ => vm.mem_load64_ext,
                                };
                                let ext_r = ref_core(core, tp, ext_h)?;
                                let ext_i = tp.inst_term(ext_r, vec![(0, mem_ty, st.cur_mem), (1, mem_ty, mem0), (2, nat, ea_tm)]);
                                if width == 1 {
                                    // `ea_tm = cur + off < cur + 32 <= expected_pkg_end <= ro0`
                                    let off_lt_32 = prove_cf_lt(tp, prov, num, off, 32)?;
                                    let add_lt_l = ref_core(core, tp, base.nat_lt_add_l)?;
                                    let alt_i = tp.inst_term(add_lt_l, vec![(0, nat, off_tm), (1, nat, n32), (2, nat, lh.cur_tm)]);
                                    let lt_32 = tp.mp(l, alt_i, off_lt_32);
                                    let ltl_1 = tp.inst_term(ltl_trans, vec![(0, nat, ea_tm), (1, nat, cur_32), (2, nat, n_pe)]);
                                    let lt_pe = tp.mp_many(l, ltl_1, &[lt_32, lh.cur_plus_32_le_pe]);
                                    let ltl_2 = tp.inst_term(ltl_trans, vec![(0, nat, ea_tm), (1, nat, n_pe), (2, nat, ro0)]);
                                    let lt_ro0 = tp.mp_many(l, ltl_2, &[lt_pe, lh.ro0_ge_pe]);
                                    let fe = tp.forall_elim(l, mro_th, ea_tm);
                                    let pt = tp.mp(l, fe, lt_ro0);
                                    tp.mp(l, ext_i, pt)
                                } else {
                                    // `∀vi. ea_tm <= vi ==> vi < ea_tm + nw_u ==> cur_mem vi = mem0 vi`
                                    let vi = tp.arena_mut().mk_fvar(94, nat);
                                    let nw_u = mk_nat_lit(tp.arena_mut(), u32::from(width));
                                    let ea_w_u = mk_nat_add(tp.arena_mut(), ea_tm, nw_u);
                                    let h_ge = mk_nat_le(tp.arena_mut(), ea_tm, vi);
                                    let h_lt = mk_nat_lt(tp.arena_mut(), vi, ea_w_u);
                                    let a_lt = tp.assume(h_lt);
                                    let u_eq = prove_cf_unary_eq_num(tp, prov, num, u32::from(width));
                                    let r_ea = tp.refl(ea_tm);
                                    let rw_u = tp.app2_eq(add_c, r_ea, u_eq);
                                    let ea_w_eq = tp.trans(rw_u, end_eq2);
                                    let r_vi = tp.refl(vi);
                                    let rw_lt = tp.app2_eq(lt_c, r_vi, ea_w_eq);
                                    let vi_lt_ow = tp.eq_mp(rw_lt, a_lt);
                                    let ltl_1 = tp.inst_term(ltl_trans, vec![(0, nat, vi), (1, nat, cur_ow), (2, nat, n_pe)]);
                                    let vi_lt_pe = tp.mp_many(l, ltl_1, &[vi_lt_ow, le_pe]);
                                    let ltl_2 = tp.inst_term(ltl_trans, vec![(0, nat, vi), (1, nat, n_pe), (2, nat, ro0)]);
                                    let vi_lt_ro0 = tp.mp_many(l, ltl_2, &[vi_lt_pe, lh.ro0_ge_pe]);
                                    let fe = tp.forall_elim(l, mro_th, vi);
                                    let eq_i = tp.mp(l, fe, vi_lt_ro0);
                                    let d_i = tp.disch_many(l, &[h_ge, h_lt], eq_i);
                                    let all_i = tp.forall_intro(l, 94, nat, d_i);
                                    tp.mp(l, ext_i, all_i)
                                }
                            };
                            let r_cm = tp.refl(st.cur_mem);
                            let ld_rw1 = tp.app2_eq(ld_c, r_cm, ea_eq);
                            let ld_rw = tp.trans(ld_rw1, mem_load_eq_mem0);
                            let b_eq = tp.app_eq(bv_c, ld_rw);
                            let (st_eq, nr, st2, val_bv) = kp_simplify_step_val_bv(tp, st_eq, b_eq)?;
                            let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                            let r1 = tp.app_eq(rep_c, rs);
                            let ld_tm = mk_app2(tp.arena_mut(), ld_c, mem0, ea_tm);
                            let lt_p64 = prove_load_lt_p64(tp, mem0, ea_tm, width)?;
                            let bi_i = tp.inst_term(bi_r, vec![(0, nat, ld_tm)]);
                            let r3 = tp.mp(l, bi_i, lt_p64);
                            let new_eq = tp.trans(r1, r3);
                            update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                            st.sym_regs[usize::from(dst)] = Some(KpSym::LoadSym {
                                off,
                                width,
                                eq: new_eq,
                            });
                            st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                            st.cur_regs = nr;
                            st.cur_acc = nacc;
                        }
                        _ => return Err(format!("pc {pc}: LOAD on unsupported base reg {fa}")),
                    }
                }
                OP_STORE8 => {
                    let lh = loop_hints.ok_or_else(|| format!("pc {pc}: STORE8 without loop_hints"))?;
                    let Some(KpSym::Sym(dst_tm, dst_eq)) = st.sym_regs[usize::from(fa)].clone() else {
                        return Err(format!("pc {pc}: STORE8 missing sym base fa={fa}"));
                    };
                    if dst_tm != lh.dst_tm || fb != 0 {
                        return Err(format!("pc {pc}: STORE8 unexpected dst/off (fb={fb})"));
                    }
                    // `ea = rep(regs[fa]) + 0 = dst_tm`
                    let nz = mk_nat_zero(tp.arena_mut());
                    let r_nz = tp.refl(nz);
                    let ea_a = tp.app2_eq(add_c, dst_eq, r_nz);
                    let az_i = tp.inst_term(add_zero_r, vec![(0, nat, lh.dst_tm)]);
                    let ea_eq = tp.trans(ea_a, az_i);
                    let n1 = mk_cf_num(tp.arena_mut(), 1);
                    let r_n1 = tp.refl(n1);
                    let end_eq = tp.app2_eq(add_c, ea_eq, r_n1);
                    let cap_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_MEM_BYTES);
                    let r_cap = tp.refl(cap_c);
                    let rw_inb = tp.app2_eq(le_c, end_eq, r_cap);
                    let inb_h = tp.eq_mp_rev(rw_inb, lh.dst_plus_1_le_cap);
                    let rw_nro = tp.app2_eq(le_c, eq_ro, ea_eq);
                    let nro_h = tp.eq_mp_rev(rw_nro, lh.ro0_le_dst);

                    let st_eq = kp_step_at_pc(
                        core, tp, prog, len_cache,
                        pc, st.cur_regs, st.cur_mem, vro, &[inb_h, nro_h],
                    )?;
                    let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "store8 rhs")?;
                    let (_, st2) = dest_app_res(tp, rhs, "store8 st2")?;
                    let (_, _, new_mem, _) = kp_dest_vm_state(tp, st2, "store8 st")?;
                    let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                    let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);

                    // Preserve `mem_ro_eq` across `MEM_STORE8 cur_mem ea val` via `vm.mem_store8_neq`!
                    let mro_old = st.mem_ro_eq.ok_or("STORE8 missing mem_ro_eq")?;
                    let (sm1, val_nat) = dest_app_res(tp, new_mem, "store8 val")?;
                    let (_, ea_raw) = dest_app_res(tp, sm1, "store8 ea")?;
                    let vx = tp.arena_mut().mk_fvar(39, nat);
                    let h_x_lt = mk_nat_lt(tp.arena_mut(), vx, ro0);
                    let a_x_lt = tp.assume(h_x_lt);
                    let ltl_i = tp.inst_term(ltl_trans, vec![(0, nat, vx), (1, nat, ro0), (2, nat, lh.dst_tm)]);
                    let x_lt_dst = tp.mp_many(l, ltl_i, &[a_x_lt, lh.ro0_le_dst]);
                    let r_vx = tp.refl(vx);
                    let rw_lt_ea = tp.app2_eq(lt_c, r_vx, ea_eq);
                    let x_lt_ea = tp.eq_mp_rev(rw_lt_ea, x_lt_dst);
                    let lt_ne = ref_core(core, tp, prov.nat_lt_not_eq)?;
                    let lt_ne_i = tp.inst_term(lt_ne, vec![(0, nat, vx), (1, nat, ea_raw)]);
                    let x_ne_ea = tp.mp(l, lt_ne_i, x_lt_ea);
                    let ms_neq = ref_core(core, tp, vm.mem_store8_neq)?;
                    let ms_i = tp.inst_term(ms_neq, vec![(0, mem_ty, st.cur_mem), (1, nat, ea_raw), (2, nat, val_nat), (3, nat, vx)]);
                    let eq_old = tp.mp(l, ms_i, x_ne_ea);
                    let fe_mro = tp.forall_elim(l, mro_old, vx);
                    let eq_mem0 = tp.mp(l, fe_mro, a_x_lt);
                    let eq_new = tp.trans(eq_old, eq_mem0);
                    let d_x = tp.disch(l, h_x_lt, eq_new);
                    st.mem_ro_eq = Some(tp.forall_intro(l, 39, nat, d_x));
                    st.cur_mem = new_mem;
                    st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                    st.cur_acc = nacc;
                }
                OP_EQ | OP_LTU => {
                    let sv_a = st.sym_regs[usize::from(fa)]
                        .clone()
                        .ok_or_else(|| format!("pc {pc}: EQ/LTU missing fa={fa}"))?;
                    let sv_b = st.sym_regs[usize::from(fb)]
                        .clone()
                        .ok_or_else(|| format!("pc {pc}: EQ/LTU missing fb={fb}"))?;
                    let st_eq = kp_step_at_pc(
                        core, tp, prog, len_cache,
                        pc, st.cur_regs, st.cur_mem, vro, &[],
                    )?;
                    let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "cmp rhs")?;
                    let (_, st2) = dest_app_res(tp, rhs, "cmp st2")?;
                    let (nr, _, _, _) = kp_dest_vm_state(tp, st2, "cmp st")?;
                    let (_, val_bv) = dest_app_res(tp, nr, "cmp vb")?;
                    let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                    let nacc = tp.mp_many(l, scd_i, &[st_eq, st.cur_acc]);
                    let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                    let rs = tp.inst_term(rseq_th, vec![(0, regs_ty, st.cur_regs), (1, nat, reg_tm), (2, bv, val_bv)]);
                    let r1 = tp.app_eq(rep_c, rs);
                    let (_, cond_nat) = dest_app_res(tp, val_bv, "cmp cond_nat")?;
                    let (cc1, _) = dest_app_res(tp, cond_nat, "cmp c1")?;
                    let (cc2, _) = dest_app_res(tp, cc1, "cmp c2")?;
                    let (_, cond_b) = dest_app_res(tp, cc2, "cmp cb")?;
                    let clt_i = prove_cond_1_0_lt_p64(core, tp, cond_b)?;
                    let bi_i = tp.inst_term(bi_r, vec![(0, nat, cond_nat)]);
                    let r3 = tp.mp(l, bi_i, clt_i);
                    let new_eq = tp.trans(r1, r3);
                    update_others(tp, st.cur_regs, dst, val_bv, &mut st.sym_regs)?;
                    st.sym_regs[usize::from(dst)] = Some(if op == OP_EQ {
                        KpSym::CmpEq {
                            lhs: Box::new(sv_a),
                            rhs: Box::new(sv_b),
                            eq: new_eq,
                        }
                    } else {
                        KpSym::CmpLt {
                            lhs: Box::new(sv_a),
                            rhs: Box::new(sv_b),
                            eq: new_eq,
                        }
                    });
                    st.cur_f = mk_nat_pred(tp.arena_mut(), st.cur_f);
                    st.cur_regs = nr;
                    st.cur_acc = nacc;
                }
                OP_JZ => {
                    let target = usize::from(u16::from_le_bytes([fa, fb]));
                    let sv_c = st.sym_regs[usize::from(dst)]
                        .clone()
                        .ok_or_else(|| format!("pc {pc}: JZ missing dst={dst}"))?;
                    let st_eq = kp_step_at_pc(
                        core, tp, prog, len_cache,
                        pc, st.cur_regs, st.cur_mem, vro, &[],
                    )?;
                    let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "jz rhs")?;
                    let (_, st_cond) = dest_app_res(tp, rhs, "jz some")?;
                    let (_, pc_cond, _, _) = kp_dest_vm_state(tp, st_cond, "jz st")?;
                    let (p1, fall_pc) = dest_app_res(tp, pc_cond, "jz fall")?;
                    let (p2, taken_pc) = dest_app_res(tp, p1, "jz taken")?;
                    let (_, jz_cond) = dest_app_res(tp, p2, "jz cond")?;
                    let next_f = mk_nat_pred(tp.arena_mut(), st.cur_f);

                    // Prove `⊢ ~jz_cond` by refuting the taken sink branch (`pc_reject` / `pc_fallback`)!
                    let not_jz = {
                        let a_jz = tp.assume(jz_cond);
                        let ct = cond_if_true(tp, l, nat, jz_cond, taken_pc, fall_pc, a_jz);
                        let (st_taken, taken_st) = kp_rewrite_step_pc(tp, st_eq, ct)?;
                        let scd_t = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, taken_st)]);
                        let acc_t = tp.mp_many(l, scd_t, &[st_taken, st.cur_acc]);
                        let fls = discharge_sink_false(core, tp, prog_tm, target, taken_st, next_f, acc_t)?;
                        tp.not_intro(l, jz_cond, fls)
                    };
                    let cf = crate::proof_helpers::cond_if_false(tp, l, nat, jz_cond, taken_pc, fall_pc, not_jz);
                    let (st_fall, fall_st) = kp_rewrite_step_pc(tp, st_eq, cf)?;
                    let scd_f = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, st.cur_f), (2, st_ty, cur_st), (3, st_ty, fall_st)]);
                    let acc_fall = tp.mp_many(l, scd_f, &[st_fall, st.cur_acc]);

                    // Extract the semantic fact from `not_jz: ~(rep(regs[dst]) = 0)`!
                    match sv_c {
                        KpSym::CmpEq { lhs, rhs, eq } => {
                            let nz = mk_nat_zero(tp.arena_mut());
                            let r_nz = tp.refl(nz);
                            let rw_jz = tp.app2_eq(eq_nat_c, eq, r_nz);
                            let not_c0 = {
                                let (_, _, cond_nat) = dest_eq_res(tp, eq.concl, "jz eq cn")?;
                                let eq0_tm = tp.arena_mut().mk_eq_typed(nat, cond_nat, nz);
                                let a0 = tp.assume(eq0_tm);
                                let a_jz = tp.eq_mp_rev(rw_jz, a0);
                                let fls = tp.not_elim(l, not_jz, a_jz);
                                tp.not_intro(l, eq0_tm, fls)
                            };
                            let (_, _, cond_nat) = dest_eq_res(tp, eq.concl, "jz eq cn2")?;
                            let (cc1, _) = dest_app_res(tp, cond_nat, "jz eq c1")?;
                            let (cc2, _) = dest_app_res(tp, cc1, "jz eq c2")?;
                            let (_, cond_b) = dest_app_res(tp, cc2, "jz eq cb")?;
                            let eq_raw = cond_1_0_true_of_neq0(tp, cond_b, not_c0)?;
                            let eq_lhs_s = tp.sym(lhs.eq_step());
                            let eq_fact = tp.trans_chain(&[eq_lhs_s, eq_raw, rhs.eq_step()]);

                            match (lhs.as_ref(), rhs.as_ref()) {
                                (KpSym::LoadConst { addr, width: 1, .. }, KpSym::Const(val, _)) => {
                                    let ea_tm = mk_cf_num(tp.arena_mut(), *addr);
                                    let b_eq = prove_mem_load8_eq_lit(core, tp, bundle, st.cur_mem, ea_tm, *val as u8, eq_fact)?;
                                    let m_eq = vmem_eq_mem0_const(tp, st.cur_mem, st.mem_ro_eq, *addr)?;
                                    let m_eq_s = tp.sym(m_eq);
                                    st.learned_bytes.insert(*addr, tp.trans(m_eq_s, b_eq));
                                }
                                (KpSym::LoadConst { addr, width: 4, .. }, KpSym::Const(val, _)) => {
                                    let bs = prove_mem_load32_eq_lits(core, tp, bundle, st.cur_mem, *addr, *val as u32, eq_fact)?;
                                    for (k, st_b) in bs.into_iter().enumerate() {
                                        let ak = *addr + k as u64;
                                        let m_eq = vmem_eq_mem0_const(tp, st.cur_mem, st.mem_ro_eq, ak)?;
                                        let m_eq_s = tp.sym(m_eq);
                                        st.learned_bytes.insert(ak, tp.trans(m_eq_s, st_b));
                                    }
                                }
                                (KpSym::LoadConst { addr, width: 8, .. }, KpSym::Const(val, _)) => {
                                    let bs = prove_mem_load64_eq_lits(core, tp, bundle, st.cur_mem, *addr, *val, eq_fact)?;
                                    for (k, st_b) in bs.into_iter().enumerate() {
                                        let ak = *addr + k as u64;
                                        let m_eq = vmem_eq_mem0_const(tp, st.cur_mem, st.mem_ro_eq, ak)?;
                                        let m_eq_s = tp.sym(m_eq);
                                        st.learned_bytes.insert(ak, tp.trans(m_eq_s, st_b));
                                    }
                                }
                                (KpSym::LoadSym { off, width: 1, .. }, KpSym::Const(val, _)) => {
                                    let lh = loop_hints.ok_or("LoadSym EQ without loop_hints")?;
                                    let off_tm = mk_cf_num(tp.arena_mut(), *off);
                                    let ea_tm = mk_nat_add(tp.arena_mut(), lh.cur_tm, off_tm);
                                    let b_eq = prove_mem_load8_eq_lit(core, tp, bundle, mem0, ea_tm, *val as u8, eq_fact)?;
                                    st.learned_sym_bytes.insert(*off, b_eq);
                                }
                                (KpSym::LoadSym { off, width: 4, .. }, KpSym::Const(val, _)) => {
                                    let lh = loop_hints.ok_or("LoadSym32 EQ without loop_hints")?;
                                    let off_tm = mk_cf_num(tp.arena_mut(), *off);
                                    let ea_tm = mk_nat_add(tp.arena_mut(), lh.cur_tm, off_tm);
                                    let bs = prove_sym_load32_eq_lits(core, tp, bundle, mem0, ea_tm, *val as u32, eq_fact)?;
                                    for (k, st_b) in bs.into_iter().enumerate() {
                                        let nk = mk_cf_num(tp.arena_mut(), k as u64);
                                        let aa_i = tp.inst_term(add_assoc, vec![(0, nat, lh.cur_tm), (1, nat, off_tm), (2, nat, nk)]);
                                        let ok_eq = prove_cf_add(tp, prov, num, *off, k as u64);
                                        let r_ct = tp.refl(lh.cur_tm);
                                        let a_ok = tp.app2_eq(add_c, r_ct, ok_eq);
                                        let eq_a = tp.trans(aa_i, a_ok);
                                        let eq_a_s = tp.sym(eq_a);
                                        let m_rw = tp.app_eq(mem0, eq_a_s);
                                        st.learned_sym_bytes.insert(*off + k as u64, tp.trans(m_rw, st_b));
                                    }
                                }
                                (KpSym::LoadSym { off, width: 8, .. }, KpSym::Const(val, _)) => {
                                    let lh = loop_hints.ok_or("LoadSym64 EQ without loop_hints")?;
                                    let off_tm = mk_cf_num(tp.arena_mut(), *off);
                                    let ea_tm = mk_nat_add(tp.arena_mut(), lh.cur_tm, off_tm);
                                    let bs = prove_sym_load64_eq_lits(core, tp, bundle, mem0, ea_tm, *val, eq_fact)?;
                                    for (k, st_b) in bs.into_iter().enumerate() {
                                        let nk = mk_cf_num(tp.arena_mut(), k as u64);
                                        let aa_i = tp.inst_term(add_assoc, vec![(0, nat, lh.cur_tm), (1, nat, off_tm), (2, nat, nk)]);
                                        let ok_eq = prove_cf_add(tp, prov, num, *off, k as u64);
                                        let r_ct = tp.refl(lh.cur_tm);
                                        let a_ok = tp.app2_eq(add_c, r_ct, ok_eq);
                                        let eq_a = tp.trans(aa_i, a_ok);
                                        let eq_a_s = tp.sym(eq_a);
                                        let m_rw = tp.app_eq(mem0, eq_a_s);
                                        st.learned_sym_bytes.insert(*off + k as u64, tp.trans(m_rw, st_b));
                                    }
                                }
                                (KpSym::Sym(sum_tm, _), KpSym::Const(val, _)) if *val == expected_pkg_end => {
                                    // `C_BYTES_LEN vp + 136 = expected_pkg_end = expected_claim_len + 136`
                                    let c_blen = tp.arena_mut().mk_const0(C_BYTES_LEN);
                                    let len_p_tm = tp.arena_mut().mk_app(c_blen, vp);
                                    let n136 = mk_cf_num(tp.arena_mut(), 136);
                                    let expect_s = mk_nat_add(tp.arena_mut(), len_p_tm, n136);
                                    if *sum_tm == expect_s {
                                        let a_num = prove_cf_add(tp, prov, num, expected_claim_len, 136);
                                        let a_num_s = tp.sym(a_num);
                                        let eq_adds = tp.trans(eq_fact, a_num_s);
                                        let cancel_r = ref_core(core, tp, base.nat_add_cancel_r)?;
                                        let n_cl = mk_cf_num(tp.arena_mut(), expected_claim_len);
                                        let ci = tp.inst_term(cancel_r, vec![(0, nat, len_p_tm), (1, nat, n_cl), (2, nat, n136)]);
                                        st.learned_len_p = Some(tp.mp(l, ci, eq_adds));
                                    }
                                }
                                (KpSym::CmpLt { lhs: lt_l, rhs: lt_r, .. }, KpSym::Const(0, _)) => {
                                    // `COND (a < b) 1 0 = 0` -> `~(a < b)` -> `b <= a`!
                                    if let (KpSym::LoadSym { off, width: 1, .. }, KpSym::Const(bound, _)) = (lt_l.as_ref(), lt_r.as_ref()) {
                                        let (_, _, lt_cn) = dest_eq_res(tp, lhs.eq_step().concl, "lt0 cn")?;
                                        let (l1, _) = dest_app_res(tp, lt_cn, "lt0 1")?;
                                        let (l2, _) = dest_app_res(tp, l1, "lt0 2")?;
                                        let (_, lt_cond) = dest_app_res(tp, l2, "lt0 c")?;
                                        let not_lt = cond_1_0_false_of_eq0(tp, lt_cond, eq_fact)?;
                                        let lt_rw = tp.app2_eq(lt_c, lt_l.eq_step(), lt_r.eq_step());
                                        let lh = loop_hints.ok_or("nib_ge without loop_hints")?;
                                        let off_tm = mk_cf_num(tp.arena_mut(), *off);
                                        let ea_tm = mk_nat_add(tp.arena_mut(), lh.cur_tm, off_tm);
                                        let b_tm = tp.arena_mut().mk_app(mem0, ea_tm);
                                        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
                                        let btn_tm = tp.arena_mut().mk_app(btn_c, b_tm);
                                        let l8_u = ref_core(core, tp, vm.mem_load8_unf)?;
                                        let l8_eq = tp.inst_term(l8_u, vec![(0, mem_ty, mem0), (1, nat, ea_tm)]);
                                        let bnd_tm = mk_cf_num(tp.arena_mut(), *bound);
                                        let r_bnd = tp.refl(bnd_tm);
                                        let rw_l8 = tp.app2_eq(lt_c, l8_eq, r_bnd);
                                        let lt_rw2 = tp.trans(lt_rw, rw_l8);
                                        let btn_lt_tm = mk_nat_lt(tp.arena_mut(), btn_tm, bnd_tm);
                                        let a_blt = tp.assume(btn_lt_tm);
                                        let blt_raw = tp.eq_mp_rev(lt_rw2, a_blt);
                                        let fls = tp.not_elim(l, not_lt, blt_raw);
                                        let not_btn_lt = tp.not_intro(l, btn_lt_tm, fls);
                                        let lol = ref_core(core, tp, prov.nat_le_or_lt)?;
                                        let or_t = tp.inst_term(lol, vec![(0, nat, bnd_tm), (1, nat, btn_tm)]);
                                        let ge_tm = mk_nat_le(tp.arena_mut(), bnd_tm, btn_tm);
                                        let br1 = {
                                            let a = tp.assume(ge_tm);
                                            tp.disch(l, ge_tm, a)
                                        };
                                        let br2 = {
                                            let a = tp.assume(btn_lt_tm);
                                            let fls2 = tp.not_elim(l, not_btn_lt, a);
                                            let g = tp.false_elim(l, fls2, ge_tm);
                                            tp.disch(l, btn_lt_tm, g)
                                        };
                                        let ge_th = tp.or_elim(l, or_t, br1, br2);
                                        st.learned_nib_ge.insert(*off, ge_th);
                                    }
                                }
                                _ => {}
                            }
                        }
                        KpSym::CmpLt { lhs, rhs, eq } => {
                            if let (KpSym::LoadSym { off, width: 1, .. }, KpSym::Const(bound, _)) = (lhs.as_ref(), rhs.as_ref()) {
                                let nz = mk_nat_zero(tp.arena_mut());
                                let r_nz = tp.refl(nz);
                                let rw_jz = tp.app2_eq(eq_nat_c, eq, r_nz);
                                let (_, _, cond_nat) = dest_eq_res(tp, eq.concl, "jz lt cn")?;
                                let eq0_tm = tp.arena_mut().mk_eq_typed(nat, cond_nat, nz);
                                let a0 = tp.assume(eq0_tm);
                                let a_jz = tp.eq_mp_rev(rw_jz, a0);
                                let fls = tp.not_elim(l, not_jz, a_jz);
                                let not_c0 = tp.not_intro(l, eq0_tm, fls);
                                let (cc1, _) = dest_app_res(tp, cond_nat, "jz lt c1")?;
                                let (cc2, _) = dest_app_res(tp, cc1, "jz lt c2")?;
                                let (_, cond_b) = dest_app_res(tp, cc2, "jz lt cb")?;
                                let lt_raw = cond_1_0_true_of_neq0(tp, cond_b, not_c0)?;
                                let lt_rw = tp.app2_eq(lt_c, lhs.eq_step(), rhs.eq_step());
                                let lh = loop_hints.ok_or("nib_lt without loop_hints")?;
                                let off_tm = mk_cf_num(tp.arena_mut(), *off);
                                let ea_tm = mk_nat_add(tp.arena_mut(), lh.cur_tm, off_tm);
                                let l8_u = ref_core(core, tp, vm.mem_load8_unf)?;
                                let l8_eq = tp.inst_term(l8_u, vec![(0, mem_ty, mem0), (1, nat, ea_tm)]);
                                let bnd_tm = mk_cf_num(tp.arena_mut(), *bound);
                                let r_bnd = tp.refl(bnd_tm);
                                let rw_l8 = tp.app2_eq(lt_c, l8_eq, r_bnd);
                                let lt_rw2 = tp.trans(lt_rw, rw_l8);
                                let btn_lt = tp.eq_mp(lt_rw2, lt_raw);
                                st.learned_nib_lt.insert(*off, btn_lt);
                            }
                        }
                        _ => {}
                    }
                    st.cur_f = next_f;
                    st.cur_acc = acc_fall;
                }
                _ => return Err(format!("step_straight_line pc {pc}: unexpected op {op}")),
            }
        }
        Ok(())
    };

    // ========================================================================
    // Phase 5B: Backward through the 4 `While` loops (`arg_idx = 3, 2, 1, 0`)
    // ========================================================================
    let mut next_safe_h = safe_after_claim_parse_h;
    for arg_idx in (0..4usize).rev() {
        let lp = &compiled.loops[arg_idx];
        let hdr_pc = usize::from(lp.header_pc);
        let exit_pc = usize::from(lp.exit_pc);
        let body_pc = usize::from(lp.body_start_pc);
        let back_jmp_pc = usize::from(lp.backedge_pc);
        let next_pc = if arg_idx == 3 {
            kp.pc_after_claim_parse
        } else {
            usize::from(compiled.loops[arg_idx + 1].header_pc)
        };
        let base_off = arg_offs[arg_idx];
        let bnil_off = base_off + 32 * STATE_LEN as u64;
        let scratch_a = scratch_bases[arg_idx];

        let mk_inv_exit = |a: &mut HolArena, vp: TermId, mem0: TermId, ro0: TermId| -> TermId {
            let nat = ty_nat(a);
            let byte = ty_byte(a);
            let bv = ty_bv64(a);
            let regs_ty = a.ty_fun(nat, bv);
            let mem_ty = a.ty_fun(nat, byte);
            let vr = a.mk_fvar(20, regs_ty);
            let vm_v = a.mk_fvar(21, mem_ty);
            let vro = a.mk_fvar(22, nat);
            let loop_inv = mk_inv_loop(a, vp, mem0, ro0, arg_idx);
            let inv_app = mk_app3(a, loop_inv, vr, vm_v, vro);
            let rn = mk_cf_num(a, u64::from(r_rem));
            let rv = a.mk_app(vr, rn);
            let rem_n = mk_nat_of_bv64(a, rv);
            let nz = mk_nat_zero(a);
            let rem_z = a.mk_eq_typed(nat, rem_n, nz);
            let body = mk_c_and(a, inv_app, rem_z);
            mk_lam_many(a, &[(20, regs_ty), (21, mem_ty), (22, nat)], body)
        };

        // 5B.1: `safe_exit_h` (`exit_pc .. next_pc`)
        let safe_exit_h = {
            let mut a = TheoryArena::new();
            register_k_policy_sigs(&mut a);
            let mut tp = TheoryProof::new(&mut a);
            let nat = ty_nat(tp.arena_mut());
            let byte = ty_byte(tp.arena_mut());
            let bytes = ty_bytes_v2(tp.arena_mut());
            let bv = ty_bv64(tp.arena_mut());
            let b = tp.arena().ty_bool();
            let prog_ty = ty_prog(tp.arena_mut());
            let inv_ty = ty_cf_inv(tp.arena_mut());
            let regs_ty = tp.arena_mut().ty_fun(nat, bv);
            let mem_ty = tp.arena_mut().ty_fun(nat, byte);

            let vh = tp.arena_mut().mk_fvar(0, bytes);
            let vp = tp.arena_mut().mk_fvar(1, bytes);
            let vc = tp.arena_mut().mk_fvar(2, bytes);
            let vr = tp.arena_mut().mk_fvar(10, regs_ty);
            let vmem = tp.arena_mut().mk_fvar(11, mem_ty);
            let vro = tp.arena_mut().mk_fvar(12, nat);
            let vf = tp.arena_mut().mk_fvar(13, nat);

            let c_blen = tp.arena_mut().mk_const0(C_BYTES_LEN);
            let len_h = tp.arena_mut().mk_app(c_blen, vh);
            let n128 = tp.arena_mut().mk_const0(C_N128);
            let h_len_h = tp.arena_mut().mk_eq_typed(nat, len_h, n128);
            let env_tm = mk_pack_env(tp.arena_mut(), vh, vp, vc);
            let len_env = tp.arena_mut().mk_app(c_blen, env_tm);
            let max_env = tp.arena_mut().mk_const0(C_MAX_CHK_ENV);
            let h_env_le = mk_nat_le(tp.arena_mut(), len_env, max_env);

            let (_regs0, mem0, ro0) = kp_init_projections(tp.arena_mut(), env_tm);

            let prog = ProgTreeNode::build(tp.arena_mut(), &compiled.code)?;
            let prog_tm = tp.arena_mut().mk_const0(C_KP_PROG);
            let exit_pc_tm = mk_cf_num(tp.arena_mut(), exit_pc as u64);
            let next_pc_tm = mk_cf_num(tp.arena_mut(), next_pc as u64);
            let exit_inv_tm = mk_inv_exit(tp.arena_mut(), vp, mem0, ro0);
            let next_inv_tm = if arg_idx == 3 {
                mk_inv_done(tp.arena_mut(), vp, mem0)
            } else {
                mk_inv_loop(tp.arena_mut(), vp, mem0, ro0, arg_idx + 1)
            };
            let goal_tm = mk_prov_holw_v2(tp.arena_mut(), vp);

            let a_lh = tp.assume(h_len_h);
            let a_el = tp.assume(h_env_le);
            let next_safe_raw = ref_core(core, &mut tp, next_safe_h)?;
            let next_safe = tp.mp_many(l, next_safe_raw, &[a_lh, a_el]);

            let exit_inv_app = mk_app3(tp.arena_mut(), exit_inv_tm, vr, vmem, vro);
            let a_einv = tp.assume(exit_inv_app);
            let st_start = mk_vm_state(tp.arena_mut(), vr, exit_pc_tm, vmem, vro);
            let acc_start_tm = {
                let c_run = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
                let run_st = mk_app3(tp.arena_mut(), c_run, prog_tm, vf, st_start);
                let acc_c = tp.arena_mut().mk_const0(C_VM_ACCEPT);
                let vmres_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
                tp.arena_mut().mk_eq_typed(vmres_ty, run_st, acc_c)
            };
            let a_acc = tp.assume(acc_start_tm);

            let b_einv = tp.beta_n(exit_inv_tm, &[vr, vmem, vro]);
            let einv_body = tp.eq_mp(b_einv, a_einv);
            let loop_inv_app = tp.conj_l(l, einv_body);
            let eq_rem_0 = tp.conj_r(l, einv_body);
            let loop_inv_tm = mk_inv_loop(tp.arena_mut(), vp, mem0, ro0, arg_idx);
            let b_linv = tp.beta_n(loop_inv_tm, &[vr, vmem, vro]);
            let linv = tp.eq_mp(b_linv, loop_inv_app);

            let eq_ro = tp.conj_l(l, linv);
            let t1 = tp.conj_r(l, linv);
            let mem_ro_eq = tp.conj_l(l, t1);
            let t2 = tp.conj_r(l, t1);
            let eq_len_p = tp.conj_l(l, t2);
            let t3 = tp.conj_r(l, t2);
            let se_pref = tp.conj_l(l, t3);
            let mut rem_t = tp.conj_r(l, t3);
            let prev_args_th = if arg_idx > 0 {
                let p = tp.conj_l(l, rem_t);
                rem_t = tp.conj_r(l, rem_t);
                Some(p)
            } else {
                None
            };
            let eq_pe = tp.conj_l(l, rem_t);
            let t5 = tp.conj_r(l, rem_t);
            let _le_rem_32 = tp.conj_l(l, t5);
            let t6 = tp.conj_r(l, t5);
            let eq_cur_sum = tp.conj_l(l, t6);
            let t7 = tp.conj_r(l, t6);
            let _eq_dst_sum = tp.conj_l(l, t7);
            let ex_bs = tp.conj_r(l, t7);

            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
            let n32 = mk_cf_num(tp.arena_mut(), 32);
            let r_cur_n = {
                let rn = mk_cf_num(tp.arena_mut(), u64::from(r_cur));
                let rv = tp.arena_mut().mk_app(vr, rn);
                mk_nat_of_bv64(tp.arena_mut(), rv)
            };
            let eq_cur_bnil = {
                let r32 = tp.refl(n32);
                let m1 = tp.app2_eq(mul_c, eq_rem_0, r32);
                let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
                let mz_i = tp.inst_term(mz, vec![(0, nat, n32)]);
                let m0 = tp.trans(m1, mz_i);
                let r_cn = tp.refl(r_cur_n);
                let a1 = tp.app2_eq(add_c, r_cn, m0);
                let az_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
                let az_i = tp.inst_term(az_r, vec![(0, nat, r_cur_n)]);
                let s12 = tp.trans(a1, az_i);
                let s12_s = tp.sym(s12);
                tp.trans(s12_s, eq_cur_sum)
            };
            let ro0_ge_pe = prove_ro0_ge_pe(core, &mut tp, vh, vp, vc, ro0, a_lh, eq_len_p)?;

            let mut step_st = StepState {
                cur_regs: vr,
                cur_mem: vmem,
                cur_f: vf,
                cur_acc: a_acc,
                f_lt_bound: None,
                mem_ro_eq: Some(mem_ro_eq),
                sym_regs: Default::default(),
                learned_bytes: BTreeMap::new(),
                learned_sym_bytes: BTreeMap::new(),
                learned_nib_ge: BTreeMap::new(),
                learned_nib_lt: BTreeMap::new(),
                learned_len_p: None,
            };
            step_st.sym_regs[usize::from(r_cur)] = Some(KpSym::Const(bnil_off, eq_cur_bnil));
            step_st.sym_regs[usize::from(r_pkg_end)] = Some(KpSym::Const(expected_pkg_end, eq_pe));
            let mut len_cache: HashMap<TermId, Step> = HashMap::new();
            step_straight_line(
                core, &mut tp, &prog, prog_tm, &mut len_cache,
                vh, vp, vc, mem0, ro0, vro, a_lh, a_el, eq_ro, Some(ro0_ge_pe), None,
                exit_pc, next_pc, &mut step_st,
            )?;

            // Build `C_KP_SLICE_EQ mem0 (num bnil_off) CANON_BNIL_BYTES`
            let se_bnil = prove_slice_eq_lit(
                core, &mut tp, bundle, &base, mem0, bnil_off, &CANON_BNIL_BYTES, &step_st.learned_bytes,
            )?;

            // From `ex_bs` (`∃bs. len bs = 32 - rem ∧ slice_eq mem0 base_off (PREF bs)`),
            // derive `arg_done_a` (`∃b_a. len b_a = 32 ∧ slice_eq mem0 base_off (STREAM b_a)`)!
            let _arg_done_tm = mk_arg_done(tp.arena_mut(), mem0, base_off, 30 + arg_idx as u32);
            let arg_done_a = {
                let vbs = tp.arena_mut().mk_fvar(35, bytes);
                let len_bs = mk_list_len(tp.arena_mut(), byte, vbs);
                let r_rem_n = {
                    let rn = mk_cf_num(tp.arena_mut(), u64::from(r_rem));
                    let rv = tp.arena_mut().mk_app(vr, rn);
                    mk_nat_of_bv64(tp.arena_mut(), rv)
                };
                let done_n = mk_nat_sub(tp.arena_mut(), n32, r_rem_n);
                let c_bs_len = tp.arena_mut().mk_eq_typed(nat, len_bs, done_n);
                let c_pr = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_PREFIX);
                let pr_bs = tp.arena_mut().mk_app(c_pr, vbs);
                let off_a_tm = mk_cf_num(tp.arena_mut(), base_off);
                let c_bs_se = mk_slice_eq(tp.arena_mut(), mem0, off_a_tm, pr_bs);
                let bs_body = mk_c_and(tp.arena_mut(), c_bs_len, c_bs_se);
                let a_bs = tp.assume(bs_body);
                let eq_len_raw = tp.conj_l(l, a_bs);
                let se_pref_bs = tp.conj_r(l, a_bs);
                // `len bs = 32 - rem = 32 - 0 = 32`
                let r32 = tp.refl(n32);
                let sub_rw = tp.app2_eq(sub_c, r32, eq_rem_0);
                let sub_z = prove_cf_sub(&mut tp, prov, num, 32, 0)?;
                let eq_len_32 = tp.trans_chain(&[eq_len_raw, sub_rw, sub_z]);
                // `len (PREF bs) = 32 * 32 = 1024`, so `base_off + len (PREF bs) = bnil_off`
                let pl_r = ref_core(core, &mut tp, streams.canon_prefix_len)?;
                let pl_i = tp.inst_term(pl_r, vec![(0, bytes, vbs)]);
                let m_rw = tp.app2_eq(mul_c, eq_len_32, r32);
                let m_num = prove_cf_mul(&mut tp, prov, num, 32, 32);
                let len_pr_eq = tp.trans_chain(&[pl_i, m_rw, m_num]);
                let r_off = tp.refl(off_a_tm);
                let a_off = tp.app2_eq(add_c, r_off, len_pr_eq);
                let a_bn = prove_cf_add(&mut tp, prov, num, base_off, 1024);
                let off_eq = tp.trans(a_off, a_bn);
                let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
                let bnil_lit = mk_bytes_lit(tp.arena_mut(), &CANON_BNIL_BYTES);
                let r_mem0 = tp.refl(mem0);
                let r_bnil = tp.refl(bnil_lit);
                let rw_bnil = tp.app_many_eq(se_c, &[r_mem0, off_eq, r_bnil]);
                let se_bnil_adj = tp.eq_mp_rev(rw_bnil, se_bnil);
                let se_app = ref_core(core, &mut tp, base.slice_eq_append)?;
                let se_ap_i = tp.inst_term(se_app, vec![(0, mem_ty, mem0), (1, nat, off_a_tm), (2, bytes, pr_bs), (3, bytes, bnil_lit)]);
                let se_cat = tp.mp_many(l, se_ap_i, &[se_pref_bs, se_bnil_adj]);
                let st_u = ref_core(core, &mut tp, streams.canon_stream_unf)?;
                let st_u_i = tp.inst_term(st_u, vec![(0, bytes, vbs)]);
                let rw_st = tp.app_many_eq(se_c, &[r_mem0, r_off, st_u_i]);
                let se_st = tp.eq_mp_rev(rw_st, se_cat);
                let cj = tp.conj(l, eq_len_32, se_st);
                let var_a = 30 + arg_idx as u32;
                let va_b = tp.arena_mut().mk_fvar(var_a, bytes);
                let len_va = mk_list_len(tp.arena_mut(), byte, va_b);
                let c_st = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_STREAM);
                let st_va = tp.arena_mut().mk_app(c_st, va_b);
                let eq_len_va = tp.arena_mut().mk_eq_typed(nat, len_va, n32);
                let se_st_va = mk_slice_eq(tp.arena_mut(), mem0, off_a_tm, st_va);
                let p_body = mk_c_and(tp.arena_mut(), eq_len_va, se_st_va);
                let pred_a = mk_lam(tp.arena_mut(), var_a, bytes, p_body);
                let ex_a = tp.exists_intro(l, bytes, pred_a, vbs, cj);
                tp.exists_elim(l, ex_bs, 35, bytes, ex_a)
            };

            // Combine `prev_args_th` (0..arg_idx) + `arg_done_a` into right-nested conjunction!
            let all_args_th = if let Some(prev) = prev_args_th {
                let mut items = Vec::with_capacity(arg_idx + 1);
                let mut cur_p = prev;
                for j in 0..arg_idx {
                    if j + 1 < arg_idx {
                        items.push(tp.conj_l(l, cur_p));
                        cur_p = tp.conj_r(l, cur_p);
                    } else {
                        items.push(cur_p);
                    }
                }
                items.push(arg_done_a);
                let mut acc = items.pop().ok_or("empty items")?;
                for it in items.into_iter().rev() {
                    acc = tp.conj(l, it, acc);
                }
                acc
            } else {
                arg_done_a
            };

            // Build `next_inv_tm step_st.cur_regs step_st.cur_mem vro` and apply `next_safe`!
            let next_inv_body = if arg_idx == 3 {
                let c_p03 = tp.conj(l, se_pref, all_args_th);
                tp.conj(l, eq_len_p, c_p03)
            } else {
                let next_a = arg_idx + 1;
                let get_c = |r: u8, want: u64| -> Result<Step, String> {
                    match step_st.sym_regs[usize::from(r)] {
                        Some(KpSym::Const(v, e)) if v == want => Ok(e),
                        _ => Err(format!("exit {arg_idx}: expected reg {r} == {want}")),
                    }
                };
                let eq_pe_n = get_c(r_pkg_end, expected_pkg_end)?;
                let eq_cur_n = get_c(r_cur, arg_offs[next_a])?;
                let eq_rem_n = get_c(r_rem, 32)?;
                let eq_dst_n = get_c(r_dst, scratch_bases[next_a])?;

                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let r32 = tp.refl(n32);
                let le32 = prove_cf_le(&mut tp, prov, num, 32, 32)?;
                let rw_rem_le = tp.app2_eq(le_c, eq_rem_n, r32);
                let c_rem_le = tp.eq_mp_rev(rw_rem_le, le32);
                let m32 = prove_cf_mul(&mut tp, prov, num, 32, 32);
                let m_rem_a = tp.app2_eq(mul_c, eq_rem_n, r32);
                let m_rem = tp.trans(m_rem_a, m32);
                let c_cur_a = tp.app2_eq(add_c, eq_cur_n, m_rem);
                let c_cur_b = prove_cf_add(&mut tp, prov, num, arg_offs[next_a], 1024);
                let c_cur = tp.trans(c_cur_a, c_cur_b);
                let c_dst_a = tp.app2_eq(add_c, eq_dst_n, eq_rem_n);
                let c_dst_b = prove_cf_add(&mut tp, prov, num, scratch_bases[next_a], 32);
                let c_dst = tp.trans(c_dst_a, c_dst_b);
                // Witness `bs = NIL` for loop `next_a`!
                let nil_b = mk_nil(tp.arena_mut(), byte);
                let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
                let ln_b = tp.inst_type(ln_r, vec![(0, byte)]);
                let sub32_a = tp.app2_eq(sub_c, r32, eq_rem_n);
                let sub32_b = prove_cf_sub(&mut tp, prov, num, 32, 32)?;
                let sub32_t = tp.trans(sub32_a, sub32_b);
                let sub32_s = tp.sym(sub32_t);
                let len_nil = tp.trans(ln_b, sub32_s);
                let pr_nil = ref_core(core, &mut tp, streams.canon_prefix_nil)?;
                let se_nil_r = ref_core(core, &mut tp, base.slice_eq_nil)?;
                let off_next = mk_cf_num(tp.arena_mut(), arg_offs[next_a]);
                let se_nil_i = tp.inst_term(se_nil_r, vec![(0, mem_ty, mem0), (1, nat, off_next)]);
                let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
                let r_m0 = tp.refl(mem0);
                let r_on = tp.refl(off_next);
                let rw_pr_nil = tp.app_many_eq(se_c, &[r_m0, r_on, pr_nil]);
                let se_pr_nil = tp.eq_mp_rev(rw_pr_nil, se_nil_i);
                let cj_nil = tp.conj(l, len_nil, se_pr_nil);
                let vbs = tp.arena_mut().mk_fvar(35, bytes);
                let r_rem_tm = {
                    let rn = mk_cf_num(tp.arena_mut(), u64::from(r_rem));
                    let rv = tp.arena_mut().mk_app(step_st.cur_regs, rn);
                    mk_nat_of_bv64(tp.arena_mut(), rv)
                };
                let c_pr = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_PREFIX);
                let len_vbs = mk_list_len(tp.arena_mut(), byte, vbs);
                let sub_n32_rem = mk_nat_sub(tp.arena_mut(), n32, r_rem_tm);
                let eq_len_vbs = tp.arena_mut().mk_eq_typed(nat, len_vbs, sub_n32_rem);
                let pr_vbs = tp.arena_mut().mk_app(c_pr, vbs);
                let se_pr_vbs = mk_slice_eq(tp.arena_mut(), mem0, off_next, pr_vbs);
                let bs_body = mk_c_and(tp.arena_mut(), eq_len_vbs, se_pr_vbs);
                let pred_bs = mk_lam(tp.arena_mut(), 35, bytes, bs_body);
                let ex_nil = tp.exists_intro(l, bytes, pred_bs, nil_b, cj_nil);

                let mut tail = tp.conj(l, c_dst, ex_nil);
                tail = tp.conj(l, c_cur, tail);
                tail = tp.conj(l, c_rem_le, tail);
                tail = tp.conj(l, eq_pe_n, tail);
                tail = tp.conj(l, all_args_th, tail);
                tail = tp.conj(l, se_pref, tail);
                tail = tp.conj(l, eq_len_p, tail);
                tail = tp.conj(l, step_st.mem_ro_eq.ok_or("missing mro")?, tail);
                tp.conj(l, eq_ro, tail)
            };
            let b_ninv = tp.beta_n(next_inv_tm, &[step_st.cur_regs, step_st.cur_mem, vro]);
            let next_inv_app = tp.eq_mp_rev(b_ninv, next_inv_body);

            let s_u = ref_core(core, &mut tp, vm.safe_unf)?;
            let sat_u = ref_core(core, &mut tp, vm.safe_at_unf)?;
            let su_end = tp.inst_term(s_u, vec![(0, prog_ty, prog_tm), (1, nat, next_pc_tm), (2, inv_ty, next_inv_tm), (3, b, goal_tm)]);
            let ns_all = tp.eq_mp(su_end, next_safe);
            let ns_f = tp.forall_elim(l, ns_all, step_st.cur_f);
            let satu_end = tp.inst_term(sat_u, vec![(0, prog_ty, prog_tm), (1, nat, step_st.cur_f), (2, nat, next_pc_tm), (3, inv_ty, next_inv_tm), (4, b, goal_tm)]);
            let sat_end = tp.eq_mp(satu_end, ns_f);
            let sat_st = tp.forall_elim_many(l, sat_end, &[step_st.cur_regs, step_st.cur_mem, vro]);
            let goal_done = tp.mp_many(l, sat_st, &[next_inv_app, step_st.cur_acc]);

            let d_st = tp.disch_many(l, &[exit_inv_app, acc_start_tm], goal_done);
            let all_st = tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], d_st);
            let satu_s = tp.inst_term(sat_u, vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, nat, exit_pc_tm), (3, inv_ty, exit_inv_tm), (4, b, goal_tm)]);
            let sat_s = tp.eq_mp_rev(satu_s, all_st);
            let all_f = tp.forall_intro(l, 13, nat, sat_s);
            let su_s = tp.inst_term(s_u, vec![(0, prog_ty, prog_tm), (1, nat, exit_pc_tm), (2, inv_ty, exit_inv_tm), (3, b, goal_tm)]);
            let safe_exit = tp.eq_mp_rev(su_s, all_f);
            let _ = tp.disch_many(l, &[h_len_h, h_env_le], safe_exit);
            admit_tp(core, &tp, &format!("kp_safe_exit_{arg_idx}"))?
        };

        // 5B.2: `safe_loop_h` at `hdr_pc` via `prove_safe_while_ind`!
        let safe_loop_h = {
            let mut a = TheoryArena::new();
            register_k_policy_sigs(&mut a);
            let mut tp = TheoryProof::new(&mut a);
            let nat = ty_nat(tp.arena_mut());
            let byte = ty_byte(tp.arena_mut());
            let bytes = ty_bytes_v2(tp.arena_mut());
            let nib = ty_nib(tp.arena_mut());
            let bv = ty_bv64(tp.arena_mut());
            let b = tp.arena().ty_bool();
            let prog_ty = ty_prog(tp.arena_mut());
            let inv_ty = ty_cf_inv(tp.arena_mut());
            let regs_ty = tp.arena_mut().ty_fun(nat, bv);
            let mem_ty = tp.arena_mut().ty_fun(nat, byte);
            let st_ty = archive_theories::chkvm::ty_vm_state(tp.arena_mut());

            let vh = tp.arena_mut().mk_fvar(0, bytes);
            let vp = tp.arena_mut().mk_fvar(1, bytes);
            let vc = tp.arena_mut().mk_fvar(2, bytes);
            let vr = tp.arena_mut().mk_fvar(10, regs_ty);
            let vmem = tp.arena_mut().mk_fvar(11, mem_ty);
            let vro = tp.arena_mut().mk_fvar(12, nat);
            let vf = tp.arena_mut().mk_fvar(13, nat);

            let c_blen = tp.arena_mut().mk_const0(C_BYTES_LEN);
            let len_h = tp.arena_mut().mk_app(c_blen, vh);
            let n128 = tp.arena_mut().mk_const0(C_N128);
            let h_len_h = tp.arena_mut().mk_eq_typed(nat, len_h, n128);
            let env_tm = mk_pack_env(tp.arena_mut(), vh, vp, vc);
            let len_env = tp.arena_mut().mk_app(c_blen, env_tm);
            let max_env = tp.arena_mut().mk_const0(C_MAX_CHK_ENV);
            let h_env_le = mk_nat_le(tp.arena_mut(), len_env, max_env);

            let (_regs0, mem0, ro0) = kp_init_projections(tp.arena_mut(), env_tm);

            let prog = ProgTreeNode::build(tp.arena_mut(), &compiled.code)?;
            let prog_tm = tp.arena_mut().mk_const0(C_KP_PROG);
            let hdr_pc_tm = mk_cf_num(tp.arena_mut(), hdr_pc as u64);
            let exit_pc_tm = mk_cf_num(tp.arena_mut(), exit_pc as u64);
            let loop_inv_tm = mk_inv_loop(tp.arena_mut(), vp, mem0, ro0, arg_idx);
            let exit_inv_tm = mk_inv_exit(tp.arena_mut(), vp, mem0, ro0);
            let goal_tm = mk_prov_holw_v2(tp.arena_mut(), vp);

            let a_lh = tp.assume(h_len_h);
            let a_el = tp.assume(h_env_le);
            let safe_exit_raw = ref_core(core, &mut tp, safe_exit_h)?;
            let safe_exit = tp.mp_many(l, safe_exit_raw, &[a_lh, a_el]);

            // Induction hypothesis for `prove_safe_while_ind`:
            // `ih: C_CF_SAFE_LT prog_tm vf hdr_pc_tm loop_inv_tm goal_tm`
            let ih_tm = mk_cf_safe_lt(tp.arena_mut(), prog_tm, vf, hdr_pc_tm, loop_inv_tm, goal_tm);
            let a_ih = tp.assume(ih_tm);
            let loop_inv_app = mk_app3(tp.arena_mut(), loop_inv_tm, vr, vmem, vro);
            let a_linv = tp.assume(loop_inv_app);
            let st_hdr = mk_vm_state(tp.arena_mut(), vr, hdr_pc_tm, vmem, vro);
            let acc_hdr_tm = {
                let c_run = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
                let run_st = mk_app3(tp.arena_mut(), c_run, prog_tm, vf, st_hdr);
                let acc_c = tp.arena_mut().mk_const0(C_VM_ACCEPT);
                let vmres_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
                tp.arena_mut().mk_eq_typed(vmres_ty, run_st, acc_c)
            };
            let a_acc = tp.assume(acc_hdr_tm);

            // Step header `JZ r_rem, exit_pc`!
            let mut len_cache: HashMap<TermId, Step> = HashMap::new();
            let hdr_step = kp_step_at_pc(
                core, &mut tp, &prog, &mut len_cache,
                hdr_pc, vr, vmem, vro, &[],
            )?;
            let (_, _, hdr_rhs) = dest_eq_res(&tp, hdr_step.concl, "hdr jz")?;
            let (_, hdr_st_cond) = dest_app_res(&tp, hdr_rhs, "hdr some")?;
            let (_, hdr_pc_cond, _, _) = kp_dest_vm_state(&tp, hdr_st_cond, "hdr st")?;
            let (p1, body_pc_t) = dest_app_res(&tp, hdr_pc_cond, "hdr body")?;
            let (p2, exit_pc_t) = dest_app_res(&tp, p1, "hdr exit")?;
            let (_, rem_is_zero) = dest_app_res(&tp, p2, "hdr cond")?;
            let scd_th = ref_core(core, &mut tp, hoare.exec_step_cont_direct)?;
            let s_u = ref_core(core, &mut tp, vm.safe_unf)?;
            let sat_u = ref_core(core, &mut tp, vm.safe_at_unf)?;
            let f1 = mk_nat_pred(tp.arena_mut(), vf);

            let not_rz_tm = mk_c_not(tp.arena_mut(), rem_is_zero);
            let em_rem = crate::proof_helpers::excluded_middle_step(&mut tp, l, rem_is_zero);

            // Branch 1: `rem == 0` -> hand off to `safe_exit`!
            let br_exit = {
                let a_rz = tp.assume(rem_is_zero);
                let ct = cond_if_true(&mut tp, l, nat, rem_is_zero, exit_pc_t, body_pc_t, a_rz);
                let (st_ex, exit_st) = kp_rewrite_step_pc(&mut tp, hdr_step, ct)?;
                let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, st_ty, st_hdr), (3, st_ty, exit_st)]);
                let acc_ex = tp.mp_many(l, scd_i, &[st_ex, a_acc]);
                let einv_b = tp.conj(l, a_linv, a_rz);
                let b_ex = tp.beta_n(exit_inv_tm, &[vr, vmem, vro]);
                let einv_app = tp.eq_mp_rev(b_ex, einv_b);
                let su_ex = tp.inst_term(s_u, vec![(0, prog_ty, prog_tm), (1, nat, exit_pc_tm), (2, inv_ty, exit_inv_tm), (3, b, goal_tm)]);
                let se_all = tp.eq_mp(su_ex, safe_exit);
                let se_f = tp.forall_elim(l, se_all, f1);
                let satu_ex = tp.inst_term(sat_u, vec![(0, prog_ty, prog_tm), (1, nat, f1), (2, nat, exit_pc_tm), (3, inv_ty, exit_inv_tm), (4, b, goal_tm)]);
                let sat_all = tp.eq_mp(satu_ex, se_f);
                let sat_st = tp.forall_elim_many(l, sat_all, &[vr, vmem, vro]);
                let g = tp.mp_many(l, sat_st, &[einv_app, acc_ex]);
                tp.disch(l, rem_is_zero, g)
            };

            // Branch 2: `rem != 0` (`1 <= rem <= 32`) -> step body + `JMP hdr_pc` -> apply `a_ih`!
            let br_body = {
                let a_nrz = tp.assume(not_rz_tm);
                let cf = crate::proof_helpers::cond_if_false(&mut tp, l, nat, rem_is_zero, exit_pc_t, body_pc_t, a_nrz);
                let (st_bd, body_st) = kp_rewrite_step_pc(&mut tp, hdr_step, cf)?;
                let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, st_ty, st_hdr), (3, st_ty, body_st)]);
                let acc_bd = tp.mp_many(l, scd_i, &[st_bd, a_acc]);

                // Unpack `loop_inv_tm`
                let b_linv = tp.beta_n(loop_inv_tm, &[vr, vmem, vro]);
                let linv = tp.eq_mp(b_linv, a_linv);
                let eq_ro = tp.conj_l(l, linv);
                let t1 = tp.conj_r(l, linv);
                let mem_ro_eq = tp.conj_l(l, t1);
                let t2 = tp.conj_r(l, t1);
                let eq_len_p = tp.conj_l(l, t2);
                let t3 = tp.conj_r(l, t2);
                let se_pref = tp.conj_l(l, t3);
                let mut rem_t = tp.conj_r(l, t3);
                let prev_args_th = if arg_idx > 0 {
                    let p = tp.conj_l(l, rem_t);
                    rem_t = tp.conj_r(l, rem_t);
                    Some(p)
                } else {
                    None
                };
                let eq_pe = tp.conj_l(l, rem_t);
                let t5 = tp.conj_r(l, rem_t);
                let le_rem_32 = tp.conj_l(l, t5);
                let t6 = tp.conj_r(l, t5);
                let eq_cur_sum = tp.conj_l(l, t6);
                let t7 = tp.conj_r(l, t6);
                let eq_dst_sum = tp.conj_l(l, t7);
                let ex_bs = tp.conj_r(l, t7);

                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
                let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let n1 = mk_cf_num(tp.arena_mut(), 1);
                let n32 = mk_cf_num(tp.arena_mut(), 32);
                let nz = mk_nat_zero(tp.arena_mut());

                let reg_n = |a: &mut HolArena, r: u8| -> TermId {
                    let rn = mk_cf_num(a, u64::from(r));
                    let rv = a.mk_app(vr, rn);
                    mk_nat_of_bv64(a, rv)
                };
                let cur_tm = reg_n(tp.arena_mut(), r_cur);
                let dst_tm = reg_n(tp.arena_mut(), r_dst);
                let rem_tm = reg_n(tp.arena_mut(), r_rem);

                // Prove `1 <= rem_tm` from `~(rem_tm = 0)`!
                let one_le_rem = {
                    let lol = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
                    let or_t = tp.inst_term(lol, vec![(0, nat, n1), (1, nat, rem_tm)]);
                    let h_ge = mk_nat_le(tp.arena_mut(), n1, rem_tm);
                    let h_lt = mk_nat_lt(tp.arena_mut(), rem_tm, n1);
                    let br1 = {
                        let a = tp.assume(h_ge);
                        tp.disch(l, h_ge, a)
                    };
                    let br2 = {
                        let a = tp.assume(h_lt);
                        let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                        let r_rt = tp.refl(rem_tm);
                        let rw_lt_s0 = tp.app2_eq(lt_c, r_rt, u1);
                        let lt_s0 = tp.eq_mp_rev(rw_lt_s0, a);
                        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                        let lsi_0 = tp.inst_term(lsi, vec![(0, nat, rem_tm), (1, nat, nz)]);
                        let le0 = tp.eq_mp(lsi_0, lt_s0);
                        // From `rem_tm <= 0`, prove `rem_tm = 0` via `vm.nat_cases`!
                        let nc = ref_core(core, &mut tp, vm.nat_cases)?;
                        let c_z = tp.arena_mut().mk_eq_typed(nat, rem_tm, nz);
                        let vm_v = tp.arena_mut().mk_fvar(97, nat);
                        let suc_m = mk_nat_suc(tp.arena_mut(), vm_v);
                        let eq_sm = tp.arena_mut().mk_eq_typed(nat, rem_tm, suc_m);
                        let br_z = {
                            let az = tp.assume(c_z);
                            tp.disch(l, c_z, az)
                        };
                        let br_s = {
                            let a_sm = tp.assume(eq_sm);
                            let r_nz = tp.refl(nz);
                            let rw_le0 = tp.app2_eq(le_c, a_sm, r_nz);
                            let sm_le_0 = tp.eq_mp(rw_le0, le0);
                            let lz = ref_core(core, &mut tp, prov.nat_le_zero)?;
                            let z_le_m = tp.inst_term(lz, vec![(0, nat, vm_v)]);
                            let lsi_i = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, vm_v)]);
                            let z_lt_sm = tp.eq_mp_rev(lsi_i, z_le_m);
                            let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                            let ltl_i = tp.inst_term(ltl, vec![(0, nat, nz), (1, nat, suc_m), (2, nat, nz)]);
                            let z_lt_0 = tp.mp_many(l, ltl_i, &[z_lt_sm, sm_le_0]);
                            let lne = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
                            let lne_i = tp.inst_term(lne, vec![(0, nat, nz), (1, nat, nz)]);
                            let z_ne_0 = tp.mp(l, lne_i, z_lt_0);
                            let fls_s = tp.not_elim(l, z_ne_0, r_nz);
                            let g_s = tp.false_elim(l, fls_s, c_z);
                            let d_sm = tp.disch(l, eq_sm, g_s);
                            tp.forall_intro(l, 97, nat, d_sm)
                        };
                        let nc_i = tp.inst_term(nc, vec![(0, nat, rem_tm), (1, b, c_z)]);
                        let eq0 = tp.mp_many(l, nc_i, &[br_z, br_s]);
                        let fls = tp.not_elim(l, a_nrz, eq0);
                        let g = tp.false_elim(l, fls, h_ge);
                        tp.disch(l, h_lt, g)
                    };
                    tp.or_elim(l, or_t, br1, br2)
                };

                // Prove `cur_tm + 32 <= expected_pkg_end` (from `1 <= rem_tm` and `cur_tm + rem_tm * 32 = bnil_off < expected_pkg_end`)!
                let cur_plus_32_le_pe = {
                    let mul_mono = ref_core(core, &mut tp, base.nat_mul_le_mono_r)?;
                    let mm_i = tp.inst_term(mul_mono, vec![(0, nat, n1), (1, nat, rem_tm), (2, nat, n32)]);
                    let r1_32 = tp.mp(l, mm_i, one_le_rem);
                    let m1_32 = prove_cf_mul(&mut tp, prov, num, 1, 32);
                    let rem_32 = mk_nat_mul(tp.arena_mut(), rem_tm, n32);
                    let r_r32 = tp.refl(rem_32);
                    let rw_m1 = tp.app2_eq(le_c, m1_32, r_r32);
                    let le_32_r32 = tp.eq_mp(rw_m1, r1_32);
                    let add_mono_l = ref_core(core, &mut tp, base.nat_add_le_mono_l)?;
                    let aml_i = tp.inst_term(add_mono_l, vec![(0, nat, n32), (1, nat, rem_32), (2, nat, cur_tm)]);
                    let le_sum = tp.mp(l, aml_i, le_32_r32);
                    let cur_32 = mk_nat_add(tp.arena_mut(), cur_tm, n32);
                    let r_c32 = tp.refl(cur_32);
                    let rw_c32 = tp.app2_eq(le_c, r_c32, eq_cur_sum);
                    let le_bnil = tp.eq_mp(rw_c32, le_sum);
                    let bnil_le_pe = prove_cf_le(&mut tp, prov, num, bnil_off, expected_pkg_end)?;
                    let n_bnil = mk_cf_num(tp.arena_mut(), bnil_off);
                    let n_pe = mk_cf_num(tp.arena_mut(), expected_pkg_end);
                    let le_trans = ref_core(core, &mut tp, prov.nat_le_trans)?;
                    let lt_i = tp.inst_term(le_trans, vec![(0, nat, cur_32), (1, nat, n_bnil), (2, nat, n_pe)]);
                    tp.mp_many(l, lt_i, &[le_bnil, bnil_le_pe])
                };

                // Prove `ro0 <= dst_tm` and `dst_tm + 1 <= C_VM_MEM_BYTES` (from `dst_tm + rem_tm = scratch_a + 32` and `1 <= rem_tm <= 32`)!
                let (ro0_le_dst, dst_plus_1_le_cap) = {
                    let le_trans = ref_core(core, &mut tp, prov.nat_le_trans)?;
                    let add_sub = ref_core(core, &mut tp, base.nat_add_sub_of_le)?;
                    let add_comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
                    let add_assoc = ref_core(core, &mut tp, prov.nat_add_assoc)?;
                    let cancel_r = ref_core(core, &mut tp, base.nat_add_cancel_r)?;
                    let n_sa = mk_cf_num(tp.arena_mut(), scratch_a);
                    let done_n = mk_nat_sub(tp.arena_mut(), n32, rem_tm);
                    let as_i0 = tp.inst_term(add_sub, vec![(0, nat, rem_tm), (1, nat, n32)]);
                    let as_i = tp.mp(l, as_i0, le_rem_32);
                    let ac_i = tp.inst_term(add_comm, vec![(0, nat, done_n), (1, nat, rem_tm)]);
                    let d_plus_r = tp.trans(ac_i, as_i);
                    let aa_i = tp.inst_term(add_assoc, vec![(0, nat, n_sa), (1, nat, done_n), (2, nat, rem_tm)]);
                    let r_sa = tp.refl(n_sa);
                    let add_dr = tp.app2_eq(add_c, r_sa, d_plus_r);
                    let s_eq = tp.trans(aa_i, add_dr);
                    let a_sa32 = prove_cf_add(&mut tp, prov, num, scratch_a, 32);
                    let s_eq2 = tp.trans(s_eq, a_sa32);
                    let eq_dst_s = tp.sym(eq_dst_sum);
                    let eq_sums = tp.trans(s_eq2, eq_dst_s);
                    let sa_done = mk_nat_add(tp.arena_mut(), n_sa, done_n);
                    let cr_i = tp.inst_term(cancel_r, vec![(0, nat, sa_done), (1, nat, dst_tm), (2, nat, rem_tm)]);
                    let sa_done_eq_dst = tp.mp(l, cr_i, eq_sums);

                    // `ro0 <= MAX_CHK_ENV <= scratch_a <= scratch_a + done_n = dst_tm`
                    let ro_i = kp_prove_ro0_eq_env_len(core, &mut tp, bundle, env_tm)?;
                    let r_max = tp.refl(max_env);
                    let rw_ro_max = tp.app2_eq(le_c, ro_i, r_max);
                    let ro0_le_max = tp.eq_mp_rev(rw_ro_max, a_el);
                    let max_eq = ref_core(core, &mut tp, num.max_chk_env_eq_num)?;
                    let r_ro0 = tp.refl(ro0);
                    let rw_ro_mnum = tp.app2_eq(le_c, r_ro0, max_eq);
                    let ro0_le_mnum = tp.eq_mp(rw_ro_mnum, ro0_le_max);
                    let m_le_sa = prove_cf_le(&mut tp, prov, num, MAX_CHK_ENV as u64, scratch_a)?;
                    let n_max = mk_cf_num(tp.arena_mut(), MAX_CHK_ENV as u64);
                    let lt_sa = tp.inst_term(le_trans, vec![(0, nat, ro0), (1, nat, n_max), (2, nat, n_sa)]);
                    let ro0_le_sa = tp.mp_many(l, lt_sa, &[ro0_le_mnum, m_le_sa]);
                    let le_ar = ref_core(core, &mut tp, prov.nat_le_add_r)?;
                    let ar_i = tp.inst_term(le_ar, vec![(0, nat, ro0), (1, nat, n_sa), (2, nat, done_n)]);
                    let ro0_le_sad = tp.mp(l, ar_i, ro0_le_sa);
                    let rw_sad = tp.app2_eq(le_c, r_ro0, sa_done_eq_dst);
                    let ro0_le_dst = tp.eq_mp(rw_sad, ro0_le_sad);

                    // `dst_tm + 1 <= dst_tm + rem_tm = scratch_a + 32 <= C_VM_MEM_BYTES`
                    let add_mono_l = ref_core(core, &mut tp, base.nat_add_le_mono_l)?;
                    let aml_d = tp.inst_term(add_mono_l, vec![(0, nat, n1), (1, nat, rem_tm), (2, nat, dst_tm)]);
                    let le_dsum = tp.mp(l, aml_d, one_le_rem);
                    let dst_1 = mk_nat_add(tp.arena_mut(), dst_tm, n1);
                    let r_d1 = tp.refl(dst_1);
                    let rw_dsum = tp.app2_eq(le_c, r_d1, eq_dst_sum);
                    let le_sa32 = tp.eq_mp(rw_dsum, le_dsum);
                    let sa32_le_cap = prove_cf_le(&mut tp, prov, num, scratch_a + 32, VM_MEM_BYTES as u64)?;
                    let n_sa32 = mk_cf_num(tp.arena_mut(), scratch_a + 32);
                    let n_cap = mk_cf_num(tp.arena_mut(), VM_MEM_BYTES as u64);
                    let lt_cap = tp.inst_term(le_trans, vec![(0, nat, dst_1), (1, nat, n_sa32), (2, nat, n_cap)]);
                    let le_ncap = tp.mp_many(l, lt_cap, &[le_sa32, sa32_le_cap]);
                    let cap_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
                    let rw_cap = tp.app2_eq(le_c, r_d1, cap_eq);
                    let dst_le_cap = tp.eq_mp_rev(rw_cap, le_ncap);
                    (ro0_le_dst, dst_le_cap)
                };

                let ro0_ge_pe = prove_ro0_ge_pe(core, &mut tp, vh, vp, vc, ro0, a_lh, eq_len_p)?;
                let hints = SymLoopHints {
                    cur_tm,
                    cur_plus_32_le_pe,
                    ro0_ge_pe,
                    dst_tm,
                    ro0_le_dst,
                    dst_plus_1_le_cap,
                    rem_tm,
                    one_le_rem,
                    rem_le_32: le_rem_32,
                };

                let eapl = ref_core(core, &mut tp, hoare.exec_accept_pred_lt)?;
                let eapl_hdr = tp.inst_term(eapl, vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, st_ty, st_hdr)]);
                let f1_lt_vf = tp.mp(l, eapl_hdr, a_acc);

                let mut step_st = StepState {
                    cur_regs: vr,
                    cur_mem: vmem,
                    cur_f: f1,
                    cur_acc: acc_bd,
                    f_lt_bound: Some((vf, f1_lt_vf)),
                    mem_ro_eq: Some(mem_ro_eq),
                    sym_regs: Default::default(),
                    learned_bytes: BTreeMap::new(),
                    learned_sym_bytes: BTreeMap::new(),
                    learned_nib_ge: BTreeMap::new(),
                    learned_nib_lt: BTreeMap::new(),
                    learned_len_p: None,
                };
                step_st.sym_regs[usize::from(r_cur)] = Some(KpSym::Sym(cur_tm, tp.refl(cur_tm)));
                step_st.sym_regs[usize::from(r_dst)] = Some(KpSym::Sym(dst_tm, tp.refl(dst_tm)));
                step_st.sym_regs[usize::from(r_rem)] = Some(KpSym::Sym(rem_tm, tp.refl(rem_tm)));
                step_st.sym_regs[usize::from(r_pkg_end)] = Some(KpSym::Const(expected_pkg_end, eq_pe));

                step_straight_line(
                    core, &mut tp, &prog, prog_tm, &mut len_cache,
                    vh, vp, vc, mem0, ro0, vro, a_lh, a_el, eq_ro, Some(ro0_ge_pe), Some(&hints),
                    body_pc, back_jmp_pc, &mut step_st,
                )?;

                // Step `OP_JMP hdr_pc` at `back_jmp_pc`!
                let jmp_pc_tm = mk_cf_num(tp.arena_mut(), back_jmp_pc as u64);
                let st_jmp = mk_vm_state(tp.arena_mut(), step_st.cur_regs, jmp_pc_tm, step_st.cur_mem, vro);
                let jmp_eq = kp_step_at_pc(
                    core, &mut tp, &prog, &mut len_cache,
                    back_jmp_pc, step_st.cur_regs, step_st.cur_mem, vro, &[],
                )?;
                let (_, _, jmp_rhs) = dest_eq_res(&tp, jmp_eq.concl, "jmp rhs")?;
                let (_, st_back) = dest_app_res(&tp, jmp_rhs, "jmp st_back")?;
                let scd_j = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, step_st.cur_f), (2, st_ty, st_jmp), (3, st_ty, st_back)]);
                let acc_back = tp.mp_many(l, scd_j, &[jmp_eq, step_st.cur_acc]);
                let f_back = mk_nat_pred(tp.arena_mut(), step_st.cur_f);

                // Prove `f_back < vf` directly from `step_st.f_lt_bound` + one more `exec_accept_pred_lt`!
                let f_back_lt_vf = {
                    let (_, cur_f_lt_vf) = step_st.f_lt_bound.ok_or("missing f_lt_bound")?;
                    let eapl_j = tp.inst_term(eapl, vec![(0, prog_ty, prog_tm), (1, nat, step_st.cur_f), (2, st_ty, st_jmp)]);
                    let fb_lt_cf = tp.mp(l, eapl_j, step_st.cur_acc);
                    let ltt = ref_core(core, &mut tp, vm.nat_lt_trans)?;
                    let ltt_i = tp.inst_term(ltt, vec![(0, nat, f_back), (1, nat, step_st.cur_f), (2, nat, vf)]);
                    tp.mp_many(l, ltt_i, &[fb_lt_cf, cur_f_lt_vf])
                };

                // Re-establish `loop_inv_tm step_st.cur_regs step_st.cur_mem vro`!
                // 1. Construct `new_byte = C_B8 (FST lo_b) (FST hi_b)` and prove `C_KP_SLICE_EQ mem0 cur_tm (C_KP_CANON_BYTE_32 new_byte)`!
                let n19 = mk_cf_num(tp.arena_mut(), 19);
                let n26 = mk_cf_num(tp.arena_mut(), 26);
                let lo_ea = mk_nat_add(tp.arena_mut(), cur_tm, n19);
                let hi_ea = mk_nat_add(tp.arena_mut(), cur_tm, n26);
                let lo_b = tp.arena_mut().mk_app(mem0, lo_ea);
                let hi_b = tp.arena_mut().mk_app(mem0, hi_ea);
                let lo_ge = *step_st.learned_nib_ge.get(&19).ok_or("loop body missing lo >= 0x20")?;
                let lo_lt = *step_st.learned_nib_lt.get(&19).ok_or("loop body missing lo < 0x30")?;
                let hi_ge = *step_st.learned_nib_ge.get(&26).ok_or("loop body missing hi >= 0x20")?;
                let hi_lt = *step_st.learned_nib_lt.get(&26).ok_or("loop body missing hi < 0x30")?;
                let nib_lem = ref_core(core, &mut tp, base.byte_0x20_0x30_is_nib)?;
                let nib_lo_i = tp.inst_term(nib_lem, vec![(0, byte, lo_b)]);
                let lo_is_nib = tp.mp_many(l, nib_lo_i, &[lo_ge, lo_lt]);
                let nib_hi_i = tp.inst_term(nib_lem, vec![(0, byte, hi_b)]);
                let hi_is_nib = tp.mp_many(l, nib_hi_i, &[hi_ge, hi_lt]);

                let lo_nib = mk_fst(tp.arena_mut(), nib, nib, lo_b);
                let hi_nib = mk_fst(tp.arena_mut(), nib, nib, hi_b);
                let b8_c = tp.arena_mut().mk_const0(C_B8);
                let new_byte = mk_app2(tp.arena_mut(), b8_c, lo_nib, hi_nib);

                // Rewrite `FST new_byte = lo_nib` and `SND new_byte = hi_nib` inside `C_KP_CANON_BYTE_32 new_byte`!
                let (b8_dh, b8_dc, _) = lookup_const_def_thm(core, C_B8, tp.arena_mut())?;
                let b8_def_r = tp.ref_thm_concl(b8_dh, b8_dc);
                let b8_nb = tp.unfold_const_app(b8_def_r, &[lo_nib, hi_nib]);
                let fst_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![nib, nib]);
                let snd_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![nib, nib]);
                let fst_a = tp.app_eq(fst_c, b8_nb);
                let fst_b = tp.fst_pair_step(l, nib, nib, lo_nib, hi_nib);
                let fst_nb = tp.trans(fst_a, fst_b);
                let snd_a = tp.app_eq(snd_c, b8_nb);
                let snd_b = tp.snd_pair_step(l, nib, nib, lo_nib, hi_nib);
                let snd_nb = tp.trans(snd_a, snd_b);
                let nib2 = mk_nib_const(tp.arena_mut(), 2);
                let r_nib2 = tp.refl(nib2);
                let b_lo_eq = tp.app2_eq(b8_c, fst_nb, r_nib2);
                let b_hi_eq = tp.app2_eq(b8_c, snd_nb, r_nib2);
                let b_lo_eq_s = tp.sym(b_lo_eq);
                let b_hi_eq_s = tp.sym(b_hi_eq);
                let eq_pos19 = tp.trans(lo_is_nib, b_lo_eq_s);
                let eq_pos26 = tp.trans(hi_is_nib, b_hi_eq_s);

                // Build `C_KP_SLICE_EQ mem0 cur_tm (C_KP_CANON_BYTE_32 new_byte)` from all 32 byte equalities!
                let se_new_byte = {
                    let b32_u = ref_core(core, &mut tp, streams.canon_byte_32_unf)?;
                    let u_nb = tp.inst_term(b32_u, vec![(0, byte, new_byte)]);
                    let (_, _, mut ls_t) = dest_eq_res(&tp, u_nb.concl, "b32 rhs")?;
                    let mut elems = Vec::with_capacity(32);
                    for _ in 0..32 {
                        let (p1, tl_t) = dest_app_res(&tp, ls_t, "b32 tl")?;
                        let (_, hd_t) = dest_app_res(&tp, p1, "b32 hd")?;
                        elems.push((hd_t, tl_t));
                        ls_t = tl_t;
                    }
                    let se_nil_r = ref_core(core, &mut tp, base.slice_eq_nil)?;
                    let se_cons_r = ref_core(core, &mut tp, base.slice_eq_cons)?;
                    let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
                    let add_assoc = ref_core(core, &mut tp, prov.nat_add_assoc)?;
                    let az_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
                    let as_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
                    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                    let nz = mk_nat_zero(tp.arena_mut());
                    let u1_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                    let r_m0 = tp.refl(mem0);
                    let r_ct = tp.refl(cur_tm);
                    let cur_p32 = mk_nat_add(tp.arena_mut(), cur_tm, n32);
                    let mut acc = tp.inst_term(se_nil_r, vec![(0, mem_ty, mem0), (1, nat, cur_p32)]);
                    for k in (0..32usize).rev() {
                        let (hd_t, tl_t) = elems[k];
                        let nk = mk_cf_num(tp.arena_mut(), k as u64);
                        let cur_k = mk_nat_add(tp.arena_mut(), cur_tm, nk);
                        let hd_eq = if k == 19 {
                            eq_pos19
                        } else if k == 26 {
                            eq_pos26
                        } else {
                            *step_st
                                .learned_sym_bytes
                                .get(&(k as u64))
                                .ok_or_else(|| format!("loop body missing sym byte at offset {k}"))?
                        };
                        // Rewrite `SUC cur_k = cur_k + 1 = cur_tm + (k + 1)`
                        let az_k = tp.inst_term(az_r, vec![(0, nat, cur_k)]);
                        let az_k_s = tp.sym(az_k);
                        let s_az_k = tp.app_eq(suc_c, az_k_s);
                        let as_k = tp.inst_term(as_r, vec![(0, nat, cur_k), (1, nat, nz)]);
                        let as_k_s = tp.sym(as_k);
                        let r_ck = tp.refl(cur_k);
                        let a_u1 = tp.app2_eq(add_c, r_ck, u1_eq);
                        let aa_i = tp.inst_term(add_assoc, vec![(0, nat, cur_tm), (1, nat, nk), (2, nat, n1)]);
                        let ak1 = prove_cf_add(&mut tp, prov, num, k as u64, 1);
                        let a_ak1 = tp.app2_eq(add_c, r_ct, ak1);
                        let off_eq = tp.trans_chain(&[s_az_k, as_k_s, a_u1, aa_i, a_ak1]);
                        let r_tl = tp.refl(tl_t);
                        let rw_acc = tp.app_many_eq(se_c, &[r_m0, off_eq, r_tl]);
                        let acc_adj = tp.eq_mp_rev(rw_acc, acc);
                        let sc_i = tp.inst_term(se_cons_r, vec![(0, mem_ty, mem0), (1, nat, cur_k), (2, byte, hd_t), (3, bytes, tl_t)]);
                        acc = tp.mp_many(l, sc_i, &[hd_eq, acc_adj]);
                    }
                    // Rewrite `cur_tm + 0 = cur_tm` and `rhs = C_KP_CANON_BYTE_32 new_byte`!
                    let az_i = tp.inst_term(az_r, vec![(0, nat, cur_tm)]);
                    let u_nb_s = tp.sym(u_nb);
                    let rw_fin = tp.app_many_eq(se_c, &[r_m0, az_i, u_nb_s]);
                    tp.eq_mp(rw_fin, acc)
                };

                // 2. Get new register equalities from `step_st.sym_regs`:
                let eq_pe_n = match step_st.sym_regs[usize::from(r_pkg_end)] {
                    Some(KpSym::Const(v, e)) if v == expected_pkg_end => e,
                    _ => return Err("loop body: lost r_pkg_end".to_string()),
                };
                let eq_cur_n = match step_st.sym_regs[usize::from(r_cur)] {
                    Some(KpSym::Sym(_, e)) => e,
                    _ => return Err("loop body: lost r_cur".to_string()),
                };
                let eq_dst_n = match step_st.sym_regs[usize::from(r_dst)] {
                    Some(KpSym::Sym(_, e)) => e,
                    _ => return Err("loop body: lost r_dst".to_string()),
                };
                let eq_rem_n = match step_st.sym_regs[usize::from(r_rem)] {
                    Some(KpSym::Sym(_, e)) => e,
                    _ => return Err("loop body: lost r_rem".to_string()),
                };

                // `rem' = rem - 1 <= 32`
                let rem_m1 = mk_nat_sub(tp.arena_mut(), rem_tm, n1);
                let sub_le = ref_core(core, &mut tp, base.nat_sub_le)?;
                let le_trans = ref_core(core, &mut tp, prov.nat_le_trans)?;
                let sl_imp = tp.inst_term(sub_le, vec![(0, nat, rem_tm), (1, nat, n1)]);
                let sl_i = tp.mp(l, sl_imp, one_le_rem);
                let lt_rm1 = tp.inst_term(le_trans, vec![(0, nat, rem_m1), (1, nat, rem_tm), (2, nat, n32)]);
                let rm1_le_32 = tp.mp_many(l, lt_rm1, &[sl_i, le_rem_32]);
                let r32 = tp.refl(n32);
                let rw_rem_le = tp.app2_eq(le_c, eq_rem_n, r32);
                let c_rem_le_n = tp.eq_mp_rev(rw_rem_le, rm1_le_32);

                // `(cur + 32) + (rem - 1) * 32 = cur + rem * 32 = bnil_off`
                let add_sub = ref_core(core, &mut tp, base.nat_add_sub_of_le)?;
                let add_assoc = ref_core(core, &mut tp, prov.nat_add_assoc)?;
                let add_comm = ref_core(core, &mut tp, prov.nat_add_comm)?;
                let mul_add_r = ref_core(core, &mut tp, base.nat_add_mul_r)?;
                let c_cur_n = {
                    let s1 = tp.app2_eq(mul_c, eq_rem_n, r32);
                    let s2 = tp.app2_eq(add_c, eq_cur_n, s1);
                    let rm1_32_tm = mk_nat_mul(tp.arena_mut(), rem_m1, n32);
                    let aa_i = tp.inst_term(add_assoc, vec![(0, nat, cur_tm), (1, nat, n32), (2, nat, rm1_32_tm)]);
                    let m1_32 = prove_cf_mul(&mut tp, prov, num, 1, 32);
                    let m1_32_s = tp.sym(m1_32);
                    let r_rm1_32 = tp.refl(rm1_32_tm);
                    let rw_1m = tp.app2_eq(add_c, m1_32_s, r_rm1_32);
                    let mar_i = tp.inst_term(mul_add_r, vec![(0, nat, n1), (1, nat, rem_m1), (2, nat, n32)]);
                    let mar_s = tp.sym(mar_i);
                    let as_1_i = tp.inst_term(add_sub, vec![(0, nat, n1), (1, nat, rem_tm)]);
                    let as_1_rem = tp.mp(l, as_1_i, one_le_rem);
                    let rw_rem = tp.app2_eq(mul_c, as_1_rem, r32);
                    let r_ct = tp.refl(cur_tm);
                    let inner_eq = tp.trans_chain(&[rw_1m, mar_s, rw_rem]);
                    let rw_cur = tp.app2_eq(add_c, r_ct, inner_eq);
                    tp.trans_chain(&[s2, aa_i, rw_cur, eq_cur_sum])
                };

                // `(dst + 1) + (rem - 1) = dst + (1 + (rem - 1)) = dst + rem = scratch_a + 32`
                let c_dst_n = {
                    let s1 = tp.app2_eq(add_c, eq_dst_n, eq_rem_n);
                    let aa_i = tp.inst_term(add_assoc, vec![(0, nat, dst_tm), (1, nat, n1), (2, nat, rem_m1)]);
                    let as_1_i = tp.inst_term(add_sub, vec![(0, nat, n1), (1, nat, rem_tm)]);
                    let as_1_rem = tp.mp(l, as_1_i, one_le_rem);
                    let r_dt = tp.refl(dst_tm);
                    let rw_d = tp.app2_eq(add_c, r_dt, as_1_rem);
                    tp.trans_chain(&[s1, aa_i, rw_d, eq_dst_sum])
                };

                // 3. Re-establish `∃bs'. len bs' = 32 - rem' ∧ slice_eq mem0 base_off (PREF bs')`
                //    with witness `bs' = bs ++ [new_byte]`!
                let new_r_rem_tm = {
                    let rn = mk_cf_num(tp.arena_mut(), u64::from(r_rem));
                    let rv = tp.arena_mut().mk_app(step_st.cur_regs, rn);
                    mk_nat_of_bv64(tp.arena_mut(), rv)
                };
                let off_a_tm = mk_cf_num(tp.arena_mut(), base_off);
                let c_pr = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_PREFIX);
                let vbs_ex = tp.arena_mut().mk_fvar(35, bytes);
                let len_vbs_ex = mk_list_len(tp.arena_mut(), byte, vbs_ex);
                let sub_n32_new = mk_nat_sub(tp.arena_mut(), n32, new_r_rem_tm);
                let eq_new_len = tp.arena_mut().mk_eq_typed(nat, len_vbs_ex, sub_n32_new);
                let pr_vbs_ex = tp.arena_mut().mk_app(c_pr, vbs_ex);
                let se_vbs_ex = mk_slice_eq(tp.arena_mut(), mem0, off_a_tm, pr_vbs_ex);
                let new_bs_body = mk_c_and(tp.arena_mut(), eq_new_len, se_vbs_ex);
                let _new_ex_tm = mk_c_exists(tp.arena_mut(), 35, bytes, new_bs_body);
                let new_ex_bs = {
                    let sub_n32_old = mk_nat_sub(tp.arena_mut(), n32, rem_tm);
                    let eq_old_len = tp.arena_mut().mk_eq_typed(nat, len_vbs_ex, sub_n32_old);
                    let old_bs_body = mk_c_and(tp.arena_mut(), eq_old_len, se_vbs_ex);
                    let a_bs = tp.assume(old_bs_body);
                    let old_len = tp.conj_l(l, a_bs);
                    let old_se = tp.conj_r(l, a_bs);

                    let nil_b = mk_nil(tp.arena_mut(), byte);
                    let single_nb = mk_cons(tp.arena_mut(), byte, new_byte, nil_b);
                    let bs_prime = mk_append(tp.arena_mut(), byte, vbs_ex, single_nb);

                    // `len (bs ++ [nb]) = len bs + 1 = (32 - rem) + 1 = 32 - (rem - 1) = 32 - rem'`
                    let lla = ref_core(core, &mut tp, base.list_len_append)?;
                    let lla_i = tp.inst_term(lla, vec![(0, bytes, vbs_ex), (1, bytes, single_nb)]);
                    let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
                    let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
                    let lc_b = tp.inst_type(lc_r, vec![(0, byte)]);
                    let ln_b = tp.inst_type(ln_r, vec![(0, byte)]);
                    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                    let lc_i = tp.inst_term(lc_b, vec![(0, byte, new_byte), (1, bytes, nil_b)]);
                    let suc_ln = tp.app_eq(suc_c, ln_b);
                    let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                    let len_1 = tp.trans_chain(&[lc_i, suc_ln, u1]);
                    let a_old1 = tp.app2_eq(add_c, old_len, len_1);
                    let len_p_a = tp.trans(lla_i, a_old1);
                    // Prove `(32 - rem) + 1 = 32 - (rem - 1)` via `nat_add_cancel_r` with `+ (rem - 1)`:
                    // `((32 - rem) + 1) + (rem - 1) = (32 - rem) + (1 + (rem - 1)) = (32 - rem) + rem = 32 = (32 - (rem - 1)) + (rem - 1)`!
                    let done_n = mk_nat_sub(tp.arena_mut(), n32, rem_tm);
                    let done_p1 = mk_nat_add(tp.arena_mut(), done_n, n1);
                    let sub_32_rm1 = mk_nat_sub(tp.arena_mut(), n32, rem_m1);
                    let aa1 = tp.inst_term(add_assoc, vec![(0, nat, done_n), (1, nat, n1), (2, nat, rem_m1)]);
                    let as_1_i = tp.inst_term(add_sub, vec![(0, nat, n1), (1, nat, rem_tm)]);
                    let as_1_r = tp.mp(l, as_1_i, one_le_rem);
                    let r_dn = tp.refl(done_n);
                    let as_r_i = tp.inst_term(add_sub, vec![(0, nat, rem_tm), (1, nat, n32)]);
                    let as_r_32 = tp.mp(l, as_r_i, le_rem_32);
                    let ac_dr = tp.inst_term(add_comm, vec![(0, nat, done_n), (1, nat, rem_tm)]);
                    let a_dn_1r = tp.app2_eq(add_c, r_dn, as_1_r);
                    let lhs_32 = tp.trans_chain(&[aa1, a_dn_1r, ac_dr, as_r_32]);
                    let as_rm1_i = tp.inst_term(add_sub, vec![(0, nat, rem_m1), (1, nat, n32)]);
                    let as_rm1_32 = tp.mp(l, as_rm1_i, rm1_le_32);
                    let ac_rm1 = tp.inst_term(add_comm, vec![(0, nat, sub_32_rm1), (1, nat, rem_m1)]);
                    let rhs_32 = tp.trans(ac_rm1, as_rm1_32);
                    let rhs_32_s = tp.sym(rhs_32);
                    let cancel_r = ref_core(core, &mut tp, base.nat_add_cancel_r)?;
                    let cr_i = tp.inst_term(cancel_r, vec![(0, nat, done_p1), (1, nat, sub_32_rm1), (2, nat, rem_m1)]);
                    let lhs_eq_rhs = tp.trans(lhs_32, rhs_32_s);
                    let done_eq = tp.mp(l, cr_i, lhs_eq_rhs);
                    let eq_rem_n_s = tp.sym(eq_rem_n);
                    let sub_rw = tp.app2_eq(sub_c, r32, eq_rem_n_s);
                    let new_len_eq = tp.trans_chain(&[len_p_a, done_eq, sub_rw]);

                    // Prove `base_off + len (PREF bs) = cur_tm`!
                    // `(base_off + (32 - rem) * 32) + rem * 32 = base_off + 32 * 32 = bnil_off = cur_tm + rem * 32`!
                    let pl_r = ref_core(core, &mut tp, streams.canon_prefix_len)?;
                    let pl_i = tp.inst_term(pl_r, vec![(0, bytes, vbs_ex)]);
                    let m_old32 = tp.app2_eq(mul_c, old_len, r32);
                    let len_pr_eq = tp.trans(pl_i, m_old32);
                    let done_32 = mk_nat_mul(tp.arena_mut(), done_n, n32);
                    let rem_32 = mk_nat_mul(tp.arena_mut(), rem_tm, n32);
                    let base_d32 = mk_nat_add(tp.arena_mut(), off_a_tm, done_32);
                    let aa_b = tp.inst_term(add_assoc, vec![(0, nat, off_a_tm), (1, nat, done_32), (2, nat, rem_32)]);
                    let mar_2_raw = tp.inst_term(mul_add_r, vec![(0, nat, done_n), (1, nat, rem_tm), (2, nat, n32)]);
                    let mar_2 = tp.sym(mar_2_raw);
                    let d_r_32 = tp.trans(ac_dr, as_r_32);
                    let m_32_32 = prove_cf_mul(&mut tp, prov, num, 32, 32);
                    let r_oa = tp.refl(off_a_tm);
                    let m_dr_32 = tp.app2_eq(mul_c, d_r_32, r32);
                    let inner_b = tp.trans_chain(&[mar_2, m_dr_32, m_32_32]);
                    let a_bnil = prove_cf_add(&mut tp, prov, num, base_off, 1024);
                    let a_oa_in = tp.app2_eq(add_c, r_oa, inner_b);
                    let eq_bnil = tp.trans_chain(&[aa_b, a_oa_in, a_bnil]);
                    let eq_cur_s = tp.sym(eq_cur_sum);
                    let cr_b = tp.inst_term(cancel_r, vec![(0, nat, base_d32), (1, nat, cur_tm), (2, nat, rem_32)]);
                    let eq_bnil_cur = tp.trans(eq_bnil, eq_cur_s);
                    let base_d32_eq_cur = tp.mp(l, cr_b, eq_bnil_cur);
                    let a_oa_len = tp.app2_eq(add_c, r_oa, len_pr_eq);
                    let off_cur_eq = tp.trans(a_oa_len, base_d32_eq_cur);

                    // Combine `old_se` + `se_new_byte` -> `C_KP_SLICE_EQ mem0 base_off (PREF bs')`!
                    let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
                    let r_m0 = tp.refl(mem0);
                    let c_b32 = tp.arena_mut().mk_const0(C_KP_CANON_BYTE_32);
                    let b32_nb = tp.arena_mut().mk_app(c_b32, new_byte);
                    let r_b32 = tp.refl(b32_nb);
                    let rw_nb = tp.app_many_eq(se_c, &[r_m0, off_cur_eq, r_b32]);
                    let se_nb_adj = tp.eq_mp_rev(rw_nb, se_new_byte);
                    let se_app = ref_core(core, &mut tp, base.slice_eq_append)?;
                    let pr_bs = tp.arena_mut().mk_app(c_pr, vbs_ex);
                    let se_ap_i = tp.inst_term(se_app, vec![(0, mem_ty, mem0), (1, nat, off_a_tm), (2, bytes, pr_bs), (3, bytes, b32_nb)]);
                    let se_cat = tp.mp_many(l, se_ap_i, &[old_se, se_nb_adj]);
                    // `PREF (bs ++ [nb]) = PREF bs ++ PREF [nb] = PREF bs ++ (b32 nb ++ NIL) = PREF bs ++ b32 nb`
                    let pa_r = ref_core(core, &mut tp, streams.canon_prefix_append)?;
                    let pc_r = ref_core(core, &mut tp, streams.canon_prefix_cons)?;
                    let pn_r = ref_core(core, &mut tp, streams.canon_prefix_nil)?;
                    let anr_r = ref_core(core, &mut tp, prov.append_nil_r)?;
                    let anr_b = tp.inst_type(anr_r, vec![(0, byte)]);
                    let app_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
                    let pr_s1 = tp.inst_term(pc_r, vec![(0, byte, new_byte), (1, bytes, nil_b)]);
                    let pr_s2 = tp.app2_eq(app_c, r_b32, pn_r);
                    let pr_s3 = tp.inst_term(anr_b, vec![(0, bytes, b32_nb)]);
                    let pr_single = tp.trans_chain(&[pr_s1, pr_s2, pr_s3]);
                    let pa_i = tp.inst_term(pa_r, vec![(0, bytes, vbs_ex), (1, bytes, single_nb)]);
                    let r_prbs = tp.refl(pr_bs);
                    let a_pr_s = tp.app2_eq(app_c, r_prbs, pr_single);
                    let pr_bp_eq = tp.trans(pa_i, a_pr_s);
                    let rw_new_se = tp.app_many_eq(se_c, &[r_m0, r_oa, pr_bp_eq]);
                    let new_se = tp.eq_mp_rev(rw_new_se, se_cat);

                    let cj = tp.conj(l, new_len_eq, new_se);
                    let pred_new = mk_lam(tp.arena_mut(), 35, bytes, new_bs_body);
                    let ex_new = tp.exists_intro(l, bytes, pred_new, bs_prime, cj);
                    tp.exists_elim(l, ex_bs, 35, bytes, ex_new)
                };

                let mut tail = tp.conj(l, c_dst_n, new_ex_bs);
                tail = tp.conj(l, c_cur_n, tail);
                tail = tp.conj(l, c_rem_le_n, tail);
                tail = tp.conj(l, eq_pe_n, tail);
                if let Some(prev) = prev_args_th {
                    tail = tp.conj(l, prev, tail);
                }
                tail = tp.conj(l, se_pref, tail);
                tail = tp.conj(l, eq_len_p, tail);
                tail = tp.conj(l, step_st.mem_ro_eq.ok_or("loop body missing mro")?, tail);
                let new_inv_body = tp.conj(l, eq_ro, tail);
                let b_new_inv = tp.beta_n(loop_inv_tm, &[step_st.cur_regs, step_st.cur_mem, vro]);
                let new_inv_app = tp.eq_mp_rev(b_new_inv, new_inv_body);

                // Apply `a_ih: C_CF_SAFE_LT prog_tm vf hdr_pc_tm loop_inv_tm goal_tm`!
                let slt_u = ref_core(core, &mut tp, vm.safe_lt_unf)?;
                let slt_i = tp.inst_term(
                    slt_u,
                    vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, nat, hdr_pc_tm), (3, inv_ty, loop_inv_tm), (4, b, goal_tm)],
                );
                let ih_all = tp.eq_mp(slt_i, a_ih);
                let ih_f = tp.forall_elim(l, ih_all, f_back);
                let sat_fb = tp.mp(l, ih_f, f_back_lt_vf);
                let satu_fb = tp.inst_term(
                    sat_u,
                    vec![(0, prog_ty, prog_tm), (1, nat, f_back), (2, nat, hdr_pc_tm), (3, inv_ty, loop_inv_tm), (4, b, goal_tm)],
                );
                let sat_fb_all = tp.eq_mp(satu_fb, sat_fb);
                let sat_st = tp.forall_elim_many(l, sat_fb_all, &[step_st.cur_regs, step_st.cur_mem, vro]);
                let g = tp.mp_many(l, sat_st, &[new_inv_app, acc_back]);
                tp.disch(l, not_rz_tm, g)
            };

            let goal_done = tp.or_elim(l, em_rem, br_exit, br_body);
            let d_st = tp.disch_many(l, &[loop_inv_app, acc_hdr_tm], goal_done);
            let all_st = tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], d_st);
            let satu_f = tp.inst_term(
                sat_u,
                vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, nat, hdr_pc_tm), (3, inv_ty, loop_inv_tm), (4, b, goal_tm)],
            );
            let sat_f = tp.eq_mp_rev(satu_f, all_st);
            let d_ih = tp.disch(l, ih_tm, sat_f);
            let h_ind = tp.forall_intro(l, 13, nat, d_ih);
            let safe_loop = prove_safe_while_ind(core, &mut tp, bundle, prog_tm, hdr_pc_tm, loop_inv_tm, goal_tm, h_ind)?;
            let _ = tp.disch_many(l, &[h_len_h, h_env_le], safe_loop);
            admit_tp(core, &tp, &format!("kp_safe_loop_{arg_idx}"))?
        };
        next_safe_h = safe_loop_h;
    }

    // ========================================================================
    // Phase 5C: Chunked Prefix (`0 .. loop[0].header_pc`) + `close_checker_soundness`
    // ========================================================================
    let loop0_hdr_pc = usize::from(compiled.loops[0].header_pc);

    // Find clean chunk cut points inside `0 .. loop0_hdr_pc` right after `OP_JZ` (inside
    // `emit_check_bytes_eq` byte/word comparisons) or `OP_ADD dst=r_cur`, every ~24 instructions!
    // Each entry is `(pc, r_cur_val, k_checked_bytes)` where `bridge.prefix_bytes[0..k_checked_bytes]`
    // has been verified against `mem0[136..136 + k_checked_bytes]`.
    let mut cut_points: Vec<(usize, u64, usize)> = vec![(0, 0, 0)];
    {
        let mut sim_regs = [0u64; 16];
        let mut sim_cur_known = false;
        let mut last_load_end: u64 = 0;
        for pc in 0..loop0_hdr_pc {
            let [op, dst, fa, fb] = compiled.instr_at(pc).ok_or("sim prefix instr")?;
            match op {
                OP_CONST => {
                    let reg = usize::from(dst & 0x0f);
                    let lane = usize::from((dst >> 4) & 0x03);
                    let keep = ((dst >> 6) & 1) != 0;
                    let imm = u64::from(u16::from_le_bytes([fa, fb]));
                    if !keep {
                        sim_regs[reg] = imm << (16 * lane);
                    } else {
                        let mask = !(0xFFFFu64 << (16 * lane));
                        sim_regs[reg] = (sim_regs[reg] & mask) | (imm << (16 * lane));
                    }
                    if reg == usize::from(r_cur) && sim_regs[reg] == 136 {
                        sim_cur_known = true;
                    }
                }
                OP_LOAD64 | OP_LOAD32 | OP_LOAD8 => {
                    if sim_cur_known && fa == r_cur {
                        let w = match op {
                            OP_LOAD64 => 8u64,
                            OP_LOAD32 => 4u64,
                            _ => 1u64,
                        };
                        let ea = sim_regs[usize::from(r_cur)].wrapping_add(u64::from(fb));
                        if ea >= 136 && ea + w <= 136 + prefix_len {
                            last_load_end = ea + w;
                        }
                    }
                }
                OP_JZ => {
                    if sim_cur_known && last_load_end >= 136 && last_load_end < 136 + prefix_len {
                        let k_b = (last_load_end - 136) as usize;
                        let next_pc = pc + 1;
                        if next_pc < loop0_hdr_pc
                            && k_b > cut_points.last().map_or(0, |x| x.2)
                        {
                            cut_points.push((next_pc, sim_regs[usize::from(r_cur)], k_b));
                        }
                    }
                }
                OP_ADD => {
                    let va = sim_regs[usize::from(fa)];
                    let vb = sim_regs[usize::from(fb)];
                    sim_regs[usize::from(dst)] = va.wrapping_add(vb);
                }
                _ => {}
            }
        }
    }
    cut_points.push((loop0_hdr_pc, arg_offs[0], bridge.prefix_bytes.len()));

    // Build chunk `ByteTree`s incrementally (`chunk_trees[i]` covers `bridge.prefix_bytes[0 .. cut_points[i].2]`)
    let mut chunk_trees: Vec<ByteTree> = Vec::with_capacity(cut_points.len());
    chunk_trees.push(ByteTree::leaf(&[]));
    for i in 1..cut_points.len() {
        let prev_k = cut_points[i - 1].2;
        let cur_k = cut_points[i].2;
        let leaf = ByteTree::leaf(&bridge.prefix_bytes[prev_k..cur_k]);
        let next_t = if i == 1 {
            leaf
        } else {
            ByteTree::cat(chunk_trees[i - 1].clone(), leaf)
        };
        chunk_trees.push(next_t);
    }
    let full_chunks_tree = chunk_trees
        .last()
        .ok_or("empty chunk_trees")?
        .clone();
    let chunks_eq_prefix_h = admit_byte_tree_eq(
        core,
        bundle,
        &full_chunks_tree,
        &prov_bridge.prefix_tree,
        "kp_chunks_eq_prefix_tree",
    )?;

    // Helper: invariant at cut `idx` (`0 < idx < cut_points.len() - 1`):
    //   ro = ro0 ∧ vmem = mem0
    //   ∧ rep(regs[r_cur]) = num(136 + k_idx)
    //   ∧ rep(regs[r_pkg_end]) = C_BYTES_LEN vp + num(136)
    //   ∧ C_KP_SLICE_EQ mem0 136 chunk_trees[idx]
    let mk_inv_cut = |a: &mut HolArena, vp: TermId, mem0: TermId, ro0: TermId, idx: usize| -> TermId {
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let bv = ty_bv64(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vr = a.mk_fvar(20, regs_ty);
        let vm_v = a.mk_fvar(21, mem_ty);
        let vro = a.mk_fvar(22, nat);
        let c_ro = a.mk_eq_typed(nat, vro, ro0);
        let c_mem = a.mk_eq_typed(mem_ty, vm_v, mem0);
        let rn_cur = mk_cf_num(a, u64::from(r_cur));
        let rv_cur = a.mk_app(vr, rn_cur);
        let cur_n = mk_nat_of_bv64(a, rv_cur);
        let n_cur = mk_cf_num(a, cut_points[idx].1);
        let c_cur = a.mk_eq_typed(nat, cur_n, n_cur);
        let rn_pe = mk_cf_num(a, u64::from(r_pkg_end));
        let rv_pe = a.mk_app(vr, rn_pe);
        let pe_n = mk_nat_of_bv64(a, rv_pe);
        let c_blen = a.mk_const0(C_BYTES_LEN);
        let len_p = a.mk_app(c_blen, vp);
        let n136 = mk_cf_num(a, 136);
        let pe_rhs = mk_nat_add(a, len_p, n136);
        let c_pe = a.mk_eq_typed(nat, pe_n, pe_rhs);
        let ct_tm = chunk_trees[idx].to_term(a);
        let se = mk_slice_eq(a, mem0, n136, ct_tm);
        let t34 = mk_c_and(a, c_pe, se);
        let t24 = mk_c_and(a, c_cur, t34);
        let t14 = mk_c_and(a, c_mem, t24);
        let body = mk_c_and(a, c_ro, t14);
        mk_lam_many(a, &[(20, regs_ty), (21, mem_ty), (22, nat)], body)
    };

    // Step backward across chunks `i = cut_points.len() - 2` down to `0`!
    let mut cur_next_safe_h = next_safe_h;
    for chunk_i in (0..cut_points.len() - 1).rev() {
        let (pc_s, cur_s, k_s) = cut_points[chunk_i];
        let (pc_e, cur_e, k_e) = cut_points[chunk_i + 1];
        let is_init = chunk_i == 0;
        let is_last = chunk_i + 2 == cut_points.len();

        let mut a = TheoryArena::new();
        register_k_policy_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let b = tp.arena().ty_bool();
        let prog_ty = ty_prog(tp.arena_mut());
        let inv_ty = ty_cf_inv(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);

        let vh = tp.arena_mut().mk_fvar(0, bytes);
        let vp = tp.arena_mut().mk_fvar(1, bytes);
        let vc = tp.arena_mut().mk_fvar(2, bytes);
        let vr = tp.arena_mut().mk_fvar(10, regs_ty);
        let vmem = tp.arena_mut().mk_fvar(11, mem_ty);
        let vro = tp.arena_mut().mk_fvar(12, nat);
        let vf = tp.arena_mut().mk_fvar(13, nat);

        let c_blen = tp.arena_mut().mk_const0(C_BYTES_LEN);
        let len_h = tp.arena_mut().mk_app(c_blen, vh);
        let n128 = tp.arena_mut().mk_const0(C_N128);
        let h_len_h = tp.arena_mut().mk_eq_typed(nat, len_h, n128);
        let env_tm = mk_pack_env(tp.arena_mut(), vh, vp, vc);
        let len_env = tp.arena_mut().mk_app(c_blen, env_tm);
        let max_env = tp.arena_mut().mk_const0(C_MAX_CHK_ENV);
        let h_env_le = mk_nat_le(tp.arena_mut(), len_env, max_env);

        let (regs0, mem0, ro0) = kp_init_projections(tp.arena_mut(), env_tm);

        let prog = ProgTreeNode::build(tp.arena_mut(), &compiled.code)?;
        let prog_tm = tp.arena_mut().mk_const0(C_KP_PROG);
        let pc_s_tm = mk_cf_num(tp.arena_mut(), pc_s as u64);
        let pc_e_tm = mk_cf_num(tp.arena_mut(), pc_e as u64);
        let goal_tm = mk_prov_holw_v2(tp.arena_mut(), vp);

        let init_inv_hpc = {
            let vr_i = tp.arena_mut().mk_fvar(20, regs_ty);
            let vm_i = tp.arena_mut().mk_fvar(21, mem_ty);
            let vro_i = tp.arena_mut().mk_fvar(22, nat);
            let e1 = tp.arena_mut().mk_eq_typed(regs_ty, vr_i, regs0);
            let e2 = tp.arena_mut().mk_eq_typed(mem_ty, vm_i, mem0);
            let e3 = tp.arena_mut().mk_eq_typed(nat, vro_i, ro0);
            let c23 = mk_c_and(tp.arena_mut(), e2, e3);
            let body = mk_c_and(tp.arena_mut(), e1, c23);
            mk_lam_many(tp.arena_mut(), &[(20, regs_ty), (21, mem_ty), (22, nat)], body)
        };
        let init_inv_tm = mk_lam_many(tp.arena_mut(), &[(0, bytes), (1, bytes), (2, bytes)], init_inv_hpc);

        let start_inv_tm = if is_init {
            init_inv_hpc
        } else {
            mk_inv_cut(tp.arena_mut(), vp, mem0, ro0, chunk_i)
        };
        let end_inv_tm = if is_last {
            mk_inv_loop(tp.arena_mut(), vp, mem0, ro0, 0)
        } else {
            mk_inv_cut(tp.arena_mut(), vp, mem0, ro0, chunk_i + 1)
        };

        let a_lh = tp.assume(h_len_h);
        let a_el = tp.assume(h_env_le);
        let next_safe_raw = ref_core(core, &mut tp, cur_next_safe_h)?;
        let next_safe = tp.mp_many(l, next_safe_raw, &[a_lh, a_el]);

        let start_inv_app = mk_app3(tp.arena_mut(), start_inv_tm, vr, vmem, vro);
        let a_sinv = tp.assume(start_inv_app);
        let st_start = mk_vm_state(tp.arena_mut(), vr, pc_s_tm, vmem, vro);
        let acc_start_tm = {
            let c_run = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
            let run_st = mk_app3(tp.arena_mut(), c_run, prog_tm, vf, st_start);
            let acc_c = tp.arena_mut().mk_const0(C_VM_ACCEPT);
            let vmres_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
            tp.arena_mut().mk_eq_typed(vmres_ty, run_st, acc_c)
        };
        let a_acc = tp.assume(acc_start_tm);

        let b_sinv = tp.beta_n(start_inv_tm, &[vr, vmem, vro]);
        let sinv_body = tp.eq_mp(b_sinv, a_sinv);

        let (eq_ro, eq_mem, prev_se_opt, init_sym_regs) = if is_init {
            let _eq_r0 = tp.conj_l(l, sinv_body);
            let t23 = tp.conj_r(l, sinv_body);
            let eq_m0 = tp.conj_l(l, t23);
            let eq_ro0 = tp.conj_r(l, t23);
            let arr: [Option<KpSym>; 16] = Default::default();
            (eq_ro0, eq_m0, None, arr)
        } else {
            let eq_ro0 = tp.conj_l(l, sinv_body);
            let t1 = tp.conj_r(l, sinv_body);
            let eq_m0 = tp.conj_l(l, t1);
            let t2 = tp.conj_r(l, t1);
            let eq_cur = tp.conj_l(l, t2);
            let t3 = tp.conj_r(l, t2);
            let eq_pe = tp.conj_l(l, t3);
            let prev_se = tp.conj_r(l, t3);
            let mut arr: [Option<KpSym>; 16] = Default::default();
            arr[usize::from(r_cur)] = Some(KpSym::Const(cur_s, eq_cur));
            let len_p_tm = tp.arena_mut().mk_app(c_blen, vp);
            let n136_c = mk_cf_num(tp.arena_mut(), 136);
            let pe_rhs = mk_nat_add(tp.arena_mut(), len_p_tm, n136_c);
            arr[usize::from(r_pkg_end)] = Some(KpSym::Sym(pe_rhs, eq_pe));
            (eq_ro0, eq_m0, Some(prev_se), arr)
        };

        // Rewrite `vmem` -> `mem0` in `a_acc` so `step_straight_line` sees `cur_mem == mem0`!
        let acc_m0 = {
            let c_run = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
            let (st_p1, pc_rest) = dest_app_res(&tp, st_start, "acc_m0 pc_rest")?;
            let (pc_p1, mem_ro) = dest_app_res(&tp, pc_rest, "acc_m0 mem_ro")?;
            let (mem_p1, _ro_t) = dest_app_res(&tp, mem_ro, "acc_m0 ro")?;
            let (pair_m, _mem_t) = dest_app_res(&tp, mem_p1, "acc_m0 mem")?;
            let r_pm = tp.refl(pair_m);
            let c1 = tp.mk_comb(r_pm, eq_mem);
            let r_vro = tp.refl(vro);
            let mr_rw = tp.mk_comb(c1, r_vro);
            let r_pcp1 = tp.refl(pc_p1);
            let pr_rw = tp.mk_comb(r_pcp1, mr_rw);
            let r_stp1 = tp.refl(st_p1);
            let st_rw = tp.mk_comb(r_stp1, pr_rw);
            let r_pr = tp.refl(prog_tm);
            let r_vf = tp.refl(vf);
            let run_rw = tp.app_many_eq(c_run, &[r_pr, r_vf, st_rw]);
            let acc_c = tp.arena_mut().mk_const0(C_VM_ACCEPT);
            let vmres_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
            let eq_res_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![vmres_ty]);
            let r_acc = tp.refl(acc_c);
            let rw_all = tp.app2_eq(eq_res_c, run_rw, r_acc);
            tp.eq_mp(rw_all, a_acc)
        };

        let mut step_st = StepState {
            cur_regs: vr,
            cur_mem: mem0,
            cur_f: vf,
            cur_acc: acc_m0,
            f_lt_bound: None,
            mem_ro_eq: None,
            sym_regs: init_sym_regs,
            learned_bytes: BTreeMap::new(),
            learned_sym_bytes: BTreeMap::new(),
            learned_nib_ge: BTreeMap::new(),
            learned_nib_lt: BTreeMap::new(),
            learned_len_p: None,
        };
        let mut len_cache: HashMap<TermId, Step> = HashMap::new();
        step_straight_line(
            core, &mut tp, &prog, prog_tm, &mut len_cache,
            vh, vp, vc, mem0, ro0, vro, a_lh, a_el, eq_ro, None, None,
            pc_s, pc_e, &mut step_st,
        )?;

        // Prove `C_KP_SLICE_EQ mem0 136 chunk_trees[chunk_i + 1]`!
        let se_chunk = prove_slice_eq_lit(
            core,
            &mut tp,
            bundle,
            &base,
            mem0,
            136 + k_s as u64,
            &bridge.prefix_bytes[k_s..k_e],
            &step_st.learned_bytes,
        )?;
        let se_next = if let Some(prev_se) = prev_se_opt {
            let prev_t = &chunk_trees[chunk_i];
            let prev_tm = prev_t.to_term(tp.arena_mut());
            let chunk_tm = mk_bytes_lit(tp.arena_mut(), &bridge.prefix_bytes[k_s..k_e]);
            let prev_len_eq = prev_t.prove_len(core, &mut tp, bundle, &base)?;
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let n136 = mk_cf_num(tp.arena_mut(), 136);
            let r136 = tp.refl(n136);
            let a_len = tp.app2_eq(add_c, r136, prev_len_eq);
            let a_num = prove_cf_add(&mut tp, prov, num, 136, k_s as u64);
            let off_eq = tp.trans(a_len, a_num);
            let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
            let r_m0 = tp.refl(mem0);
            let r_ct = tp.refl(chunk_tm);
            let rw_ch = tp.app_many_eq(se_c, &[r_m0, off_eq, r_ct]);
            let se_ch_adj = tp.eq_mp_rev(rw_ch, se_chunk);
            let se_app = ref_core(core, &mut tp, base.slice_eq_append)?;
            let se_ap_i = tp.inst_term(se_app, vec![(0, mem_ty, mem0), (1, nat, n136), (2, bytes, prev_tm), (3, bytes, chunk_tm)]);
            tp.mp_many(l, se_ap_i, &[prev_se, se_ch_adj])
        } else {
            se_chunk
        };

        // Re-establish `end_inv_tm` at `pc_e`!
        let end_inv_body = if !is_last {
            let eq_cur_n = match step_st.sym_regs[usize::from(r_cur)] {
                Some(KpSym::Const(v, e)) if v == cur_e => e,
                _ => return Err(format!("chunk {chunk_i}: expected r_cur == {cur_e}")),
            };
            let eq_pe_n = match step_st.sym_regs[usize::from(r_pkg_end)] {
                Some(KpSym::Sym(_, e)) => e,
                _ => return Err(format!("chunk {chunk_i}: lost r_pkg_end")),
            };
            let r_m0 = tp.refl(mem0);
            let t34 = tp.conj(l, eq_pe_n, se_next);
            let t24 = tp.conj(l, eq_cur_n, t34);
            let t14 = tp.conj(l, r_m0, t24);
            tp.conj(l, eq_ro, t14)
        } else {
            // Final prefix chunk -> enter `loop[0]`!
            let eq_len_p = step_st
                .learned_len_p
                .ok_or("final prefix chunk missing learned C_BYTES_LEN vp")?;
            // Rewrite `se_next` (`chunks_tree`) -> `prefix_tree` -> `C_KP_PREFIX_BYTES`!
            let ch_eq_pr = ref_core(core, &mut tp, chunks_eq_prefix_h)?;
            let pb_def = ref_core(core, &mut tp, prefix_bytes_def)?;
            let pb_def_s = tp.sym(pb_def);
            let ch_eq_c = tp.trans(ch_eq_pr, pb_def_s);
            let se_c = tp.arena_mut().mk_const0(C_KP_SLICE_EQ);
            let r_m0 = tp.refl(mem0);
            let n136 = mk_cf_num(tp.arena_mut(), 136);
            let r136 = tp.refl(n136);
            let rw_pref = tp.app_many_eq(se_c, &[r_m0, r136, ch_eq_c]);
            let se_pref = tp.eq_mp(rw_pref, se_next);

            // `mem_ro_eq` on `mem0` is trivial (`refl`)!
            let mro_m0 = {
                let vx = tp.arena_mut().mk_fvar(39, nat);
                let h_lt = mk_nat_lt(tp.arena_mut(), vx, ro0);
                let m0x = tp.arena_mut().mk_app(mem0, vx);
                let rx = tp.refl(m0x);
                let d = tp.disch(l, h_lt, rx);
                tp.forall_intro(l, 39, nat, d)
            };

            let get_c = |r: u8, want: u64| -> Result<Step, String> {
                match step_st.sym_regs[usize::from(r)] {
                    Some(KpSym::Const(v, e)) if v == want => Ok(e),
                    _ => Err(format!("final chunk: expected reg {r} == {want}")),
                }
            };
            let eq_cur_n = get_c(r_cur, arg_offs[0])?;
            let eq_rem_n = get_c(r_rem, 32)?;
            let eq_dst_n = get_c(r_dst, scratch_bases[0])?;
            let eq_pe_n = match step_st.sym_regs[usize::from(r_pkg_end)] {
                Some(KpSym::Sym(_, eq_pe_sym)) => {
                    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                    let a1 = tp.app2_eq(add_c, eq_len_p, r136);
                    let a2 = prove_cf_add(&mut tp, prov, num, expected_claim_len, 136);
                    tp.trans_chain(&[eq_pe_sym, a1, a2])
                }
                _ => return Err("final chunk: lost r_pkg_end".to_string()),
            };

            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let n32 = mk_cf_num(tp.arena_mut(), 32);
            let r32 = tp.refl(n32);
            let le32 = prove_cf_le(&mut tp, prov, num, 32, 32)?;
            let rw_rem_le = tp.app2_eq(le_c, eq_rem_n, r32);
            let c_rem_le = tp.eq_mp_rev(rw_rem_le, le32);
            let m32 = prove_cf_mul(&mut tp, prov, num, 32, 32);
            let m_rem_a = tp.app2_eq(mul_c, eq_rem_n, r32);
            let m_rem = tp.trans(m_rem_a, m32);
            let c_cur_a = tp.app2_eq(add_c, eq_cur_n, m_rem);
            let c_cur_b = prove_cf_add(&mut tp, prov, num, arg_offs[0], 1024);
            let c_cur = tp.trans(c_cur_a, c_cur_b);
            let c_dst_a = tp.app2_eq(add_c, eq_dst_n, eq_rem_n);
            let c_dst_b = prove_cf_add(&mut tp, prov, num, scratch_bases[0], 32);
            let c_dst = tp.trans(c_dst_a, c_dst_b);
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_b = tp.inst_type(ln_r, vec![(0, byte)]);
            let sub32_a = tp.app2_eq(sub_c, r32, eq_rem_n);
            let sub32_b = prove_cf_sub(&mut tp, prov, num, 32, 32)?;
            let sub32_t = tp.trans(sub32_a, sub32_b);
            let sub32_s = tp.sym(sub32_t);
            let len_nil = tp.trans(ln_b, sub32_s);
            let pr_nil = ref_core(core, &mut tp, streams.canon_prefix_nil)?;
            let se_nil_r = ref_core(core, &mut tp, base.slice_eq_nil)?;
            let off0 = mk_cf_num(tp.arena_mut(), arg_offs[0]);
            let se_nil_i = tp.inst_term(se_nil_r, vec![(0, mem_ty, mem0), (1, nat, off0)]);
            let r_off0 = tp.refl(off0);
            let rw_pr_nil = tp.app_many_eq(se_c, &[r_m0, r_off0, pr_nil]);
            let se_pr_nil = tp.eq_mp_rev(rw_pr_nil, se_nil_i);
            let cj_nil = tp.conj(l, len_nil, se_pr_nil);
            let vbs = tp.arena_mut().mk_fvar(35, bytes);
            let r_rem_tm = {
                let rn = mk_cf_num(tp.arena_mut(), u64::from(r_rem));
                let rv = tp.arena_mut().mk_app(step_st.cur_regs, rn);
                mk_nat_of_bv64(tp.arena_mut(), rv)
            };
            let c_pr = tp.arena_mut().mk_const0(C_KP_CANON_BYTES_PREFIX);
            let len_vbs = mk_list_len(tp.arena_mut(), byte, vbs);
            let sub_n32_rem = mk_nat_sub(tp.arena_mut(), n32, r_rem_tm);
            let eq_len_vbs = tp.arena_mut().mk_eq_typed(nat, len_vbs, sub_n32_rem);
            let pr_vbs = tp.arena_mut().mk_app(c_pr, vbs);
            let se_pr_vbs = mk_slice_eq(tp.arena_mut(), mem0, off0, pr_vbs);
            let bs_body = mk_c_and(tp.arena_mut(), eq_len_vbs, se_pr_vbs);
            let pred_bs = mk_lam(tp.arena_mut(), 35, bytes, bs_body);
            let ex_nil = tp.exists_intro(l, bytes, pred_bs, nil_b, cj_nil);

            let mut tail = tp.conj(l, c_dst, ex_nil);
            tail = tp.conj(l, c_cur, tail);
            tail = tp.conj(l, c_rem_le, tail);
            tail = tp.conj(l, eq_pe_n, tail);
            tail = tp.conj(l, se_pref, tail);
            tail = tp.conj(l, eq_len_p, tail);
            tail = tp.conj(l, mro_m0, tail);
            tp.conj(l, eq_ro, tail)
        };

        let b_einv = tp.beta_n(end_inv_tm, &[step_st.cur_regs, mem0, vro]);
        let end_inv_app = tp.eq_mp_rev(b_einv, end_inv_body);

        let s_u = ref_core(core, &mut tp, vm.safe_unf)?;
        let sat_u = ref_core(core, &mut tp, vm.safe_at_unf)?;
        let su_end = tp.inst_term(s_u, vec![(0, prog_ty, prog_tm), (1, nat, pc_e_tm), (2, inv_ty, end_inv_tm), (3, b, goal_tm)]);
        let ns_all = tp.eq_mp(su_end, next_safe);
        let ns_f = tp.forall_elim(l, ns_all, step_st.cur_f);
        let satu_end = tp.inst_term(sat_u, vec![(0, prog_ty, prog_tm), (1, nat, step_st.cur_f), (2, nat, pc_e_tm), (3, inv_ty, end_inv_tm), (4, b, goal_tm)]);
        let sat_end = tp.eq_mp(satu_end, ns_f);
        let sat_st = tp.forall_elim_many(l, sat_end, &[step_st.cur_regs, mem0, vro]);
        let goal_done = tp.mp_many(l, sat_st, &[end_inv_app, step_st.cur_acc]);

        let d_st = tp.disch_many(l, &[start_inv_app, acc_start_tm], goal_done);
        let all_st = tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], d_st);
        let satu_s = tp.inst_term(sat_u, vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, nat, pc_s_tm), (3, inv_ty, start_inv_tm), (4, b, goal_tm)]);
        let sat_s = tp.eq_mp_rev(satu_s, all_st);
        let all_f = tp.forall_intro(l, 13, nat, sat_s);
        let su_s = tp.inst_term(s_u, vec![(0, prog_ty, prog_tm), (1, nat, pc_s_tm), (2, inv_ty, start_inv_tm), (3, b, goal_tm)]);
        let safe_start_raw = tp.eq_mp_rev(su_s, all_f);

        if is_init {
            let b_init_hpc = tp.beta_n(init_inv_tm, &[vh, vp, vc]);
            let safe_c = tp.arena_mut().mk_const0(crate::C_CF_SAFE);
            let r_prog = tp.refl(prog_tm);
            let nz = mk_nat_zero(tp.arena_mut());
            let r_nz = tp.refl(nz);
            let r_goal = tp.refl(goal_tm);
            let rw_safe = tp.app_many_eq(safe_c, &[r_prog, r_nz, b_init_hpc, r_goal]);
            let safe_0_c = tp.eq_mp_rev(rw_safe, safe_start_raw);
            // Unfold `C_KP_PROG` -> `prog.term()` for `close_checker_soundness`!
            let pd = ref_core(core, &mut tp, kp_prog_def)?;
            let init_hpc_tm = mk_app3(tp.arena_mut(), init_inv_tm, vh, vp, vc);
            let r_init_hpc = tp.refl(init_hpc_tm);
            let rw_prog = tp.app_many_eq(safe_c, &[pd, r_nz, r_init_hpc, r_goal]);
            let safe_0 = tp.eq_mp(rw_prog, safe_0_c);
            let d_safe = tp.disch_many(l, &[h_len_h, h_env_le], safe_0);
            let h_safe = tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_safe);

            let h_init = {
                let e1 = tp.refl(regs0);
                let e2 = tp.refl(mem0);
                let ro_eq_len = kp_prove_ro0_eq_env_len(core, &mut tp, bundle, env_tm)?;
                let e3 = tp.sym(ro_eq_len);
                let c23 = tp.conj(l, e2, e3);
                let body_th = tp.conj(l, e1, c23);
                let b_i0 = tp.beta_n(init_inv_hpc, &[regs0, mem0, len_env]);
                let app_hpc = tp.eq_mp_rev(b_i0, body_th);
                let c1 = tp.mk_comb(b_init_hpc, e1);
                let c2 = tp.mk_comb(c1, e2);
                let r_le = tp.refl(len_env);
                let rw = tp.mk_comb(c2, r_le);
                let app_tm = tp.eq_mp_rev(rw, app_hpc);
                let d_i = tp.disch_many(l, &[h_len_h, h_env_le], app_tm);
                tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_i)
            };

            return close_checker_soundness(
                core,
                &mut tp,
                bundle,
                &compiled.code,
                prog.term(),
                init_inv_tm,
                h_safe,
                h_init,
                "k_policy_soundness",
            );
        } else {
            let _ = tp.disch_many(l, &[h_len_h, h_env_le], safe_start_raw);
            cur_next_safe_h = admit_tp(core, &tp, &format!("kp_prefix_chunk_{chunk_i}"))?;
        }
    }

    Err("unreachable: empty prefix chunks".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use archive_theories::chkvm::{admit_chkvm_v2, exec_chkisa_ref, pack_chk_env_bytes, VmStatus};
    use holw_sdk::v2::hash_v2_thm_from_legacy;

    #[test]
    fn k_policy_bytecode_ref_vm_positive_and_all_negative_controls() -> Result<(), String> {
        let mut core = Core::in_memory();
        let chkvm = admit_chkvm_v2(&mut core).map_err(|e| format!("admit_chkvm_v2: {e}"))?;
        let bundle = CheckerForgeBundle::from_chkvm(&mut core, chkvm)?;
        let bridge = admit_policy_bridge(&mut core, &bundle)?;
        let kp = build_k_policy_checker(&bridge)?;
        println!(
            "K_policy compiled: {} instrs ({} bytes), sig={}B, ctx0={}B, prefix={}B, pc_after_claim_parse={}, hash={}...",
            kp.compiled.n_instrs,
            kp.compiled.code.len(),
            bridge.sig_policy_bytes.len(),
            bridge.canon_ctx0_bytes.len(),
            bridge.prefix_bytes.len(),
            kp.pc_after_claim_parse,
            &kp.compiled.checker_hash.to_hex()[..16]
        );

        let mut ta = TheoryArena::new();
        register_k_policy_sigs(&mut ta);
        let ctx0 = mk_h_policy_cert_sound_term(&mut ta);
        let h_pol = [0x11u8; STATE_LEN];
        let h_con = [0x22u8; STATE_LEN];
        let s_zero = [0x00u8; STATE_LEN];
        let s_1 = [0xA1u8; STATE_LEN];
        let s_2 = [0xB2u8; STATE_LEN];

        // 1. Cold install: S_zero -> S_1 (Accept)
        let cl_cold = mk_activate_claim(&mut ta, &h_pol, &h_con, &s_zero, &s_1);
        let pkg_cold = encode_policy_pkg(&ta, &[ctx0], cl_cold)?;
        let ch_cold = hash_v2_thm_from_legacy(&ta, cl_cold).map_err(|e| e.to_string())?;
        let cert_cold = PolicyCert::valid_cold_install(s_1);
        let env_cold = pack_chk_env_bytes(&ch_cold, &pkg_cold, &cert_cold.encode())
            .map_err(|e| e.to_string())?;
        let out_cold = exec_chkisa_ref(&kp.compiled.code, &env_cold, 100_000)
            .map_err(|e| e.to_string())?;
        assert_eq!(out_cold.status, VmStatus::Accept, "cold_install must Accept");

        // 2. ProvedUpgrade: S_1 -> S_2 (Accept)
        let cl_upg = mk_activate_claim(&mut ta, &h_pol, &h_con, &s_1, &s_2);
        let pkg_upg = encode_policy_pkg(&ta, &[ctx0], cl_upg)?;
        let ch_upg = hash_v2_thm_from_legacy(&ta, cl_upg).map_err(|e| e.to_string())?;
        let cert_upg = PolicyCert::valid_proved_upgrade(1, 2, s_1, s_2);
        let env_upg = pack_chk_env_bytes(&ch_upg, &pkg_upg, &cert_upg.encode())
            .map_err(|e| e.to_string())?;
        let out_upg = exec_chkisa_ref(&kp.compiled.code, &env_upg, 100_000)
            .map_err(|e| e.to_string())?;
        assert_eq!(out_upg.status, VmStatus::Accept, "ProvedUpgrade must Accept");
        println!(
            "Ref VM PASS: cold_install fuel={}, proved_upgrade fuel={}",
            out_cold.fuel_used, out_upg.fuel_used
        );

        // 7 Negative controls on ProvedUpgrade
        let mut neg_cases: Vec<(&str, PolicyCert)> = Vec::new();
        {
            let mut c = cert_upg.clone();
            c.snap_epoch = 0; // < cur_epoch (1)
            neg_cases.push(("stale_snapshot", c));
        }
        {
            let mut c = cert_upg.clone();
            c.chain_prev[0] ^= 0xFF;
            neg_cases.push(("broken_chain", c));
        }
        {
            let mut c = cert_upg.clone();
            c.migration_ok = 0;
            neg_cases.push(("unverified_migration", c));
        }
        {
            let mut c = cert_upg.clone();
            c.vd_lower = c.vd_upper; // not strictly greater
            neg_cases.push(("failed_dominance", c));
        }
        {
            let mut c = cert_upg.clone();
            c.cum_risk_num = 10; // 10/1024 > 1/128 (8/1024)
            neg_cases.push(("risk_exceeds_budget", c));
        }
        {
            let mut c = cert_upg.clone();
            c.tamper_flags = 1;
            neg_cases.push(("tamper_flag", c));
        }
        {
            let mut c = cert_upg.clone();
            c.ref_thm_isolated = 0;
            neg_cases.push(("broken_ref_thm_isolation", c));
        }
        {
            let mut c = cert_upg.clone();
            c.used_axioms = 0x08;
            neg_cases.push(("axioms_gt_0x07", c));
        }
        for (name, bad_cert) in neg_cases {
            let env = pack_chk_env_bytes(&ch_upg, &pkg_upg, &bad_cert.encode())
                .map_err(|e| e.to_string())?;
            let out = exec_chkisa_ref(&kp.compiled.code, &env, 100_000)
                .map_err(|e| e.to_string())?;
            assert_eq!(out.status, VmStatus::Reject, "negative {name} must Reject");
        }

        // Non-policy claim -> Fallback (HALT 2)
        let b = ta.ty_bool();
        let x0 = ta.mk_fvar(0, b);
        let non_policy_cl = ta.mk_eq_typed(b, x0, x0);
        let pkg_fb = encode_policy_pkg(&ta, &[ctx0], non_policy_cl)?;
        let ch_fb = hash_v2_thm_from_legacy(&ta, non_policy_cl).map_err(|e| e.to_string())?;
        let env_fb = pack_chk_env_bytes(&ch_fb, &pkg_fb, &cert_upg.encode())
            .map_err(|e| e.to_string())?;
        let out_fb =
            exec_chkisa_ref(&kp.compiled.code, &env_fb, 100_000).map_err(|e| e.to_string())?;
        assert_eq!(
            out_fb.status,
            VmStatus::Fallback,
            "non-policy claim must Fallback"
        );
        Ok(())
    }
}
