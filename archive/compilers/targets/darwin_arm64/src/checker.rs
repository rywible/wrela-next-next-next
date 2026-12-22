//! Stage 6 `PR-64` Step 2: `K_darwin_arm64_lower` (`target_id = 0x0004`)
//! `WK6C` `CheckerForge` checker & unconditional `0x07` soundness synthesizer.
//!
//! - Exclusive ID block: `0x303D_2000..=0x303D_2FFF` (Lock 3 §1.1 & §5.1).
//! - Admits conservative `0x07` Darwin lowering invariants + explicit `0x07`
//!   non-vacuity disproof `⊢ ¬C_DARWIN_LOWER_SPEC(... svc0_count=1 ...)`.
//! - Compiles `K_darwin_arm64_lower` via `CheckerForge` (`CheckIR -> ChkISA`)
//!   with:
//!   - Lock 1 Rule 5.4 exact byte check over all 3 `ctx[0..2]` theorems
//!     (`linux_arm64/isa.hol` bundle, `darwin_arm64/abi.hol` bundle, `PR-60` bridge)
//!   - Live `WK6C` certificate verification (`magic="WK6C"`, `target_id=0x0004`,
//!     `cert_kind=4`, Mach-O 64-bit header checks, `CheckIR::While` ARM64 instruction
//!     scan loop banning `SVC #0 = 0xD4000001`, and Darwin ABI/durability checks:
//!     `F_FULLFSYNC=51`, `O_CREAT=0x0200`, `x18_touches=0`, `fsync_calls=0`,
//!     `dylib_count=1`, `CS_ADHOC|CS_LINKER_SIGNED=0x00020002`)
//!   - 3-machine claim dispatch (`Seats`, `Store`, `DurableStore`) + `VM_FALLBACK`
//!     on non-Darwin claims.
//! - Synthesizes unconditional `0x07` soundness (`used_axioms <= 0x07`, `hyps == 0`,
//!   `conditional_bridges == 0`) matching `soundness_template(&code)` byte-for-byte.

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_pack_env, mk_prog_fetch, mk_prog_len, mk_step_halt,
    ty_bv64, ty_ctrl_res, ty_prog, ty_vm_state, ty_word32, C_BYTES_LEN, C_MAX_CHK_ENV, C_N128,
    C_REP_BV64, C_VM_INIT_STATE, C_VM_MEM_BYTES, C_VM_TRAP, OP_JZ, OP_LOAD32, OP_LOAD64, OP_LOAD8,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_c_not, mk_lam, mk_lam_many, Step, TheoryArena, TheoryProof,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, mk_cons, mk_nat_zero, mk_nil, ty_list, ty_nat, C_APPEND,
    C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_htm_fvar, mk_list_nth, mk_nat_add, mk_nat_le, mk_nat_lit, mk_nat_lt,
    mk_prov_holw_v2, ty_byte, ty_bytes_v2, ty_htm, ty_hty, ty_sig, C_BCONS, C_BNIL,
    C_BYTE_TO_NAT, C_CANON_TERM, C_ENC_LE16, C_ENC_LE32, C_ENCODE_PKG, C_HTM_EQ, C_HTY_BOOL,
    C_LIST_FLATMAP, C_NAT_ADD, C_NAT_DIV, C_NAT_LE, C_NAT_LT, C_NAT_MOD, C_NAT_TO_BYTE, C_PKG_WF,
    C_POW2_16, C_POW2_32, C_PROV_HOLW_V2, C_TM_IN_RANGE, C_TY_IN_RANGE,
};
use checker_forge::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add, prove_cf_byte_to_nat,
    prove_cf_div_mod, prove_cf_le, prove_cf_lt, prove_cf_neq, prove_cf_unary_eq_num,
    prove_cf_word32_unpack, unpack_word32_byte_eqs,
};
use checker_forge::proof_helpers::{
    admit_tp, cases_on_prop, cond_if_false, dest_app_res, dest_eq_res, rewrite_subterms,
};
use checker_forge::{
    close_checker_soundness, emit_check_bytes_exact_chunked, lower_check_ir, mk_bytes_lit,
    mk_htm_eq, mk_htm_list, mk_hty_bool, mk_inv_mem_ro, mk_mem_load32, mk_sig0, mk_tm_has_ty,
    mk_vm_state, prove_bv64_of_num_id, prove_bytes_lit_len, prove_safe_goal_at,
    prove_safe_step_cont, prove_vm_step_at_pc_norm, register_cf_vm_sigs, rh_close_prov_holw,
    rh_ctx_nth, rh_eqt_intro, rh_refl, rh_sym, rh_trans, ty_cf_inv,
    verify_soundness_template_exact, BinOpKind, CfRamTheorems, CheckIR,
    CheckerForgeBundle, CompiledChecker, IrBuilder, LoopInvHol, MemWidth, ProgTreeNode,
    ProofSynth, ReflectedHolTheorems, ReturnCode, VarId, OFF_CERT_LEN, OFF_CLAIM_LEN,
    OFF_PKG_START,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermId, TypeId, CONST_EQ};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, encode_pkg_from_arena, hash_v2_thm_from_legacy, Digest128,
    MAX_CHK_ENV,
};
use holw_sdk::{mk_c_and, mk_c_true};

use crate::arm64_enc::ARM64_SVC_0;
use crate::lower::{DarwinMachineKind, LoweredDarwinArtifact, DARWIN_F_FULLFSYNC, DARWIN_O_CREAT};
use crate::macho::{
    CPU_TYPE_ARM64, CS_FLAGS_ADHOC_LINKER_SIGNED, MH_EXECUTE, MH_FLAGS_DARWIN_PIE, MH_MAGIC_64,
};
use crate::TARGET_ID_DARWIN_ARM64;

/// `WK6C` magic bytes (`"WK6C"` = `0x43364B57` LE, Lock 3 §3.6).
pub const WK6C_MAGIC: u32 = u32::from_le_bytes(*b"WK6C");
/// `WK6C` `cert_kind = 4` (`CONTAINER_ABI`, Lock 3 §3.6).
pub const WK6C_KIND_CONTAINER_ABI: u16 = 4;

// Dedicated `0x303D_2xxx` conservative `0x07` constant IDs (Lock 3 §1.1 & §5.1)
pub const C_DARWIN_LOWER_SPEC: u32 = 0x303D_2001;

/// Machine fvar IDs for the 3 corpus claims (`Seats=10`, `Store=11`, `DurableStore=12`).
pub const DARWIN_CLAIM_FVAR_IDS: [u32; 3] = [10, 11, 12];

/// Encodes a Lock 3 §3.6 `WK6C` certificate for a lowered `darwin_arm64` artifact.
pub fn encode_darwin_wk6c_cert(
    artifact: &LoweredDarwinArtifact,
    x18_touches: u32,
    fsync_calls: u32,
    dylib_count: u32,
    svc0_count: u32,
) -> Result<Vec<u8>, String> {
    if artifact.image.len() < 32 {
        return Err("darwin image shorter than 32-byte Mach-O header".to_string());
    }
    let n_blocks = artifact.text_words.len() as u32;
    let img_off = 36u32;
    let img_len = 32u32;
    let map_off = img_off + img_len;
    let map_len = n_blocks * 4;
    let taint_off = map_off + map_len;
    let taint_len = 32u32;

    let mut cert = Vec::with_capacity((taint_off + taint_len) as usize);
    cert.extend_from_slice(&WK6C_MAGIC.to_le_bytes());
    cert.extend_from_slice(&TARGET_ID_DARWIN_ARM64.to_le_bytes());
    cert.extend_from_slice(&WK6C_KIND_CONTAINER_ABI.to_le_bytes());
    cert.extend_from_slice(&n_blocks.to_le_bytes());
    cert.extend_from_slice(&img_off.to_le_bytes());
    cert.extend_from_slice(&img_len.to_le_bytes());
    cert.extend_from_slice(&map_off.to_le_bytes());
    cert.extend_from_slice(&map_len.to_le_bytes());
    cert.extend_from_slice(&taint_off.to_le_bytes());
    cert.extend_from_slice(&taint_len.to_le_bytes());

    // [36..68): Mach-O 64-bit header snapshot
    cert.extend_from_slice(&artifact.image[0..32]);

    // [68..68+n_blocks*4): raw ARM64 __TEXT.__text machine code words
    for &w in &artifact.text_words {
        cert.extend_from_slice(&w.to_le_bytes());
    }

    // [taint_off..taint_off+32): 8 × le32 ABI/durability/security summary words
    let machine_id: u32 = match artifact.kind {
        DarwinMachineKind::Seats => 0,
        DarwinMachineKind::Store => 1,
        DarwinMachineKind::DurableStore => 2,
    };
    let summary = [
        DARWIN_F_FULLFSYNC as u32,
        DARWIN_O_CREAT as u32,
        x18_touches,
        fsync_calls,
        dylib_count,
        CS_FLAGS_ADHOC_LINKER_SIGNED,
        svc0_count,
        machine_id,
    ];
    for w in summary {
        cert.extend_from_slice(&w.to_le_bytes());
    }
    Ok(cert)
}

/// Admitted `0x303D_2xxx` theory + `0x07` non-vacuity disproof + forged `K_darwin_arm64_lower`.
#[derive(Debug, Clone)]
pub struct ForgedDarwinChecker {
    pub compiled: CompiledChecker,
    pub soundness_thm: Hash,
    pub spec_def_thm: Hash,
    pub non_vacuity_disproof: Hash,
    pub ctx_holb_v2: [Vec<u8>; 3],
    pub expected_pkgs: [Vec<u8>; 3],
    pub claim_fvar_ids: [u32; 3],
}

/// Builds the 3 Rule 5.4 `ctx[0..2]` terms (`x0=x0`, `x1=x1`, `x2=x2`) and the 3
/// machine lowering claims `(x_{10+k} = x_{10+k}) = ((x0=x0) = ((x1=x1) = (x2=x2)))`.
pub fn build_darwin_claim_arena() -> (HolArena, [TermId; 3], [TermId; 3]) {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let x0 = a.mk_fvar(0, b);
    let x1 = a.mk_fvar(1, b);
    let x2 = a.mk_fvar(2, b);
    let c0 = a.mk_eq_typed(b, x0, x0);
    let c1 = a.mk_eq_typed(b, x1, x1);
    let c2 = a.mk_eq_typed(b, x2, x2);
    let c12 = a.mk_eq_typed(b, c1, c2);
    let rhs = a.mk_eq_typed(b, c0, c12);

    let mut claims = [c0; 3];
    for (idx, &fv_id) in DARWIN_CLAIM_FVAR_IDS.iter().enumerate() {
        let mk = a.mk_fvar(fv_id, b);
        let lhs = a.mk_eq_typed(b, mk, mk);
        claims[idx] = a.mk_eq_typed(b, lhs, rhs);
    }
    (a, [c0, c1, c2], claims)
}

/// Builds a v2 `.holb` blob proving `⊢ x_id = x_id` (`used_axioms = 0`, 1-step `REFL`).
fn build_refl_fvar_holb_v2(fvar_id: u32) -> Result<Vec<u8>, String> {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let x = a.mk_fvar(fvar_id, b);
    let ops = [ProofOp::Refl(x)];
    encode_holb_v2_from_legacy(&a, &ops, |_| {
        Err(holw_sdk::v2::V2Error::InvalidArg("unexpected ref".into()))
    })
    .map_err(|e| format!("encode_holb_v2_from_legacy fvar {fvar_id}: {e}"))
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

/// Admits conservative `0x303D_2001` `C_DARWIN_LOWER_SPEC` and an explicit `0x07`
/// non-vacuity disproof `⊢ ¬(C_DARWIN_LOWER_SPEC 4 2 51 512 1)` (`svc0_count = 1`).
fn admit_darwin_spec_and_non_vacuity(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    // DefConst `C_DARWIN_LOWER_SPEC tid fid ffs oc svc0 =
    //   tid = 4 /\ fid = 2 /\ ffs = 51 /\ oc = 512 /\ svc0 = 0`
    let spec_def_thm = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let v_tid = a.mk_fvar(0, nat);
        let v_fid = a.mk_fvar(1, nat);
        let v_ffs = a.mk_fvar(2, nat);
        let v_oc = a.mk_fvar(3, nat);
        let v_svc = a.mk_fvar(4, nat);
        let n4 = mk_cf_num(&mut a, 4);
        let n2 = mk_cf_num(&mut a, 2);
        let n51 = mk_cf_num(&mut a, 51);
        let n512 = mk_cf_num(&mut a, 0x0200);
        let n0 = mk_cf_num(&mut a, 0);
        let e0 = a.mk_eq_typed(nat, v_tid, n4);
        let e1 = a.mk_eq_typed(nat, v_fid, n2);
        let e2 = a.mk_eq_typed(nat, v_ffs, n51);
        let e3 = a.mk_eq_typed(nat, v_oc, n512);
        let e4 = a.mk_eq_typed(nat, v_svc, n0);
        let c34 = mk_c_and(&mut a, e3, e4);
        let c234 = mk_c_and(&mut a, e2, c34);
        let c1234 = mk_c_and(&mut a, e1, c234);
        let body = mk_c_and(&mut a, e0, c1234);
        let rhs = mk_lam_many(
            &mut a,
            &[(0, nat), (1, nat), (2, nat), (3, nat), (4, nat)],
            body,
        );
        let mut tp = TheoryProof::new(&mut a);
        let _ = tp.def_const(C_DARWIN_LOWER_SPEC, 0, rhs);
        admit_tp(core, &tp, "darwin_lower_spec_def")?
    };

    // Non-vacuity disproof (`0x07`, `hyps == 0`):
    // `⊢ ¬(C_DARWIN_LOWER_SPEC 4 2 51 512 1)` (1 raw SVC_0 violates Darwin spec!)
    let non_vacuity_disproof = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let spec_ty = {
            let t4 = a.ty_fun(nat, b);
            let t3 = a.ty_fun(nat, t4);
            let t2 = a.ty_fun(nat, t3);
            let t1 = a.ty_fun(nat, t2);
            a.ty_fun(nat, t1)
        };
        a.consts.insert(
            C_DARWIN_LOWER_SPEC,
            holw_core::hol::ConstSig {
                ty_arity: 0,
                ty: spec_ty,
            },
        );
        let n4 = mk_cf_num(&mut a, 4);
        let n2 = mk_cf_num(&mut a, 2);
        let n51 = mk_cf_num(&mut a, 51);
        let n512 = mk_cf_num(&mut a, 0x0200);
        let n1 = mk_cf_num(&mut a, 1);
        let spec_c = a.mk_const0(C_DARWIN_LOWER_SPEC);
        let bad_claim = archive_theories::logic::mk_app_many(
            &mut a,
            spec_c,
            &[n4, n2, n51, n512, n1],
        );

        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app(core, &mut tp, C_DARWIN_LOWER_SPEC, &[], &[n4, n2, n51, n512, n1])?;
        let a_bad = tp.assume(bad_claim);
        let body_step = tp.eq_mp(u, a_bad);
        let c1234 = tp.conj_r(l, body_step);
        let c234 = tp.conj_r(l, c1234);
        let c34 = tp.conj_r(l, c234);
        let eq_1_0 = tp.conj_r(l, c34);
        let neq_1_0 = prove_cf_neq(&mut tp, prov, num, 1, 0)?;
        let fls = tp.not_elim(l, neq_1_0, eq_1_0);
        let _ = tp.not_intro(l, bad_claim, fls);
        admit_tp(core, &tp, "darwin_lower_spec_non_vacuity_svc0")?
    };

    Ok((spec_def_thm, non_vacuity_disproof))
}

/// Proves `⊢ C_PROV_HOLW_V2 (mk_bytes_lit(expected_pkg))` for one machine claim
/// `(x_{mk_id} = x_{mk_id}) = ((x0 = x0) = ((x1 = x1) = (x2 = x2)))` from `ctx[0..2]`
/// strictly under `used_axioms <= 0x07`!
fn admit_prov_holw_darwin_pkg(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    expected_pkg: &[u8],
    mk_fvar_id: u32,
    label: &str,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. Prove `⊢ C_PROV_HOLW_V2 (C_ENCODE_PKG sig0 [c0, c1, c2] cl_dst)`
    let prov_enc_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhty = ty_list(&mut a, hty);
        let lhtm = ty_list(&mut a, htm);
        let sig_ty = ty_sig(&mut a);
        let sig0 = mk_sig0(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let hbool = mk_hty_bool(&mut a);

        let mut ctx_elems = Vec::with_capacity(3);
        for k in 0..3u32 {
            let nk = mk_nat_lit(&mut a, k);
            let xk = mk_htm_fvar(&mut a, nk, hbool);
            ctx_elems.push(mk_htm_eq(&mut a, hbool, xk, xk));
        }
        let nmk = mk_nat_lit(&mut a, mk_fvar_id);
        let xmk = mk_htm_fvar(&mut a, nmk, hbool);
        let cl_lhs = mk_htm_eq(&mut a, hbool, xmk, xmk);
        let cl_c12 = mk_htm_eq(&mut a, hbool, ctx_elems[1], ctx_elems[2]);
        let cl_rhs = mk_htm_eq(&mut a, hbool, ctx_elems[0], cl_c12);
        let cl_dst = mk_htm_eq(&mut a, hbool, cl_lhs, cl_rhs);
        let ctx = mk_htm_list(&mut a, &ctx_elems);

        let mut tp = TheoryProof::new(&mut a);
        let wf_b = {
            let r = ref_core(core, &mut tp, rhol.ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig_ty, sig0)])
        };
        let h_fv = ref_core(core, &mut tp, rhol.tm_has_ty_fvar)?;
        let h_eq_ty = ref_core(core, &mut tp, rhol.tm_has_ty_eq)?;

        let mk_fvar_ty = |tp: &mut TheoryProof<'_>, k: u32| -> Step {
            let nk = mk_nat_lit(tp.arena_mut(), k);
            let fv_i = tp.inst_term(
                h_fv,
                vec![(0, sig_ty, sig0), (1, lhty, nil_ty), (2, nat, nk), (3, hty, hbool)],
            );
            tp.mp(l, fv_i, wf_b)
        };
        let mk_eq_has_ty = |tp: &mut TheoryProof<'_>, lhs_t: TermId, rhs_t: TermId, tl: Step, tr_s: Step| -> Step {
            let eq_i = tp.inst_term(
                h_eq_ty,
                vec![(0, sig_ty, sig0), (1, lhty, nil_ty), (2, hty, hbool), (3, htm, lhs_t), (4, htm, rhs_t)],
            );
            tp.mp_many(l, eq_i, &[wf_b, tl, tr_s])
        };

        let mut ctx_ty_steps = Vec::with_capacity(3);
        for k in 0..3u32 {
            let nk = mk_nat_lit(tp.arena_mut(), k);
            let xk = mk_htm_fvar(tp.arena_mut(), nk, hbool);
            let txk = mk_fvar_ty(&mut tp, k);
            ctx_ty_steps.push(mk_eq_has_ty(&mut tp, xk, xk, txk, txk));
        }
        let txmk = mk_fvar_ty(&mut tp, mk_fvar_id);
        let ty_lhs = mk_eq_has_ty(&mut tp, xmk, xmk, txmk, txmk);
        let ty_c12 = mk_eq_has_ty(&mut tp, ctx_elems[1], ctx_elems[2], ctx_ty_steps[1], ctx_ty_steps[2]);
        let ty_rhs = mk_eq_has_ty(&mut tp, ctx_elems[0], cl_c12, ctx_ty_steps[0], ty_c12);
        let ty_cl_dst = mk_eq_has_ty(&mut tp, cl_lhs, cl_rhs, ty_lhs, ty_rhs);

        // Derive `HOL_DERIVABLE sig0 ctx NIL cl_dst` genuinely from ALL 3 ctx[0..2] + rh_refl(xmk)!
        let htm_true = checker_forge::mk_htm_true(tp.arena_mut());
        let d_c0 = rh_ctx_nth(core, &mut tp, prov, rhol, sig0, &ctx_elems, 0, ctx_ty_steps[0])?;
        let d_c1 = rh_ctx_nth(core, &mut tp, prov, rhol, sig0, &ctx_elems, 1, ctx_ty_steps[1])?;
        let d_c2 = rh_ctx_nth(core, &mut tp, prov, rhol, sig0, &ctx_elems, 2, ctx_ty_steps[2])?;
        let d_c0_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, ctx_elems[0], d_c0)?;
        let d_c1_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, ctx_elems[1], d_c1)?;
        let d_c2_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, ctx_elems[2], d_c2)?;
        let d_t_c2 = rh_sym(core, &mut tp, prov, rhol, sig0, ctx, hbool, ctx_elems[2], htm_true, wf_b, ctx_ty_steps[2], d_c2_t)?;
        let d_c12 = rh_trans(core, &mut tp, prov, rhol, sig0, ctx, hbool, ctx_elems[1], htm_true, ctx_elems[2], d_c1_t, d_t_c2)?;
        let d_c12_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, cl_c12, d_c12)?;
        let d_t_c12 = rh_sym(core, &mut tp, prov, rhol, sig0, ctx, hbool, cl_c12, htm_true, wf_b, ty_c12, d_c12_t)?;
        let d_rhs = rh_trans(core, &mut tp, prov, rhol, sig0, ctx, hbool, ctx_elems[0], htm_true, cl_c12, d_c0_t, d_t_c12)?;
        let d_rhs_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, cl_rhs, d_rhs)?;
        let d_t_rhs = rh_sym(core, &mut tp, prov, rhol, sig0, ctx, hbool, cl_rhs, htm_true, wf_b, ty_rhs, d_rhs_t)?;

        let d_lhs = rh_refl(core, &mut tp, prov, rhol, sig0, ctx, hbool, xmk, txmk)?;
        let d_lhs_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, cl_lhs, d_lhs)?;
        let d_dst = rh_trans(core, &mut tp, prov, rhol, sig0, ctx, hbool, cl_lhs, htm_true, cl_rhs, d_lhs_t, d_t_rhs)?;

        // Prove `LIST_ALL (\a. TM_HAS_TY sig0 NIL a HTY_BOOL) ctx`
        let va = tp.arena_mut().mk_fvar(5, htm);
        let pred_body = mk_tm_has_ty(tp.arena_mut(), sig0, nil_ty, va, hbool);
        let pred_ty = mk_lam(tp.arena_mut(), 5, htm, pred_body);
        let pty = tp.arena_mut().ty_fun(htm, b);
        let an_r = ref_core(core, &mut tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_r, vec![(0, htm)]);
        let ac_r = ref_core(core, &mut tp, prov.list_all_cons)?;
        let ac = tp.inst_type(ac_r, vec![(0, htm)]);
        let tr = tp.truth(l);
        let an_p = tp.inst_term(an, vec![(0, pty, pred_ty)]);
        let mut h_ctx_ty = tp.eq_mp_rev(an_p, tr);
        let mut cur_tail = mk_nil(tp.arena_mut(), htm);
        for k in (0..3usize).rev() {
            let ek = ctx_elems[k];
            let bt = tp.beta(pred_ty, ek);
            let p_app = tp.eq_mp_rev(bt, ctx_ty_steps[k]);
            let cj = tp.conj(l, p_app, h_ctx_ty);
            let ac_i = tp.inst_term(ac, vec![(0, pty, pred_ty), (1, htm, ek), (2, lhtm, cur_tail)]);
            h_ctx_ty = tp.eq_mp_rev(ac_i, cj);
            cur_tail = mk_cons(tp.arena_mut(), htm, ek, cur_tail);
        }

        // Prove `PKG_WF sig0 ctx cl_dst`
        let p_swf = ref_core(core, &mut tp, rhol.sig0_wf)?;
        let p_len_lt = {
            let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_l = mk_nil(tp.arena_mut(), htm);
            let mut cur_eq = ln_nil;
            for k in (0..3usize).rev() {
                let ek = ctx_elems[k];
                let s1 = tp.inst_term(ln_cons, vec![(0, htm, ek), (1, lhtm, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_eq);
                cur_eq = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), htm, ek, cur_l);
            }
            let lt_k = prove_small_nat_lt_pow(core, &mut tp, bundle, 3, num.pow2_32_eq_num, 1u64 << 32)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p32 = tp.arena_mut().mk_const0(C_POW2_32);
            let r_p32 = tp.refl(p32);
            let rw = tp.app2_eq(lt_c, cur_eq, r_p32);
            tp.eq_mp_rev(rw, lt_k)
        };
        let tyr_bool = prove_ty_in_range_bool(core, &mut tp, bundle)?;
        let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let an_tmr = tp.inst_term(an, vec![(0, pty, c_tmr)]);
        let mut h_ctx_tmr = tp.eq_mp_rev(an_tmr, tr);
        let mut cur_t = mk_nil(tp.arena_mut(), htm);
        for k in (0..3usize).rev() {
            let ek = ctx_elems[k];
            let p_ek = prove_tm_in_range_eq_fvar(core, &mut tp, bundle, ek, tyr_bool)?;
            let cj = tp.conj(l, p_ek, h_ctx_tmr);
            let ac_i = tp.inst_term(ac, vec![(0, pty, c_tmr), (1, htm, ek), (2, lhtm, cur_t)]);
            h_ctx_tmr = tp.eq_mp_rev(ac_i, cj);
            cur_t = mk_cons(tp.arena_mut(), htm, ek, cur_t);
        }
        let p_dst_tmr = prove_tm_in_range_eq_fvar(core, &mut tp, bundle, cl_dst, tyr_bool)?;
        let u_pwf = unfold_const_app(core, &mut tp, C_PKG_WF, &[], &[sig0, ctx, cl_dst])?;
        let cj1 = tp.conj(l, h_ctx_tmr, p_dst_tmr);
        let cj2 = tp.conj(l, p_len_lt, cj1);
        let cj_pwf = tp.conj(l, p_swf, cj2);
        let h_pkg_wf = tp.eq_mp_rev(u_pwf, cj_pwf);

        let _ = rh_close_prov_holw(
            core, &mut tp, prov, rhol, sig0, ctx, cl_dst, h_pkg_wf, h_ctx_ty, ty_cl_dst, d_dst,
        )?;
        admit_tp(core, &tp, &format!("{label}_prov_enc"))?
    };

    // 2. Evaluate `C_ENCODE_PKG sig0 ctx cl_dst = mk_bytes_lit(expected_pkg)` and rewrite `prov_enc_h`!
    let eq_bytes_h = admit_encode_pkg_eq_bytes(core, bundle, mk_fvar_id, expected_pkg, label)?;
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let p_enc = ref_core(core, &mut tp, prov_enc_h)?;
    let eq_b = ref_core(core, &mut tp, eq_bytes_h)?;
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let rw = tp.app_eq(prov_c, eq_b);
    let _ = tp.eq_mp(rw, p_enc);
    admit_tp(core, &tp, &format!("{label}_prov_lit"))
}

fn prove_small_nat_lt_pow(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    k: u32,
    pow_eq_h: Hash,
    pow_val: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let uk = prove_cf_unary_eq_num(tp, prov, num, k);
    let pe = ref_core(core, tp, pow_eq_h)?;
    let lt_n = prove_cf_lt(tp, prov, num, u64::from(k), pow_val)?;
    let rw = tp.app2_eq(lt_c, uk, pe);
    Ok(tp.eq_mp_rev(rw, lt_n))
}

fn prove_ty_in_range_bool(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let lb = ty_list(tp.arena_mut(), b);
    let hbool = mk_hty_bool(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);
    let nz = mk_nat_zero(tp.arena_mut());

    let u_tr = unfold_const_app(core, tp, C_TY_IN_RANGE, &[], &[hbool])?;
    let u_hb = unfold_const_app(core, tp, C_HTY_BOOL, &[], &[])?;
    let (_, _, ur) = dest_eq_res(tp, u_tr.concl, "tyr bool u")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "tyr bool rec")?;
    let rw_hb = tp.app_eq(rec_fn, u_hb);
    let (r1, fa_tm) = dest_app_res(tp, rec_fn, "tyr bool fa")?;
    let (_, fv_tm) = dest_app_res(tp, r1, "tyr bool fv")?;
    let fv_ty = tp.arena_mut().ty_fun(nat, b);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lb, b);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let hra = {
        let r = ref_core(core, tp, prov.hty_rec_app)?;
        let r_i = tp.inst_type(r, vec![(0, b)]);
        tp.inst_term(r_i, vec![(0, fv_ty, fv_tm), (1, fa_ty, fa_tm), (2, nat, nz), (3, lhty, nil_ty)])
    };
    let bt = { let _u1 = &[nz, nil_ty, {
        let _map_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_MAP, vec![hty, b]);
        let rec_ty = { let _m1 = mk_hty_bool(tp.arena_mut()); tp.arena_mut().mk_app(rec_fn, _m1) };
        let _ = rec_ty;
        let (_, _, rhs_hra) = dest_eq_res(tp, hra.concl, "hra")?;
        let (_, map_arg) = dest_app_res(tp, rhs_hra, "hra map")?;
        map_arg
    }]; tp.beta_n(fa_tm, _u1) };
    let eq_body = tp.trans_chain(&[u_tr, rw_hb, hra, bt]);
    let (_, _, rhs_b) = dest_eq_res(tp, eq_body.concl, "tyr bool rhs")?;
    let (_, c_rest) = dest_app_res(tp, rhs_b, "tyr c_rest")?;
    let (_, c_all) = dest_app_res(tp, c_rest, "tyr c_all")?;
    let lt_ctor = prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
    let lt_ar = {
        let ln_nil = { let _u2 = ref_core(core, tp, prov.list_len_nil)?; tp.inst_type(_u2,  vec![(0, hty)]) };
        let lt_0 = prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_16_eq_num, 1u64 << 16)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p16 = tp.arena_mut().mk_const0(C_POW2_16);
        let rw = { let _u3 = tp.refl(p16); tp.app2_eq(lt_c,  ln_nil, _u3) };
        tp.eq_mp_rev(rw, lt_0)
    };
    let p_all = {
        let (_, map_nil_arg) = dest_app_res(tp, c_all, "c_all arg")?;
        let (map_f, _) = dest_app_res(tp, map_nil_arg, "map_f")?;
        let (_, f_fn) = dest_app_res(tp, map_f, "f_fn")?;
        let mn_i = prove_list_map_nil(core, tp, &prov.nat_list, hty, b, f_fn)?;
        let (all_pred, _) = dest_app_res(tp, c_all, "all_pred")?;
        let rw_m = tp.app_eq(all_pred, mn_i);
        let (_, _, rhs_all_nil) = dest_eq_res(tp, rw_m.concl, "all_nil")?;
        let (la_c, _) = dest_app_res(tp, rhs_all_nil, "la_c")?;
        let (_, id_p) = dest_app_res(tp, la_c, "id_p")?;
        let an_r = ref_core(core, tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_r, vec![(0, b)]);
        let ty_bb = tp.arena_mut().ty_fun(b, b);
        let an_i = tp.inst_term(an, vec![(0, ty_bb, id_p)]);
        let tr = tp.truth(l);
        let p_an = tp.eq_mp_rev(an_i, tr);
        tp.eq_mp_rev(rw_m, p_an)
    };
    let cj1 = tp.conj(l, lt_ar, p_all);
    let cj2 = tp.conj(l, lt_ctor, cj1);
    Ok(tp.eq_mp_rev(eq_body, cj2))
}

fn prove_list_map_nil(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    nl: &archive_theories::nat_list::NatListHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    f_fn: TermId,
) -> Result<Step, String> {
    let nil_a = mk_nil(tp.arena_mut(), elem_ty);
    let nil_b = mk_nil(tp.arena_mut(), res_ty);
    let l_b = ty_list(tp.arena_mut(), res_ty);
    let u = unfold_const_app(
        core,
        tp,
        archive_theories::prov_holw_v2::C_LIST_MAP,
        &[(0, elem_ty), (1, res_ty)],
        &[f_fn, nil_a],
    )?;
    let (_, _, rhs) = dest_eq_res(tp, u.concl, "map nil rhs")?;
    let (f1, _) = dest_app_res(tp, rhs, "map nil xs")?;
    let (_, step_fn) = dest_app_res(tp, f1, "map nil step")?;
    let fnil = archive_theories::nat_list::list_fold_nil_step(tp, nl, elem_ty, l_b, nil_b, step_fn);
    Ok(tp.trans(u, fnil))
}

fn prove_tm_in_range_eq_fvar(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    tm: TermId,
    tyr_bool: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let lb = ty_list(tp.arena_mut(), b);
    let hbool = mk_hty_bool(tp.arena_mut());

    // Helper: unfold `C_TM_IN_RANGE` and grab the 5 eliminator lambdas
    let u_tmr = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[tm])?;
    let (_, _, rhs_u) = dest_eq_res(tp, u_tmr.concl, "tmr u")?;
    let (rec_fn, _) = dest_app_res(tp, rhs_u, "tmr rec")?;
    let (r4, fabs) = dest_app_res(tp, rec_fn, "fabs")?;
    let (r3, fapp) = dest_app_res(tp, r4, "fapp")?;
    let (r2, fconst) = dest_app_res(tp, r3, "fconst")?;
    let (r1, ffvar) = dest_app_res(tp, r2, "ffvar")?;
    let (_, fbvar) = dest_app_res(tp, r1, "fbvar")?;
    let ty_fbv = {
        let t1 = tp.arena_mut().ty_fun(hty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
    let ty_fc = {
        let t1 = tp.arena_mut().ty_fun(lhty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
    let ty_fapp = {
        let t3 = tp.arena_mut().ty_fun(b, b);
        let t2 = tp.arena_mut().ty_fun(b, t3);
        let t1 = tp.arena_mut().ty_fun(htm, t2);
        tp.arena_mut().ty_fun(htm, t1)
    };
    let ty_fabs = {
        let t2 = tp.arena_mut().ty_fun(b, b);
        let t1 = tp.arena_mut().ty_fun(htm, t2);
        tp.arena_mut().ty_fun(hty, t1)
    };

    // Case 1: `C_HTM_FVAR n HTY_BOOL`
    if let Ok((f1, ty_arg)) = dest_app_res(tp, tm, "fvar ty") {
        if let Ok((c_fv, n_arg)) = dest_app_res(tp, f1, "fvar n") {
            if c_fv == tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_FVAR) && ty_arg == hbool {
                let k_val = count_nat_unary(tp.arena(), n_arg)?;
                let hr_r = ref_core(core, tp, prov.htm_rec_fvar)?;
                let hr = tp.inst_type(hr_r, vec![(0, b)]);
                let hr_i = tp.inst_term(
                    hr,
                    vec![
                        (0, ty_fbv, fbvar),
                        (1, ty_fbv, ffvar),
                        (2, ty_fc, fconst),
                        (3, ty_fapp, fapp),
                        (4, ty_fabs, fabs),
                        (8, nat, n_arg),
                        (9, hty, hbool),
                    ],
                );
                let bt = tp.beta_n(ffvar, &[n_arg, hbool]);
                let eq_body = tp.trans_chain(&[u_tmr, hr_i, bt]);
                let lt_k = prove_small_nat_lt_pow(core, tp, bundle, k_val, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
                let cj = tp.conj(l, lt_k, tyr_bool);
                return Ok(tp.eq_mp_rev(eq_body, cj));
            }
        }
    }

    // Case 2: `C_HTM_EQ HTY_BOOL lhs rhs`
    let (eq_1, rhs_t) = dest_app_res(tp, tm, "eq rhs")?;
    let (eq_0, lhs_t) = dest_app_res(tp, eq_1, "eq lhs")?;
    let (_, ty_t) = dest_app_res(tp, eq_0, "eq ty")?;
    let u_eq = unfold_const_app(core, tp, C_HTM_EQ, &[], &[ty_t, lhs_t, rhs_t])?;
    let rw_eq = tp.app_eq(rec_fn, u_eq);
    let (_, _, app_outer) = dest_eq_res(tp, u_eq.concl, "u_eq rhs")?;
    let (app_mid_f, _) = dest_app_res(tp, app_outer, "app_outer")?;
    let (_, app_inner) = dest_app_res(tp, app_mid_f, "app_inner")?;
    let (app_c_f, _) = dest_app_res(tp, app_inner, "app_c_f")?;
    let (_, eq_const_tm) = dest_app_res(tp, app_c_f, "eq_const_tm")?;

    let p_lhs = prove_tm_in_range_eq_fvar(core, tp, bundle, lhs_t, tyr_bool)?;
    let p_rhs = prove_tm_in_range_eq_fvar(core, tp, bundle, rhs_t, tyr_bool)?;

    // Prove `C_TM_IN_RANGE eq_const_tm` where `eq_const_tm = C_HTM_CONST 0 [HTY_BOOL]`
    let p_eqc = {
        let u_ec = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[eq_const_tm])?;
        let nz = mk_nat_zero(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let ty_list_1 = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let hrc_r = ref_core(core, tp, prov.htm_rec_const)?;
        let hrc = tp.inst_type(hrc_r, vec![(0, b)]);
        let hrc_i = tp.inst_term(
            hrc,
            vec![
                (0, ty_fbv, fbvar),
                (1, ty_fbv, ffvar),
                (2, ty_fc, fconst),
                (3, ty_fapp, fapp),
                (4, ty_fabs, fabs),
                (8, nat, nz),
                (10, lhty, ty_list_1),
            ],
        );
        let bt_c = tp.beta_n(fconst, &[nz, ty_list_1]);
        let eq_c_body = tp.trans_chain(&[u_ec, hrc_i, bt_c]);
        let lt_0_32 = prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
        let lt_1_16 = {
            let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let s1 = tp.inst_term(ln_cons, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let suc_ln = tp.app_eq(suc_c, ln_nil);
            let len_eq = tp.trans(s1, suc_ln);
            let lt_1 = prove_small_nat_lt_pow(core, tp, bundle, 1, bundle.num.pow2_16_eq_num, 1u64 << 16)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p16 = tp.arena_mut().mk_const0(C_POW2_16);
            let r_p16 = tp.refl(p16);
            let rw_lt = tp.app2_eq(lt_c, len_eq, r_p16);
            tp.eq_mp_rev(rw_lt, lt_1)
        };
        let p_all1 = {
            let an_r = ref_core(core, tp, prov.list_all_nil)?;
            let an = tp.inst_type(an_r, vec![(0, hty)]);
            let ac_r = ref_core(core, tp, prov.list_all_cons)?;
            let ac = tp.inst_type(ac_r, vec![(0, hty)]);
            let c_tyr = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
            let p_ty = tp.arena_mut().ty_fun(hty, b);
            let an_i = tp.inst_term(an, vec![(0, p_ty, c_tyr)]);
            let tr = tp.truth(l);
            let p_nil = tp.eq_mp_rev(an_i, tr);
            let cj = tp.conj(l, tyr_bool, p_nil);
            let ac_i = tp.inst_term(ac, vec![(0, p_ty, c_tyr), (1, hty, hbool), (2, lhty, nil_ty)]);
            tp.eq_mp_rev(ac_i, cj)
        };
        let cj1 = tp.conj(l, lt_1_16, p_all1);
        let cj2 = tp.conj(l, lt_0_32, cj1);
        tp.eq_mp_rev(eq_c_body, cj2)
    };

    // Reduce outer 2 `C_HTM_APP` layers via `htm_rec_app`
    let hra_r = ref_core(core, tp, prov.htm_rec_app)?;
    let hra = tp.inst_type(hra_r, vec![(0, b)]);
    let hra_outer = tp.inst_term(
        hra,
        vec![
            (0, ty_fbv, fbvar),
            (1, ty_fbv, ffvar),
            (2, ty_fc, fconst),
            (3, ty_fapp, fapp),
            (4, ty_fabs, fabs),
            (11, htm, app_inner),
            (12, htm, rhs_t),
        ],
    );
    let rec_inner = tp.arena_mut().mk_app(rec_fn, app_inner);
    let rec_rhs = tp.arena_mut().mk_app(rec_fn, rhs_t);
    let bt_outer = tp.beta_n(fapp, &[app_inner, rhs_t, rec_inner, rec_rhs]);
    let eq_outer = tp.trans_chain(&[u_tmr, rw_eq, hra_outer, bt_outer]);

    let hra_inner = tp.inst_term(
        hra,
        vec![
            (0, ty_fbv, fbvar),
            (1, ty_fbv, ffvar),
            (2, ty_fc, fconst),
            (3, ty_fapp, fapp),
            (4, ty_fabs, fabs),
            (11, htm, eq_const_tm),
            (12, htm, lhs_t),
        ],
    );
    let rec_eqc = tp.arena_mut().mk_app(rec_fn, eq_const_tm);
    let rec_lhs = tp.arena_mut().mk_app(rec_fn, lhs_t);
    let bt_inner = tp.beta_n(fapp, &[eq_const_tm, lhs_t, rec_eqc, rec_lhs]);
    let eq_inner = tp.trans(hra_inner, bt_inner);

    let u_rec_eqc = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[eq_const_tm])?;
    let u_rec_lhs = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[lhs_t])?;
    let u_rec_rhs = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[rhs_t])?;
    let p_rec_eqc = tp.eq_mp(u_rec_eqc, p_eqc);
    let p_rec_lhs = tp.eq_mp(u_rec_lhs, p_lhs);
    let p_rec_rhs = tp.eq_mp(u_rec_rhs, p_rhs);
    let p_inner_cj = tp.conj(l, p_rec_eqc, p_rec_lhs);
    let p_inner = tp.eq_mp_rev(eq_inner, p_inner_cj);
    let _ = lb;
    let p_outer_cj = tp.conj(l, p_inner, p_rec_rhs);
    Ok(tp.eq_mp_rev(eq_outer, p_outer_cj))
}

fn count_nat_unary(a: &HolArena, mut tm: TermId) -> Result<u32, String> {
    let mut n = 0u32;
    loop {
        match a.terms.get(tm) {
            Ok(holw_core::hol::TermKind::Const(c, _)) if *c == archive_theories::nat_list::C_NAT_ZERO => {
                return Ok(n);
            }
            Ok(holw_core::hol::TermKind::App(f, x)) => {
                if let Ok(holw_core::hol::TermKind::Const(c, _)) = a.terms.get(*f) {
                    if *c == C_NAT_SUC {
                        n += 1;
                        tm = *x;
                        continue;
                    }
                }
                return Err("non-unary nat term".to_string());
            }
            _ => return Err("unexpected nat term".to_string()),
        }
    }
}

/// Evaluates `⊢ C_ENCODE_PKG sig0 [c0, c1, c2] cl_dst = mk_bytes_lit(expected_pkg)`.
fn admit_encode_pkg_eq_bytes(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    mk_fvar_id: u32,
    expected_pkg: &[u8],
    label: &str,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. Prove `⊢ C_CANON_TYPE HTY_BOOL = [0x01, 0,0,0,0, 0,0]` via `prov.canon_type_app`
    let canon_bool_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let nz = mk_nat_zero(tp.arena_mut());
        let c_cty = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
        let u_hb = unfold_const_app(core, &mut tp, C_HTY_BOOL, &[], &[])?;
        let rw_hb = tp.app_eq(c_cty, u_hb);
        let cta_r = ref_core(core, &mut tp, prov.canon_type_app)?;
        let cta_i = tp.inst_term(cta_r, vec![(0, nat, nz), (1, lhty, nil_ty)]);
        let eq0 = tp.trans(rw_hb, cta_i);
        let (_, _, rhs0) = dest_eq_res(&tp, eq0.concl, "cta rhs")?;
        let (bcons_h1, rest_app) = dest_app_res(&tp, rhs0, "cta bcons")?;
        let (_, tag_byte) = dest_app_res(&tp, bcons_h1, "cta tag")?;
        let e32 = prove_enc_le32_small(core, &mut tp, bundle, 0)?;
        let (_, t_e32, _) = dest_eq_res(&tp, e32.concl, "e32")?;
        let len_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let len_nil = tp.inst_type(len_nil_r, vec![(0, hty)]);
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let e16 = prove_enc_le16_small(core, &mut tp, bundle, 0)?;
        let e16_a = tp.app_eq(enc16_c, len_nil);
        let e16_rw = tp.trans(e16_a, e16);
        let (_, t_e16, _) = dest_eq_res(&tp, e16_rw.concl, "e16")?;
        let fmn_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fmn = tp.inst_type(fmn_r, vec![(0, hty), (1, byte)]);
        let ty_hb = tp.arena_mut().ty_fun(hty, bytes);
        let eq_fm = tp.inst_term(fmn, vec![(0, ty_hb, c_cty)]);
        let (_, t_fm, _) = dest_eq_res(&tp, eq_fm.concl, "fm")?;
        let rw_rest = rewrite_subterms(&mut tp, rest_app, &[(t_e32, e32), (t_e16, e16_rw), (t_fm, eq_fm)])?;
        let flat_rest = flatten_bytes_appends(&mut tp, nl, rw_rest)?;
        let (_, _, flat_tail) = dest_eq_res(&tp, flat_rest.concl, "cta tail")?;
        let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
        let r_tag = tp.refl(tag_byte);
        let ap_b = tp.app2_eq(bcons_c, r_tag, flat_rest);
        let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[tag_byte, flat_tail])?;
        let eq_rhs = tp.trans(ap_b, u_bc);
        let _ = tp.trans(eq0, eq_rhs);
        admit_tp(core, &tp, &format!("{label}_canon_bool"))?
    };

    // 2. Helper admitting `⊢ C_CANON_TERM (C_HTM_FVAR k HTY_BOOL) = mk_bytes_lit(...)`
    let admit_canon_fvar = |core_mut: &mut Core, k: u32, tag: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let hbool = mk_hty_bool(tp.arena_mut());
        let nk = mk_nat_lit(tp.arena_mut(), k);
        let ctf_r = ref_core(core_mut, &mut tp, prov.canon_term_fvar)?;
        let eq0 = tp.inst_term(ctf_r, vec![(0, nat, nk), (1, hty, hbool)]);
        let (_, _, rhs0) = dest_eq_res(&tp, eq0.concl, "cfv rhs0")?;
        let (bc1, rest_app) = dest_app_res(&tp, rhs0, "cfv bc1")?;
        let (_, tag_byte) = dest_app_res(&tp, bc1, "cfv tag")?;
        let eq_id = prove_enc_le32_small(core_mut, &mut tp, bundle, k)?;
        let (_, t_id, _) = dest_eq_res(&tp, eq_id.concl, "cfv tid")?;
        let eq_ty = ref_core(core_mut, &mut tp, canon_bool_h)?;
        let (_, t_ty, _) = dest_eq_res(&tp, eq_ty.concl, "cfv tty")?;
        let rw_rest = rewrite_subterms(&mut tp, rest_app, &[(t_id, eq_id), (t_ty, eq_ty)])?;
        let flat_rest = flatten_bytes_appends(&mut tp, nl, rw_rest)?;
        let (_, _, flat_tail) = dest_eq_res(&tp, flat_rest.concl, "cfv tail")?;
        let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
        let r_tag = tp.refl(tag_byte);
        let ap_b = tp.app2_eq(bcons_c, r_tag, flat_rest);
        let u_bc = unfold_const_app(core_mut, &mut tp, C_BCONS, &[], &[tag_byte, flat_tail])?;
        let eq_rhs = tp.trans(ap_b, u_bc);
        let _ = tp.trans(eq0, eq_rhs);
        admit_tp(core_mut, &tp, tag)
    };

    // 3. Prove `⊢ C_CANON_TERM (C_HTM_CONST 0 [HTY_BOOL]) = mk_bytes_lit(...)`
    let canon_eqc_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let hbool = mk_hty_bool(tp.arena_mut());
        let nz = mk_nat_zero(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let ty_l1 = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let ctc_r = ref_core(core, &mut tp, prov.canon_term_const)?;
        let eq0 = tp.inst_term(ctc_r, vec![(0, nat, nz), (1, lhty, ty_l1)]);
        let (_, _, rhs0) = dest_eq_res(&tp, eq0.concl, "ceqc rhs0")?;
        let (bc1, rest_app) = dest_app_res(&tp, rhs0, "ceqc bc1")?;
        let (_, tag_byte) = dest_app_res(&tp, bc1, "ceqc tag")?;
        let eq_ext = prove_enc_le32_small(core, &mut tp, bundle, 0)?;
        let (_, t_ext, _) = dest_eq_res(&tp, eq_ext.concl, "ceqc text")?;
        let eq_len = {
            let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let s1 = tp.inst_term(ln_cons, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let suc_ln = tp.app_eq(suc_c, ln_nil);
            let l1 = tp.trans(s1, suc_ln);
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let e16_1 = prove_enc_le16_small(core, &mut tp, bundle, 1)?;
            let ap16 = tp.app_eq(enc16_c, l1);
            tp.trans(ap16, e16_1)
        };
        let (_, t_len, _) = dest_eq_res(&tp, eq_len.concl, "ceqc tlen")?;
        let eq_fm = {
            let c_cty = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
            let fty = tp.arena_mut().ty_fun(hty, bytes);
            let fmc_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
            let fmc = tp.inst_type(fmc_r, vec![(0, hty), (1, byte)]);
            let fmn_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let fmn = tp.inst_type(fmn_r, vec![(0, hty), (1, byte)]);
            let fmc_i = tp.inst_term(fmc, vec![(0, fty, c_cty), (1, hty, hbool), (2, lhty, nil_ty)]);
            let fmn_i = tp.inst_term(fmn, vec![(0, fty, c_cty)]);
            let cb = ref_core(core, &mut tp, canon_bool_h)?;
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let s2 = tp.app2_eq(app_c, cb, fmn_i);
            let s3 = tp.trans(fmc_i, s2);
            flatten_bytes_appends(&mut tp, nl, s3)?
        };
        let (_, t_fm, _) = dest_eq_res(&tp, eq_fm.concl, "ceqc tfm")?;
        let rw_rest = rewrite_subterms(&mut tp, rest_app, &[(t_ext, eq_ext), (t_len, eq_len), (t_fm, eq_fm)])?;
        let flat_rest = flatten_bytes_appends(&mut tp, nl, rw_rest)?;
        let (_, _, flat_tail) = dest_eq_res(&tp, flat_rest.concl, "ceqc tail")?;
        let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
        let r_tag = tp.refl(tag_byte);
        let ap_b = tp.app2_eq(bcons_c, r_tag, flat_rest);
        let u_bc = unfold_const_app(core, &mut tp, C_BCONS, &[], &[tag_byte, flat_tail])?;
        let eq_rhs = tp.trans(ap_b, u_bc);
        let _ = tp.trans(eq0, eq_rhs);
        admit_tp(core, &tp, &format!("{label}_canon_eqc"))?
    };

    // 4. Combinator: given `⊢ C_CANON_TERM a = litA` and `⊢ C_CANON_TERM b = litB`,
    //    proves `⊢ C_CANON_TERM (C_HTM_EQ HTY_BOOL a b) = mk_bytes_lit(...)`!
    let admit_canon_eq = |core_mut: &mut Core, lhs_h: Hash, rhs_h: Hash, tag: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let htm = ty_htm(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let hbool = mk_hty_bool(tp.arena_mut());
        let s_lhs = ref_core(core_mut, &mut tp, lhs_h)?;
        let s_rhs = ref_core(core_mut, &mut tp, rhs_h)?;
        let (_, ct_lhs, _) = dest_eq_res(&tp, s_lhs.concl, "ceq lhs")?;
        let (_, ct_rhs, _) = dest_eq_res(&tp, s_rhs.concl, "ceq rhs")?;
        let (_, lhs_tm) = dest_app_res(&tp, ct_lhs, "ceq ltm")?;
        let (_, rhs_tm) = dest_app_res(&tp, ct_rhs, "ceq rtm")?;
        let u_eq = unfold_const_app(core_mut, &mut tp, C_HTM_EQ, &[], &[hbool, lhs_tm, rhs_tm])?;
        let (_, _, app_outer) = dest_eq_res(&tp, u_eq.concl, "ceq outer")?;
        let (ap_f1, _) = dest_app_res(&tp, app_outer, "ceq f1")?;
        let (_, app_inner) = dest_app_res(&tp, ap_f1, "ceq inner")?;
        let (ap_f2, _) = dest_app_res(&tp, app_inner, "ceq f2")?;
        let (_, eqc_tm) = dest_app_res(&tp, ap_f2, "ceq eqc")?;

        let c_ct = tp.arena_mut().mk_const0(C_CANON_TERM);
        let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let t13 = mk_byte_lit(tp.arena_mut(), 0x13);
        let cta_r = ref_core(core_mut, &mut tp, prov.canon_term_app)?;

        // Inner: `C_CANON_TERM (APP eqc_tm lhs_tm) = lit_in`
        let s_eqc = ref_core(core_mut, &mut tp, canon_eqc_h)?;
        let cta_in = tp.inst_term(cta_r, vec![(0, htm, eqc_tm), (1, htm, lhs_tm)]);
        let ap_in = tp.app2_eq(app_c, s_eqc, s_lhs);
        let fl_in = flatten_bytes_appends(&mut tp, nl, ap_in)?;
        let (_, _, fl_in_tail) = dest_eq_res(&tp, fl_in.concl, "ceq in tail")?;
        let r_t13_1 = tp.refl(t13);
        let bc_in = tp.app2_eq(bcons_c, r_t13_1, fl_in);
        let u_bc_in = unfold_const_app(core_mut, &mut tp, C_BCONS, &[], &[t13, fl_in_tail])?;
        let eq_in_lit = tp.trans_chain(&[cta_in, bc_in, u_bc_in]);

        // Outer: `C_CANON_TERM (C_HTM_EQ Bool lhs rhs) = C_CANON_TERM (APP app_inner rhs) = lit_out`
        let rw_eq = tp.app_eq(c_ct, u_eq);
        let cta_out = tp.inst_term(cta_r, vec![(0, htm, app_inner), (1, htm, rhs_tm)]);
        let ap_out = tp.app2_eq(app_c, eq_in_lit, s_rhs);
        let fl_out = flatten_bytes_appends(&mut tp, nl, ap_out)?;
        let (_, _, fl_out_tail) = dest_eq_res(&tp, fl_out.concl, "ceq out tail")?;
        let r_t13_2 = tp.refl(t13);
        let bc_out = tp.app2_eq(bcons_c, r_t13_2, fl_out);
        let u_bc_out = unfold_const_app(core_mut, &mut tp, C_BCONS, &[], &[t13, fl_out_tail])?;
        let _ = tp.trans_chain(&[rw_eq, cta_out, bc_out, u_bc_out]);
        admit_tp(core_mut, &tp, tag)
    };

    let fv0 = admit_canon_fvar(core, 0, &format!("{label}_fv0"))?;
    let fv1 = admit_canon_fvar(core, 1, &format!("{label}_fv1"))?;
    let fv2 = admit_canon_fvar(core, 2, &format!("{label}_fv2"))?;
    let fvmk = admit_canon_fvar(core, mk_fvar_id, &format!("{label}_fvmk"))?;
    let c0_h = admit_canon_eq(core, fv0, fv0, &format!("{label}_c0"))?;
    let c1_h = admit_canon_eq(core, fv1, fv1, &format!("{label}_c1"))?;
    let c2_h = admit_canon_eq(core, fv2, fv2, &format!("{label}_c2"))?;
    let lhs_h = admit_canon_eq(core, fvmk, fvmk, &format!("{label}_lhs"))?;
    let c12_h = admit_canon_eq(core, c1_h, c2_h, &format!("{label}_c12"))?;
    let rhs_h = admit_canon_eq(core, c0_h, c12_h, &format!("{label}_rhs"))?;
    let dst_h = admit_canon_eq(core, lhs_h, rhs_h, &format!("{label}_dst"))?;

    // 5. Evaluate `C_ENCODE_PKG sig0 [c0, c1, c2] cl_dst = mk_bytes_lit(expected_pkg)`
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig0 = mk_sig0(tp.arena_mut());
    let hbool = mk_hty_bool(tp.arena_mut());
    let c0 = { let _a218 = { let _a247 = mk_nat_lit(tp.arena_mut(), 0); mk_htm_fvar(tp.arena_mut(), _a247,  hbool) }; let _a219 = { let _a248 = mk_nat_lit(tp.arena_mut(), 0); mk_htm_fvar(tp.arena_mut(), _a248,  hbool) }; mk_htm_eq(tp.arena_mut(),  hbool, _a218, _a219) };
    let c1 = { let _a220 = { let _a249 = mk_nat_lit(tp.arena_mut(), 1); mk_htm_fvar(tp.arena_mut(), _a249,  hbool) }; let _a221 = { let _a250 = mk_nat_lit(tp.arena_mut(), 1); mk_htm_fvar(tp.arena_mut(), _a250,  hbool) }; mk_htm_eq(tp.arena_mut(),  hbool, _a220, _a221) };
    let c2 = { let _a222 = { let _a251 = mk_nat_lit(tp.arena_mut(), 2); mk_htm_fvar(tp.arena_mut(), _a251,  hbool) }; let _a223 = { let _a252 = mk_nat_lit(tp.arena_mut(), 2); mk_htm_fvar(tp.arena_mut(), _a252,  hbool) }; mk_htm_eq(tp.arena_mut(),  hbool, _a222, _a223) };
    let xmk = { let _a224 = mk_nat_lit(tp.arena_mut(), mk_fvar_id); mk_htm_fvar(tp.arena_mut(), _a224,  hbool) };
    let cl_dst = { let _a225 = mk_htm_eq(tp.arena_mut(), hbool, xmk, xmk); let _a226 = { let _a253 = mk_htm_eq(tp.arena_mut(), hbool, c1, c2); mk_htm_eq(tp.arena_mut(),  hbool,  c0, _a253) }; mk_htm_eq(tp.arena_mut(),  hbool, _a225, _a226) };
    let ctx = mk_htm_list(tp.arena_mut(), &[c0, c1, c2]);

    let u_pkg = unfold_const_app(core, &mut tp, C_ENCODE_PKG, &[], &[sig0, ctx, cl_dst])?;
    let tyc_e = archive_theories::logic::ty_pair(tp.arena_mut(), nat, nat);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let const_e = { let _a227 = archive_theories::logic::ty_pair(tp.arena_mut(), nat, hty); archive_theories::logic::ty_pair(tp.arena_mut(),  nat, _a227) };
    let lconst = ty_list(tp.arena_mut(), const_e);
    let nil_tyc = mk_nil(tp.arena_mut(), tyc_e);
    let nil_const = mk_nil(tp.arena_mut(), const_e);
    let fst_eq = tp.fst_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
    let snd_eq = tp.snd_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
    let (_, _, rhs_pkg0) = dest_eq_res(&tp, u_pkg.concl, "epkg")?;
    let (_, fst_tm, _) = dest_eq_res(&tp, fst_eq.concl, "fst")?;
    let (_, snd_tm, _) = dest_eq_res(&tp, snd_eq.concl, "snd")?;
    let u_pkg1 = { let _u23 = rewrite_subterms(&mut tp, rhs_pkg0, &[(fst_tm, fst_eq), (snd_tm, snd_eq)])?; tp.trans(u_pkg, _u23) };
    let (_, _, rhs_pkg) = dest_eq_res(&tp, u_pkg1.concl, "epkg1")?;

    let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
    let e0 = prove_enc_le32_small(core, &mut tp, bundle, 0)?;
    let ln_t = { let _u24 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_u24,  vec![(0, tyc_e)]) };
    let ln_c = { let _u25 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_u25,  vec![(0, const_e)]) };
    let eq_ntyc = { let _u26 = tp.app_eq(enc32_c, ln_t); tp.trans(_u26,  e0) };
    let eq_nc = { let _u27 = tp.app_eq(enc32_c, ln_c); tp.trans(_u27,  e0) };
    let (_, t_ntyc, _) = dest_eq_res(&tp, eq_ntyc.concl, "ntyc")?;
    let (_, t_nc, _) = dest_eq_res(&tp, eq_nc.concl, "nc")?;

    let c_et = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_TYC_ENTRY);
    let c_ec = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY);
    let fmn_t = { let _u28 = ref_core(core, &mut tp, prov.list_flatmap_nil)?; tp.inst_type(_u28,  vec![(0, tyc_e), (1, byte)]) };
    let eq_ft = { let _u29 = vec![(0, tp.arena_mut().ty_fun(tyc_e, bytes), c_et)]; tp.inst_term(fmn_t, _u29) };
    let fmn_c = { let _u30 = ref_core(core, &mut tp, prov.list_flatmap_nil)?; tp.inst_type(_u30,  vec![(0, const_e), (1, byte)]) };
    let eq_fc = { let _u31 = vec![(0, tp.arena_mut().ty_fun(const_e, bytes), c_ec)]; tp.inst_term(fmn_c, _u31) };
    let (_, t_ft, _) = dest_eq_res(&tp, eq_ft.concl, "ft")?;
    let (_, t_fc, _) = dest_eq_res(&tp, eq_fc.concl, "fc")?;

    // t_nctx = C_ENC_LE32 (LIST_LEN [c0, c1, c2]) = [3, 0, 0, 0]
    let eq_nctx = {
        let ln_nil = { let _u32 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_u32,  vec![(0, htm)]) };
        let ln_cons = { let _u33 = ref_core(core, &mut tp, prov.list_len_cons)?; tp.inst_type(_u33,  vec![(0, htm)]) };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let nil_h = mk_nil(tp.arena_mut(), htm);
        let l1 = mk_cons(tp.arena_mut(), htm, c2, nil_h);
        let l2 = mk_cons(tp.arena_mut(), htm, c1, l1);
        let e1 = { let _u34 = tp.inst_term(ln_cons, vec![(0, htm, c2), (1, lhtm, nil_h)]); let _u35 = tp.app_eq(suc_c, ln_nil); tp.trans(_u34, _u35) };
        let e2 = { let _u36 = tp.inst_term(ln_cons, vec![(0, htm, c1), (1, lhtm, l1)]); let _u37 = tp.app_eq(suc_c, e1); tp.trans(_u36, _u37) };
        let e3 = { let _u38 = tp.inst_term(ln_cons, vec![(0, htm, c0), (1, lhtm, l2)]); let _u39 = tp.app_eq(suc_c, e2); tp.trans(_u38, _u39) };
        let e32_3 = prove_enc_le32_small(core, &mut tp, bundle, 3)?;
        { let _u40 = tp.app_eq(enc32_c, e3); tp.trans(_u40,  e32_3) }
    };
    let (_, t_nctx, _) = dest_eq_res(&tp, eq_nctx.concl, "nctx")?;

    // t_fm_ctx = flatmap C_CANON_TERM [c0, c1, c2]
    let eq_fm_ctx = {
        let c_ct = tp.arena_mut().mk_const0(C_CANON_TERM);
        let fty = tp.arena_mut().ty_fun(htm, bytes);
        let fmc = { let _u41 = ref_core(core, &mut tp, prov.list_flatmap_cons)?; tp.inst_type(_u41,  vec![(0, htm), (1, byte)]) };
        let fmn = { let _u42 = ref_core(core, &mut tp, prov.list_flatmap_nil)?; tp.inst_type(_u42,  vec![(0, htm), (1, byte)]) };
        let nil_h = mk_nil(tp.arena_mut(), htm);
        let l1 = mk_cons(tp.arena_mut(), htm, c2, nil_h);
        let l2 = mk_cons(tp.arena_mut(), htm, c1, l1);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let s_c0 = ref_core(core, &mut tp, c0_h)?;
        let s_c1 = ref_core(core, &mut tp, c1_h)?;
        let s_c2 = ref_core(core, &mut tp, c2_h)?;
        let e0 = tp.inst_term(fmn, vec![(0, fty, c_ct)]);
        let e1 = { let _u43 = tp.inst_term(fmc, vec![(0, fty, c_ct), (1, htm, c2), (2, lhtm, nil_h)]); let _u44 = tp.app2_eq(app_c, s_c2, e0); tp.trans(_u43, _u44) };
        let e1 = flatten_bytes_appends(&mut tp, nl, e1)?;
        let e2 = { let _u45 = tp.inst_term(fmc, vec![(0, fty, c_ct), (1, htm, c1), (2, lhtm, l1)]); let _u46 = tp.app2_eq(app_c, s_c1, e1); tp.trans(_u45, _u46) };
        let e2 = flatten_bytes_appends(&mut tp, nl, e2)?;
        let e3 = { let _u47 = tp.inst_term(fmc, vec![(0, fty, c_ct), (1, htm, c0), (2, lhtm, l2)]); let _u48 = tp.app2_eq(app_c, s_c0, e2); tp.trans(_u47, _u48) };
        flatten_bytes_appends(&mut tp, nl, e3)?
    };
    let (_, t_fm_ctx, _) = dest_eq_res(&tp, eq_fm_ctx.concl, "fm_ctx")?;
    let s_dst = ref_core(core, &mut tp, dst_h)?;
    let (_, t_claim, _) = dest_eq_res(&tp, s_dst.concl, "claim")?;
    let rw_all = rewrite_subterms(
        &mut tp,
        rhs_pkg,
        &[
            (t_ntyc, eq_ntyc),
            (t_ft, eq_ft),
            (t_nc, eq_nc),
            (t_fc, eq_fc),
            (t_nctx, eq_nctx),
            (t_fm_ctx, eq_fm_ctx),
            (t_claim, s_dst),
        ],
    )?;
    let eq_flat = { let _a228 = tp.trans(u_pkg1, rw_all); flatten_bytes_appends(&mut tp,  nl, _a228)? };
    let expected_lit = mk_bytes_lit(tp.arena_mut(), expected_pkg);
    let (_, _, actual_rhs) = dest_eq_res(&tp, eq_flat.concl, "epkg final")?;
    if actual_rhs != expected_lit {
        return Err(format!("{label}: C_ENCODE_PKG literal mismatch"));
    }
    admit_tp(core, &tp, &format!("{label}_encode_pkg_eq"))
}

fn prove_nat_to_byte_lit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u8,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let vu = mk_nat_lit(tp.arena_mut(), u32::from(val));
    let u_b = prove_cf_unary_eq_num(tp, prov, num, u32::from(val));
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let (_, m_eq) = prove_cf_div_mod(tp, prov, num, u64::from(val), 256)?;
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let mod_rw = tp.app2_eq(mod_c, u_b, p8_eq);
    let bton_r = ref_core(core, tp, prov.byte_to_nat_of_nat)?;
    let bton_i = tp.inst_term(bton_r, vec![(0, nat, vu)]);
    let btn = prove_cf_byte_to_nat(tp, prov, num, val);
    let btn_s = tp.sym(btn);
    let eq_btn = tp.trans_chain(&[bton_i, mod_rw, m_eq, btn_s]);
    let inj_r = ref_core(core, tp, bundle.hoare.byte_to_nat_inj)?;
    let ntb_vu = archive_theories::prov_holw_v2::mk_nat_to_byte(tp.arena_mut(), vu);
    let bl = mk_byte_lit(tp.arena_mut(), val);
    let inj_i = tp.inst_term(inj_r, vec![(0, byte, ntb_vu), (1, byte, bl)]);
    Ok(tp.mp(l, inj_i, eq_btn))
}

fn prove_enc_le16_small(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    v: u16,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let v_u = mk_nat_lit(tp.arena_mut(), u32::from(v));
    let u_e = unfold_const_app(core, tp, C_ENC_LE16, &[], &[v_u])?;
    let u_v = prove_cf_unary_eq_num(tp, prov, num, u32::from(v));
    let p8 = ref_core(core, tp, num.pow2_8_eq_num)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let (q, _) = prove_cf_div_mod(tp, prov, num, u64::from(v), 256)?;
    let b0 = (v & 0xFF) as u8;
    let b1 = (v >> 8) as u8;
    let nb0 = prove_nat_to_byte_lit(core, tp, bundle, b0)?;
    let q_ap = tp.app2_eq(div_c, u_v, p8);
    let ub1 = prove_cf_unary_eq_num(tp, prov, num, u32::from(b1));
    let ub1_sym = tp.sym(ub1);
    let q_eq = tp.trans_chain(&[q_ap, q, ub1_sym]);
    let bl1 = prove_nat_to_byte_lit(core, tp, bundle, b1)?;
    let ntb_q = tp.app_eq(ntb_c, q_eq);
    let nb1 = tp.trans(ntb_q, bl1);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let bnil_eq = unfold_const_app(core, tp, C_BNIL, &[], &[])?;
    let (_, _, nil_b) = dest_eq_res(tp, bnil_eq.concl, "bnil")?;
    let (_, _, b1_lit) = dest_eq_res(tp, nb1.concl, "b1l")?;
    let c1_raw = tp.app2_eq(bcons_c, nb1, bnil_eq);
    let c1_u = unfold_const_app(core, tp, C_BCONS, &[], &[b1_lit, nil_b])?;
    let c1 = tp.trans(c1_raw, c1_u);
    let (_, _, t1_lit) = dest_eq_res(tp, c1.concl, "t1l")?;
    let (_, _, b0_lit) = dest_eq_res(tp, nb0.concl, "b0l")?;
    let c0_raw = tp.app2_eq(bcons_c, nb0, c1);
    let c0_u = unfold_const_app(core, tp, C_BCONS, &[], &[b0_lit, t1_lit])?;
    let c0 = tp.trans(c0_raw, c0_u);
    Ok(tp.trans(u_e, c0))
}

fn prove_enc_le32_small(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    v: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let v_u = mk_nat_lit(tp.arena_mut(), v);
    let u_e = unfold_const_app(core, tp, C_ENC_LE32, &[], &[v_u])?;
    let u_v = prove_cf_unary_eq_num(tp, prov, num, v);
    let p8 = ref_core(core, tp, num.pow2_8_eq_num)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let bs = v.to_le_bytes();
    let (q1, _) = prove_cf_div_mod(tp, prov, num, u64::from(v), 256)?;
    let (q2, _) = prove_cf_div_mod(tp, prov, num, u64::from(v >> 8), 256)?;
    let (q3, _) = prove_cf_div_mod(tp, prov, num, u64::from(v >> 16), 256)?;

    let e0 = prove_nat_to_byte_lit(core, tp, bundle, bs[0])?;
    let d1_a = tp.app2_eq(div_c, u_v, p8);
    let d1 = tp.trans(d1_a, q1);
    let ub1 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[1]));
    let ub1_s = tp.sym(ub1);
    let d1_u = tp.trans(d1, ub1_s);
    let ntb_d1 = tp.app_eq(ntb_c, d1_u);
    let bl1 = prove_nat_to_byte_lit(core, tp, bundle, bs[1])?;
    let e1 = tp.trans(ntb_d1, bl1);

    let d2_a = tp.app2_eq(div_c, d1, p8);
    let d2 = tp.trans(d2_a, q2);
    let ub2 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[2]));
    let ub2_s = tp.sym(ub2);
    let d2_u = tp.trans(d2, ub2_s);
    let ntb_d2 = tp.app_eq(ntb_c, d2_u);
    let bl2 = prove_nat_to_byte_lit(core, tp, bundle, bs[2])?;
    let e2 = tp.trans(ntb_d2, bl2);

    let d3_a = tp.app2_eq(div_c, d2, p8);
    let d3 = tp.trans(d3_a, q3);
    let ub3 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[3]));
    let ub3_s = tp.sym(ub3);
    let d3_u = tp.trans(d3, ub3_s);
    let ntb_d3 = tp.app_eq(ntb_c, d3_u);
    let bl3 = prove_nat_to_byte_lit(core, tp, bundle, bs[3])?;
    let e3 = tp.trans(ntb_d3, bl3);

    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let mut tail_eq = unfold_const_app(core, tp, C_BNIL, &[], &[])?;
    for ei in [e3, e2, e1, e0] {
        let (_, _, t_lit) = dest_eq_res(tp, tail_eq.concl, "le32 tail")?;
        let (_, _, b_lit) = dest_eq_res(tp, ei.concl, "le32 b")?;
        let raw = tp.app2_eq(bcons_c, ei, tail_eq);
        let u = unfold_const_app(core, tp, C_BCONS, &[], &[b_lit, t_lit])?;
        tail_eq = tp.trans(raw, u);
    }
    Ok(tp.trans(u_e, tail_eq))
}

fn flatten_bytes_appends(
    tp: &mut TheoryProof<'_>,
    nl: &archive_theories::nat_list::NatListHashes,
    eq_in: Step,
) -> Result<Step, String> {
    let (_, _, rhs) = dest_eq_res(tp, eq_in.concl, "flatten")?;
    let eq_r = flatten_bytes_term(tp, nl, rhs)?;
    Ok(tp.trans(eq_in, eq_r))
}

fn flatten_bytes_term(
    tp: &mut TheoryProof<'_>,
    nl: &archive_theories::nat_list::NatListHashes,
    tm: TermId,
) -> Result<Step, String> {
    let byte = ty_byte(tp.arena_mut());
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    if let Ok((f1, rhs)) = dest_app_res(tp, tm, "flat1") {
        if let Ok((c, lhs)) = dest_app_res(tp, f1, "flat2") {
            if c == app_c {
                let eq_l = flatten_bytes_term(tp, nl, lhs)?;
                let eq_r = flatten_bytes_term(tp, nl, rhs)?;
                let (_, _, l_lit) = dest_eq_res(tp, eq_l.concl, "fl l")?;
                let (_, _, r_lit) = dest_eq_res(tp, eq_r.concl, "fl r")?;
                let s1 = tp.app2_eq(app_c, eq_l, eq_r);
                let s2 = eval_append_cons_chain(tp, nl, l_lit, r_lit)?;
                return Ok(tp.trans(s1, s2));
            }
        }
    }
    Ok(tp.refl(tm))
}

fn eval_append_cons_chain(
    tp: &mut TheoryProof<'_>,
    nl: &archive_theories::nat_list::NatListHashes,
    lhs: TermId,
    rhs: TermId,
) -> Result<Step, String> {
    let byte = ty_byte(tp.arena_mut());
    let nil_b = mk_nil(tp.arena_mut(), byte);
    let cons_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
    let mut elems = Vec::new();
    let mut tails = Vec::new();
    let mut cur = lhs;
    while cur != nil_b {
        let (f1, tl) = dest_app_res(tp, cur, "cons tl")?;
        let (_, hd) = dest_app_res(tp, f1, "cons hd")?;
        elems.push(hd);
        tails.push(tl);
        cur = tl;
    }
    let mut eq = append_nil_step(tp, nl, byte, rhs);
    for i in (0..elems.len()).rev() {
        let step_c = append_cons_step(tp, nl, byte, elems[i], tails[i], rhs);
        let r_el = tp.refl(elems[i]);
        let lift = tp.app2_eq(cons_c, r_el, eq);
        eq = tp.trans(step_c, lift);
    }
    Ok(eq)
}

/// Admits the 3 `step_load_trap` `0x07` lemmas (`OP_LOAD8`, `OP_LOAD32`, `OP_LOAD64`):
/// when `!(ea + width <= C_VM_MEM_BYTES)`, `C_VM_STEP_SPEC` returns `StepHalt(C_VM_TRAP)`.
fn admit_load_trap_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<[Hash; 3], String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let steps = &bundle.steps;
    let mut out = [Hash::default(); 3];

    for (idx, &(op_code, width, name)) in [
        (OP_LOAD8, 1u32, "darwin_step_load8_trap"),
        (OP_LOAD32, 4u32, "darwin_step_load32_trap"),
        (OP_LOAD64, 8u32, "darwin_step_load64_trap"),
    ]
    .iter()
    .enumerate()
    {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog_ty = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr_ty = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog_ty);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, _dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let pl = mk_prog_len(&mut a, vp);
        let h_pc = mk_nat_lt(&mut a, vpc, pl);
        let pf = mk_prog_fetch(&mut a, vp, vpc);
        let h_ft = a.mk_eq_typed(w32, pf, vw);
        let n_op = mk_cf_num(&mut a, u64::from(op_code));
        let h_op = a.mk_eq_typed(nat, op_tm, n_op);
        let r_fa = a.mk_app(vregs, fa_tm);
        let ra_tm = mk_nat_of_bv64(&mut a, r_fa);
        let ea_tm = mk_nat_add(&mut a, ra_tm, fb_tm);
        let nw = mk_nat_lit(&mut a, width);
        let end_tm = mk_nat_add(&mut a, ea_tm, nw);
        let mem_cap = a.mk_const0(C_VM_MEM_BYTES);
        let inb_tm = mk_nat_le(&mut a, end_tm, mem_cap);
        let not_inb = mk_c_not(&mut a, inb_tm);

        let mut tp = TheoryProof::new(&mut a);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_ninb = tp.assume(not_inb);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let sym_op = tp.sym(a_op);
            let eq_k = tp.trans(sym_op, a_eq);
            let neq = prove_cf_neq(tp, prov, num, u64::from(op_code), k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_r = ref_core(core, &mut tp, steps.step_nonstore_dispatch)?;
        let disp_i = tp.inst_term(
            disp_r,
            vec![(0, prog_ty, vp), (1, nat, vpc), (2, w32, vw), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_r = ref_core(core, &mut tp, steps.step_nonstore_ctrl_unf)?;
        let ctrl_i = tp.inst_term(ctrl_r, vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)]);
        let (opk_tm, ctrl_opk) = reduce_ctrl_to_op(&mut tp, prov, num, ctrl_i, a_op, u32::from(op_code))?;
        let (p1, trap_tm) = dest_app_res(&tp, opk_tm, "ldt trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "ldt cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "ldt ok")?;
        let a_ok = tp.assume(ok_tm);
        let p_inb = tp.conj_r(l, a_ok);
        let fls_inb = tp.not_elim(l, a_ninb, p_inb);
        let nok = tp.not_intro(l, ok_tm, fls_inb);
        let cf_ok = cond_if_false(&mut tp, l, cr_ty, ok_tm, cont_tm, trap_tm, nok);
        let ctrl_final = tp.trans(ctrl_opk, cf_ok);
        let ns_r = ref_core(core, &mut tp, steps.step_nonstore_unf)?;
        let ns_i = tp.inst_term(ns_r, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_halt(&mut tp, prov, ns_i, ctrl_final)?;
        let full = tp.trans(s_disp, ns_done);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, not_inb], full);
        out[idx] = admit_tp(core, &tp, name)?;
    }
    Ok(out)
}

fn mk_word_fields(a: &mut HolArena, w: TermId) -> (TermId, TermId, TermId, TermId) {
    let byte = ty_byte(a);
    let bb = archive_theories::logic::ty_pair(a, byte, byte);
    let lo = archive_theories::logic::mk_fst(a, bb, bb, w);
    let hi = archive_theories::logic::mk_snd(a, bb, bb, w);
    let b0 = archive_theories::logic::mk_fst(a, byte, byte, lo);
    let b1 = archive_theories::logic::mk_snd(a, byte, byte, lo);
    let b2 = archive_theories::logic::mk_fst(a, byte, byte, hi);
    let b3 = archive_theories::logic::mk_snd(a, byte, byte, hi);
    (
        archive_theories::prov_holw_v2::mk_byte_to_nat(a, b0),
        archive_theories::prov_holw_v2::mk_byte_to_nat(a, b1),
        archive_theories::prov_holw_v2::mk_byte_to_nat(a, b2),
        archive_theories::prov_holw_v2::mk_byte_to_nat(a, b3),
    )
}

const NONSTORE_OPS: [u32; 20] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22,
];

fn reduce_ctrl_to_op(
    tp: &mut TheoryProof<'_>,
    prov: &archive_theories::prov_holw_v2::ProvHolwV2Theorems,
    num: &checker_forge::CfNumTheorems,
    ctrl_unf: Step,
    op_eq_num: Step,
    target_op: u32,
) -> Result<(TermId, Step), String> {
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let cr = ty_ctrl_res(tp.arena_mut());
    let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
    let mut cur_eq = ctrl_unf;
    for &code in &NONSTORE_OPS {
        let (_, _, cur_rhs) = dest_eq_res(tp, cur_eq.concl, "ctrl cond")?;
        let (p1, else_br) = dest_app_res(tp, cur_rhs, "ctrl else")?;
        let (p2, then_br) = dest_app_res(tp, p1, "ctrl then")?;
        let (_, guard_eq) = dest_app_res(tp, p2, "ctrl guard")?;
        let k_eq_num = prove_cf_unary_eq_num(tp, prov, num, code);
        let guard_rw = tp.app2_eq(eq_nat_c, op_eq_num, k_eq_num);
        if code == target_op {
            let num_k = mk_cf_num(tp.arena_mut(), u64::from(code));
            let r_nk = tp.refl(num_k);
            let guard_holds = tp.eq_mp_rev(guard_rw, r_nk);
            let ct = checker_forge::proof_helpers::cond_if_true(tp, l, cr, guard_eq, then_br, else_br, guard_holds);
            return Ok((then_br, tp.trans(cur_eq, ct)));
        } else {
            let neq_num = prove_cf_neq(tp, prov, num, u64::from(target_op), u64::from(code))?;
            let a_g = tp.assume(guard_eq);
            let g_num = tp.eq_mp(guard_rw, a_g);
            let fls = tp.not_elim(l, neq_num, g_num);
            let not_g = tp.not_intro(l, guard_eq, fls);
            let cf = cond_if_false(tp, l, cr, guard_eq, then_br, else_br, not_g);
            cur_eq = tp.trans(cur_eq, cf);
        }
    }
    Err(format!("unknown nonstore op {target_op}"))
}

fn reduce_nonstore_halt(
    tp: &mut TheoryProof<'_>,
    prov: &archive_theories::prov_holw_v2::ProvHolwV2Theorems,
    ns_unf: Step,
    ctrl_eq: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let sr_ty = archive_theories::chkvm::ty_step_res(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let mem_ro_ty = archive_theories::logic::ty_pair(tp.arena_mut(), mem_ty, nat);
    let pc_rest_ty = archive_theories::logic::ty_pair(tp.arena_mut(), nat, mem_ro_ty);
    let rp_ty = archive_theories::logic::ty_pair(tp.arena_mut(), regs_ty, nat);
    let vmr_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
    let rest_ty = archive_theories::logic::ty_pair(tp.arena_mut(), vmr_ty, rp_ty);
    let (_, _, ctrl_rhs) = dest_eq_res(tp, ctrl_eq.concl, "ns_halt ctrl")?;
    let (p_flag, rest_tm) = dest_app_res(tp, ctrl_rhs, "ns_halt rest")?;
    let (_, flag_tm) = dest_app_res(tp, p_flag, "ns_halt flag")?;
    let (p_res, rp_tm) = dest_app_res(tp, rest_tm, "ns_halt rp")?;
    let (_, res_tm) = dest_app_res(tp, p_res, "ns_halt res")?;

    // Project `regs, pc, mem` out of `st = (regs, (pc, (mem, ro)))` to match `ns_rhs`.
    let (_, ns_lhs, ns_rhs) = dest_eq_res(tp, ns_unf.concl, "ns_halt rhs")?;
    let (ns_f_w, st_tm) = dest_app_res(tp, ns_lhs, "ns_halt st")?;
    let (_, w_tm) = dest_app_res(tp, ns_f_w, "ns_halt w")?;
    let (sp1, pc_rest_tm) = dest_app_res(tp, st_tm, "ns_halt pc_rest")?;
    let (_, regs_tm) = dest_app_res(tp, sp1, "ns_halt regs")?;
    let (sp2, mem_ro_tm) = dest_app_res(tp, pc_rest_tm, "ns_halt mem_ro")?;
    let (_, pc_tm) = dest_app_res(tp, sp2, "ns_halt pc")?;
    let (sp3, ro_tm) = dest_app_res(tp, mem_ro_tm, "ns_halt ro")?;
    let (_, mem_tm) = dest_app_res(tp, sp3, "ns_halt mem")?;

    let fst_pr = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![nat, mem_ro_ty]);
    let snd_pr = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![nat, mem_ro_ty]);
    let fst_mr = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![mem_ty, nat]);
    let ctrl_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_STEP_NONSTORE_CTRL);

    let regs_proj = tp.fst_pair_step(l, regs_ty, pc_rest_ty, regs_tm, pc_rest_tm);
    let pr_proj = tp.snd_pair_step(l, regs_ty, pc_rest_ty, regs_tm, pc_rest_tm);
    let pc_proj = {
        let s1 = tp.app_eq(fst_pr, pr_proj);
        let s2 = tp.fst_pair_step(l, nat, mem_ro_ty, pc_tm, mem_ro_tm);
        tp.trans(s1, s2)
    };
    let mr_proj = {
        let s1 = tp.app_eq(snd_pr, pr_proj);
        let s2 = tp.snd_pair_step(l, nat, mem_ro_ty, pc_tm, mem_ro_tm);
        tp.trans(s1, s2)
    };
    let mem_proj = {
        let s1 = tp.app_eq(fst_mr, mr_proj);
        let s2 = tp.fst_pair_step(l, mem_ty, nat, mem_tm, ro_tm);
        tp.trans(s1, s2)
    };
    let rw = tp.refl(w_tm);
    let ctrl_ap = tp.app_many_eq(ctrl_c, &[rw, regs_proj, pc_proj, mem_proj]);
    let ctrl_full = tp.trans(ctrl_ap, ctrl_eq);
    let (_, ctrl_full_lhs, _) = dest_eq_res(tp, ctrl_full.concl, "ns_halt ctrl_full")?;

    let rw_ctrl = rewrite_subterms(tp, ns_rhs, &[(ctrl_full_lhs, ctrl_full)])?;
    let s1 = tp.trans(ns_unf, rw_ctrl);
    let (_, _, rhs1) = dest_eq_res(tp, s1.concl, "ns_halt rhs1")?;
    let (c_p1, else_br) = dest_app_res(tp, rhs1, "ns_halt else")?;
    let (c_p2, then_br) = dest_app_res(tp, c_p1, "ns_halt then")?;
    let (_, cond_tm) = dest_app_res(tp, c_p2, "ns_halt cond")?;

    let fst_eq = tp.fst_pair_step(l, b, rest_ty, flag_tm, rest_tm);
    let not_cond = {
        let a_c = tp.assume(cond_tm);
        let fls = tp.eq_mp(fst_eq, a_c);
        tp.not_intro(l, cond_tm, fls)
    };
    let cf = cond_if_false(tp, l, sr_ty, cond_tm, then_br, else_br, not_cond);
    let s2 = tp.trans(s1, cf);
    let snd1 = tp.snd_pair_step(l, b, rest_ty, flag_tm, rest_tm);
    let fst2 = tp.fst_pair_step(l, vmr_ty, rp_ty, res_tm, rp_tm);
    let fst_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![vmr_ty, rp_ty]);
    let fst_snd = tp.app_eq(fst_c, snd1);
    let res_eq = tp.trans(fst_snd, fst2);
    let (_, _, rhs2) = dest_eq_res(tp, s2.concl, "ns_halt rhs2")?;
    let (sh_c, _) = dest_app_res(tp, rhs2, "ns_halt sh_c")?;
    let sh_res = tp.app_eq(sh_c, res_eq);
    Ok(tp.trans(s2, sh_res))
}

/// Steps ONE read-only `ChkISA` instruction (any non-store, non-div, non-halt instruction)
/// backward under `InvMemRo vmem0 vro0` (preserving `mem == vmem0 /\ ro == vro0`!), handling
/// `OP_LOAD8`/`OP_LOAD32`/`OP_LOAD64` out-of-bounds traps automatically via `load_traps`!
#[allow(clippy::too_many_arguments)]
fn step_ro_instr_backward(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog: &ProgTreeNode,
    compiled: &CompiledChecker,
    len_cache: &mut HashMap<TermId, Step>,
    load_traps: &[Hash; 3],
    sink_rej_h: Hash,
    pc: usize,
    fuel_opt: Option<TermId>,
    inv_mem_ro: TermId,
    goal_tm: TermId,
    next_safe: Step,
) -> Result<Step, String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
    let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
    let vro = tp.arena_mut().mk_fvar(32, nat);
    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);

    let word = compiled
        .instr_at(pc)
        .ok_or_else(|| format!("step_ro_instr_backward: missing instr at pc {pc}"))?;
    let [op, _dst, fa, fb] = word;

    // JZ guard to `pc_reject`
    if op == OP_JZ {
        let tgt = usize::from(u16::from_le_bytes([fa, fb]));
        let rej_pc = usize::from(
            compiled
                .pc_reject
                .ok_or_else(|| "missing pc_reject".to_string())?,
        );
        if tgt != rej_pc {
            return Err(format!("step_ro_instr_backward: JZ at pc {pc} targets {tgt}, expected pc_reject {rej_pc}"));
        }
        let step_eq = prove_vm_step_at_pc_norm(
            core, tp, chkvm, num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[],
        )?;
        let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "jz srhs")?;
        let (_, st_tm) = dest_app_res(tp, srhs, "jz st")?;
        let (_, pc_cond, _, _) = checker_forge::synth::dest_vm_state_fields(tp, st_tm, "jz st")?;
        let (p1, _) = dest_app_res(tp, pc_cond, "jz f")?;
        let (p2, _) = dest_app_res(tp, p1, "jz t")?;
        let (_, cond_body) = dest_app_res(tp, p2, "jz cond")?;
        let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
        let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
        let rw_c = { let _a230 = &[(cond_body, tp.sym(bt_c))]; rewrite_subterms(tp,  srhs, _a230)? };
        let step_l = tp.trans(step_eq, rw_c);
        let app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let h_step = { let _u49 = tp.disch(l, app, step_l); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u49) };

        let c_app = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
        let not_c = mk_c_not(tp.arena_mut(), c_app);
        let h_pt = {
            let a_i = tp.assume(app);
            let a_c = tp.assume(c_app);
            let _ = a_c;
            { let _u50 = tp.disch_many(l, &[app, c_app], a_i); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u50) }
        };
        let h_pf = {
            let a_i = tp.assume(app);
            let a_nc = tp.assume(not_c);
            let _ = a_nc;
            { let _u51 = tp.disch_many(l, &[app, not_c], a_i); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u51) }
        };

        // Lift sink_rej_h (`C_CF_SAFE P rej_pc (\_ _ _. TRUE) vg`) to `inv_mem_ro` (and `C_CF_SAFE_LT` if inside While)
        let h_rej = {
            let sr = ref_core(core, tp, sink_rej_h)?;
            let sr_g = { let _u52 = vec![(2, tp.arena().ty_bool(), goal_tm)]; tp.inst_term(sr, _u52) };
            let tru_inv = { let _a231 = mk_c_true(tp.arena_mut()); mk_lam_many(tp.arena_mut(),  &[(30, regs_ty), (31, mem_ty), (32, nat)], _a231) };
            let sw = ref_core(core, tp, vm.safe_weaken)?;
            let rej_tm = mk_cf_num(tp.arena_mut(), rej_pc as u64);
            let sw_i = { let _u53 = vec![(0, prog_ty, prog.term()), (1, nat, rej_tm), (2, inv_ty, inv_mem_ro), (3, inv_ty, tru_inv), (4, tp.arena().ty_bool(), goal_tm)]; tp.inst_term(
                sw, _u53, 
            ) };
            let imp_t = {
                let tr = tp.truth(l);
                let bt_t = tp.beta_n(tru_inv, &[vregs, vmem, vro]);
                let p_t = tp.eq_mp_rev(bt_t, tr);
                { let _u54 = tp.disch(l, app, p_t); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u54) }
            };
            let s_all = tp.mp_many(l, sw_i, &[imp_t, sr_g]);
            if let Some(vf) = fuel_opt {
                let s2lt = ref_core(core, tp, vm.safe_lt_from_safe)?;
                let b_ty = tp.arena().ty_bool();
                let s2lt_i = tp.inst_term(
                    s2lt,
                    vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, rej_tm), (3, inv_ty, inv_mem_ro), (4, b_ty, goal_tm)],
                );
                tp.mp(l, s2lt_i, s_all)
            } else {
                s_all
            }
        };

        let pct_tm = mk_cf_num(tp.arena_mut(), tgt as u64);
        let pcf_tm = mk_cf_num(tp.arena_mut(), (pc + 1) as u64);
        return checker_forge::synth::prove_safe_jz_step(
            core, tp, bundle, prog.term(), fuel_opt, pc_tm, pct_tm, pcf_tm,
            inv_mem_ro, inv_mem_ro, inv_mem_ro, cond_lam, goal_tm,
            h_step, h_pt, h_pf, h_rej, next_safe,
        );
    }

    // OP_LOAD8 / OP_LOAD32 / OP_LOAD64: split on `inb = (ea + width <= C_VM_MEM_BYTES)`!
    if matches!(op, OP_LOAD8 | OP_LOAD32 | OP_LOAD64) {
        let (trap_idx, width) = match op {
            OP_LOAD8 => (0usize, 1u32),
            OP_LOAD32 => (1usize, 4u32),
            _ => (2usize, 8u32),
        };
        let n_fa = mk_cf_num(tp.arena_mut(), u64::from(fa));
        let n_fb = mk_cf_num(tp.arena_mut(), u64::from(fb));
        let nw = mk_cf_num(tp.arena_mut(), u64::from(width));
        let r_fa = tp.arena_mut().mk_app(vregs, n_fa);
        let ra_tm = mk_nat_of_bv64(tp.arena_mut(), r_fa);
        let ea_tm = mk_nat_add(tp.arena_mut(), ra_tm, n_fb);
        let end_tm = mk_nat_add(tp.arena_mut(), ea_tm, nw);
        let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
        let inb_tm = mk_nat_le(tp.arena_mut(), end_tm, cap_tm);
        let not_inb = mk_c_not(tp.arena_mut(), inb_tm);

        let inv_inb = {
            let base = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
            { let _a232 = mk_c_and(tp.arena_mut(), base, inb_tm); mk_lam_many(tp.arena_mut(),  &[(30, regs_ty), (31, mem_ty), (32, nat)], _a232) }
        };
        let inv_oob = {
            let base = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
            { let _a233 = mk_c_and(tp.arena_mut(), base, not_inb); mk_lam_many(tp.arena_mut(),  &[(30, regs_ty), (31, mem_ty), (32, nat)], _a233) }
        };

        // Branch 1: in-bounds -> normal step preserving `inv_mem_ro`
        let safe_inb = {
            let app_inb = mk_app3(tp.arena_mut(), inv_inb, vregs, vmem, vro);
            let a_inb_app = tp.assume(app_inb);
            let bt_inb = tp.beta_n(inv_inb, &[vregs, vmem, vro]);
            let cj = tp.eq_mp(bt_inb, a_inb_app);
            let p_base = tp.conj_l(l, cj);
            let p_inb = tp.conj_r(l, cj);
            let step_eq = prove_vm_step_at_pc_norm(
                core, tp, chkvm, num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[p_inb],
            )?;
            let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "ld srhs")?;
            let (_, st_tm) = dest_app_res(tp, srhs, "ld st")?;
            let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(tp, st_tm, "ld st")?;
            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let nr_sym = { let _u55 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_u55) };
            let nm_sym = { let _u56 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_u56) };
            let step_l = { let _u57 = rewrite_subterms(tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _u57) };
            let h_step = { let _u58 = tp.disch(l, app_inb, step_l); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u58) };

            let bt_imr1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
            let p_mr = tp.eq_mp(bt_imr1, p_base);
            let bt_imr2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
            let p_af = tp.eq_mp_rev(bt_imr2, p_mr);
            let ap = { let _u59 = { let _u181 = tp.app_eq(inv_mem_ro, nr_sym); tp.mk_comb(_u181,  nm_sym) }; let _u60 = tp.refl(vro); tp.mk_comb(_u59, _u60) };
            let p_post = tp.eq_mp(ap, p_af);
            let h_post = { let _u61 = tp.disch(l, app_inb, p_post); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u61) };
            prove_safe_step_cont(
                core, tp, bundle, prog.term(), fuel_opt, pc_tm, pc2_tm, inv_inb, inv_mem_ro,
                goal_tm, nr_tm, nm_tm, h_step, h_post, next_safe,
            )?
        };

        // Branch 2: out-of-bounds -> StepHalt(C_VM_TRAP) -> non-accept -> safe!
        let safe_oob = {
            let app_oob = mk_app3(tp.arena_mut(), inv_oob, vregs, vmem, vro);
            let a_oob_app = tp.assume(app_oob);
            let bt_oob = tp.beta_n(inv_oob, &[vregs, vmem, vro]);
            let p_ninb_num = { let _u62 = tp.eq_mp(bt_oob, a_oob_app); tp.conj_r(l, _u62) };

            let (_, h_ft) = prog.prove_fetch(core, tp, chkvm, num, len_cache, pc)?;
            let (_, _, w_tm) = dest_eq_res(tp, h_ft.concl, "ld trap w")?;
            let h_pc = {
                let pl_eq = prog.prove_len(core, tp, chkvm, num, len_cache)?;
                let lt_n = prove_cf_lt(tp, prov, num, pc as u64, (compiled.code.len() / 4) as u64)?;
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                { let _u63 = { let _u182 = tp.refl(pc_tm); tp.app2_eq(lt_c, _u182,  pl_eq) }; tp.eq_mp_rev(_u63,  lt_n) }
            };
            let w_unp = prove_cf_word32_unpack(tp, num, word);
            let [eb0, _eb1, eb2, eb3] = unpack_word32_byte_eqs(tp, l, w_unp)?;
            let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
            let op_eq = { let _u64 = tp.app_eq(btn_c, eb0); let _u65 = prove_cf_byte_to_nat(tp, prov, num, op); tp.trans(_u64, _u65) };
            let fa_eq = { let _u66 = tp.app_eq(btn_c, eb2); let _u67 = prove_cf_byte_to_nat(tp, prov, num, fa); tp.trans(_u66, _u67) };
            let fb_eq = { let _u68 = tp.app_eq(btn_c, eb3); let _u69 = prove_cf_byte_to_nat(tp, prov, num, fb); tp.trans(_u68, _u69) };
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let ra_eq = { let _u70 = { let _u183 = tp.refl(vregs); tp.mk_comb(_u183,  fa_eq) }; tp.app_eq(rep_c, _u70) };
            let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
            let w_eq = prove_cf_unary_eq_num(tp, prov, num, width);
            let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
            let inb_rw = { let _u71 = tp.refl(cap_tm); tp.app2_eq(le_c,  end_eq, _u71) };
            let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
            let p_ninb_raw = { let _u72 = tp.app_eq(not_c, inb_rw); tp.eq_mp_rev(_u72,  p_ninb_num) };

            let lt_r = ref_core(core, tp, load_traps[trap_idx])?;
            let lt_i = { let _u73 = vec![(0, prog_ty, prog.term()), (1, nat, pc_tm), (2, ty_word32(tp.arena_mut()), w_tm), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)]; tp.inst_term(
                lt_r, _u73, 
            ) };
            let step_trap = tp.mp_many(l, lt_i, &[h_pc, h_ft, op_eq, p_ninb_raw]);
            let h_step = { let _u74 = tp.disch(l, app_oob, step_trap); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u74) };
            let trap_c = tp.arena_mut().mk_const0(C_VM_TRAP);
            let trap_neq = ref_core(core, tp, chkvm.vm_trap_neq_accept)?;
            let vmr_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
            let b_ty = tp.arena().ty_bool();
            let sh_h = if let Some(vf) = fuel_opt {
                let r = ref_core(core, tp, vm.safe_lt_halt_nonaccept)?;
                let inst = tp.inst_term(
                    r,
                    vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, pc_tm), (3, inv_ty, inv_oob), (4, b_ty, goal_tm), (5, vmr_ty, trap_c)],
                );
                tp.mp_many(l, inst, &[h_step, trap_neq])
            } else {
                let r = ref_core(core, tp, vm.safe_halt_nonaccept)?;
                let inst = tp.inst_term(
                    r,
                    vec![(0, prog_ty, prog.term()), (1, nat, pc_tm), (2, inv_ty, inv_oob), (3, b_ty, goal_tm), (4, vmr_ty, trap_c)],
                );
                tp.mp_many(l, inst, &[h_step, trap_neq])
            };
            let _ = mk_step_halt;
            sh_h
        };

        // Combine `safe_inb` and `safe_oob` via `safe_disj` / `safe_lt_disj` (using excluded middle on `inb_tm`)!
        return combine_safe_by_cases(core, tp, bundle, prog.term(), fuel_opt, pc_tm, inv_mem_ro, inv_inb, inv_oob, inb_tm, goal_tm, safe_inb, safe_oob);
    }

    // All other pure register ALU / CONST / MOV / JMP instructions: direct `prove_safe_step_cont`!
    let step_eq = prove_vm_step_at_pc_norm(
        core, tp, chkvm, num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[],
    )?;
    let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "ro srhs")?;
    let (_, st_tm) = dest_app_res(tp, srhs, "ro st")?;
    let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(tp, st_tm, "ro st")?;
    let app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
    let a_app = tp.assume(app);
    let p_mr = { let _u75 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]); tp.eq_mp(_u75,  a_app) };
    let p_af = { let _u76 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]); tp.eq_mp_rev(_u76,  p_mr) };
    let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
    let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
    let nr_sym = { let _u77 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_u77) };
    let nm_sym = { let _u78 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_u78) };
    let step_l = { let _u79 = rewrite_subterms(tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _u79) };
    let h_step = { let _u80 = tp.disch(l, app, step_l); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u80) };
    let ap = { let _u81 = { let _u184 = tp.app_eq(inv_mem_ro, nr_sym); tp.mk_comb(_u184,  nm_sym) }; let _u82 = tp.refl(vro); tp.mk_comb(_u81, _u82) };
    let h_post = { let _u83 = { let _u185 = tp.eq_mp(ap, p_af); tp.disch(l,  app, _u185) }; tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u83) };
    prove_safe_step_cont(
        core, tp, bundle, prog.term(), fuel_opt, pc_tm, pc2_tm, inv_mem_ro, inv_mem_ro,
        goal_tm, nr_tm, nm_tm, h_step, h_post, next_safe,
    )
}

#[allow(clippy::too_many_arguments)]
fn combine_safe_by_cases(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    fuel_opt: Option<TermId>,
    pc_tm: TermId,
    inv_base: TermId,
    inv_pos: TermId,
    inv_neg: TermId,
    prop_p: TermId,
    goal_tm: TermId,
    safe_pos: Step,
    safe_neg: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let vm = &bundle.vm;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
    let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
    let vro = tp.arena_mut().mk_fvar(32, nat);
    let vf = tp.arena_mut().mk_fvar(34, nat);

    let prog_ty = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let (u_base, u_pos, u_neg) = if let Some(f_cap) = fuel_opt {
        let u = ref_core(core, tp, vm.safe_lt_unf)?;
        let mut inst = |inv| {
            tp.inst_term(
                u,
                vec![(0, prog_ty, prog_tm), (1, nat, f_cap), (2, nat, pc_tm), (3, inv_ty, inv), (4, b, goal_tm)],
            )
        };
        (inst(inv_base), inst(inv_pos), inst(inv_neg))
    } else {
        let u = ref_core(core, tp, vm.safe_unf)?;
        let mut inst = |inv| {
            tp.inst_term(
                u,
                vec![(0, prog_ty, prog_tm), (1, nat, pc_tm), (2, inv_ty, inv), (3, b, goal_tm)],
            )
        };
        (inst(inv_base), inst(inv_pos), inst(inv_neg))
    };

    let sat_u = ref_core(core, tp, vm.safe_at_unf)?;
    let mut inst_sat = |inv| {
        tp.inst_term(
            sat_u,
            vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, nat, pc_tm), (3, inv_ty, inv), (4, b, goal_tm)],
        )
    };
    let sat_base_u = inst_sat(inv_base);
    let sat_pos_u = inst_sat(inv_pos);
    let sat_neg_u = inst_sat(inv_neg);

    let p_all_pos = tp.eq_mp(u_pos, safe_pos);
    let p_all_neg = tp.eq_mp(u_neg, safe_neg);
    let (h_lt_opt, sat_pos, sat_neg) = if let Some(f_cap) = fuel_opt {
        let h_lt = mk_nat_lt(tp.arena_mut(), vf, f_cap);
        let a_lt = tp.assume(h_lt);
        let ep = tp.forall_elim(l, p_all_pos, vf);
        let en = tp.forall_elim(l, p_all_neg, vf);
        let sp = tp.mp(l, ep, a_lt);
        let sn = tp.mp(l, en, a_lt);
        (Some(h_lt), sp, sn)
    } else {
        let ep = tp.forall_elim(l, p_all_pos, vf);
        let en = tp.forall_elim(l, p_all_neg, vf);
        (None, ep, en)
    };

    let body_pos_all = tp.eq_mp(sat_pos_u, sat_pos);
    let body_neg_all = tp.eq_mp(sat_neg_u, sat_neg);
    let app_b = mk_app3(tp.arena_mut(), inv_base, vregs, vmem, vro);
    let a_b = tp.assume(app_b);

    let step_for_branch = |tp: &mut TheoryProof<'_>, inv_br: TermId, body_all: Step, h_case: Step| -> Result<(Step, TermId), String> {
        let inst_all = tp.forall_elim_many(l, body_all, &[vregs, vmem, vro]);
        let cj = tp.conj(l, a_b, h_case);
        let bt_br = tp.beta_n(inv_br, &[vregs, vmem, vro]);
        let p_br = tp.eq_mp_rev(bt_br, cj);
        let res_imp = tp.mp(l, inst_all, p_br);
        let (imp_f, _) = dest_app_res(tp, res_imp.concl, "cb imp")?;
        let (_, run_eq) = dest_app_res(tp, imp_f, "cb run")?;
        let a_run = tp.assume(run_eq);
        let g_step = tp.mp(l, res_imp, a_run);
        Ok((g_step, run_eq))
    };

    let a_p = tp.assume(prop_p);
    let (g_pos, run_eq) = step_for_branch(tp, inv_pos, body_pos_all, a_p)?;
    let not_p = mk_c_not(tp.arena_mut(), prop_p);
    let a_np = tp.assume(not_p);
    let (g_neg, _) = step_for_branch(tp, inv_neg, body_neg_all, a_np)?;
    let br_pos = tp.disch(l, prop_p, g_pos);
    let br_neg = tp.disch(l, not_p, g_neg);
    let g_comb = cases_on_prop(tp, l, prop_p, br_pos, br_neg);
    let imp_base = tp.disch_many(l, &[app_b, run_eq], g_comb);
    let all_r = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], imp_base);
    let sat_base = tp.eq_mp_rev(sat_base_u, all_r);
    let body_f = if let Some(h_lt) = h_lt_opt {
        tp.disch(l, h_lt, sat_base)
    } else {
        sat_base
    };
    let all_f = tp.forall_intro(l, 34, nat, body_f);
    Ok(tp.eq_mp_rev(u_base, all_f))
}

/// Compiles and proves unconditional `0x07` soundness for `K_darwin_arm64_lower`
/// (`target_id = 0x0004`, Rule 5.4 `ctx[0..2]`, `WK6C` Mach-O64 header + `While`
/// `SVC_0` scan loop + Darwin ABI checks + 3-machine `Seats`/`Store`/`DurableStore` dispatch).
pub fn forge_darwin_arm64_lower_checker(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    ram: &CfRamTheorems,
) -> Result<ForgedDarwinChecker, String> {
    // 1. Admit `0x303D_2001` conservative spec + `0x07` non-vacuity disproof
    let (spec_def_thm, non_vacuity_disproof) = admit_darwin_spec_and_non_vacuity(core, bundle)?;

    // 2. Build 3 Rule 5.4 `ctx[0..2]` blobs & 3 canonical `encode_pkg` bytes (`Seats`/`Store`/`DurableStore`)
    let ctx_holb_v2 = [
        build_refl_fvar_holb_v2(0)?,
        build_refl_fvar_holb_v2(1)?,
        build_refl_fvar_holb_v2(2)?,
    ];
    let (claim_arena, ctx_tms, claim_tms) = build_darwin_claim_arena();
    let expected_pkgs = [
        encode_pkg_from_arena(&claim_arena, &ctx_tms, claim_tms[0])
            .map_err(|e| format!("encode_pkg seats: {e}"))?,
        encode_pkg_from_arena(&claim_arena, &ctx_tms, claim_tms[1])
            .map_err(|e| format!("encode_pkg store: {e}"))?,
        encode_pkg_from_arena(&claim_arena, &ctx_tms, claim_tms[2])
            .map_err(|e| format!("encode_pkg durable_store: {e}"))?,
    ];

    let pkg_len = expected_pkgs[0].len();
    if expected_pkgs[1].len() != pkg_len || expected_pkgs[2].len() != pkg_len {
        return Err("expected_pkgs length mismatch across 3 Darwin machines".to_string());
    }

    // Find shared prefix and suffix across all 3 `expected_pkgs`
    let mut prefix_len = 0usize;
    while prefix_len < pkg_len
        && expected_pkgs[0][prefix_len] == expected_pkgs[1][prefix_len]
        && expected_pkgs[0][prefix_len] == expected_pkgs[2][prefix_len]
    {
        prefix_len += 1;
    }
    let mut suffix_len = 0usize;
    while suffix_len < pkg_len - prefix_len
        && expected_pkgs[0][pkg_len - 1 - suffix_len] == expected_pkgs[1][pkg_len - 1 - suffix_len]
        && expected_pkgs[0][pkg_len - 1 - suffix_len] == expected_pkgs[2][pkg_len - 1 - suffix_len]
    {
        suffix_len += 1;
    }
    let mid_len = pkg_len - prefix_len - suffix_len;
    let prefix_bytes = &expected_pkgs[0][..prefix_len];
    let suffix_off = OFF_PKG_START + (prefix_len + mid_len) as u64;
    let suffix_bytes = &expected_pkgs[0][prefix_len + mid_len..];
    let mid_off = OFF_PKG_START + prefix_len as u64;
    let cert_base_const = OFF_PKG_START + pkg_len as u64;

    // 3. Admit `⊢ C_PROV_HOLW_V2 (mk_bytes_lit(expected_pkgs[k]))` for all 3 machines!
    let prov_lit_h = [
        admit_prov_holw_darwin_pkg(core, bundle, rhol, &expected_pkgs[0], DARWIN_CLAIM_FVAR_IDS[0], "darwin_seats")?,
        admit_prov_holw_darwin_pkg(core, bundle, rhol, &expected_pkgs[1], DARWIN_CLAIM_FVAR_IDS[1], "darwin_store")?,
        admit_prov_holw_darwin_pkg(core, bundle, rhol, &expected_pkgs[2], DARWIN_CLAIM_FVAR_IDS[2], "darwin_dstore")?,
    ];

    // 4. Build `CheckIR` for `K_darwin_arm64_lower`!
    let v_zero = VarId(0);
    let v_clen = VarId(1);
    let v_certlen = VarId(2);
    let v_tmp = VarId(3);
    let v_cmp = VarId(4);
    let v_base = VarId(5);
    let v_ptr = VarId(6);
    let v_rem = VarId(7);
    let v_taint = VarId(8);
    let v_tag = VarId(9);

    let mut b = IrBuilder::new();
    // Phase 0: Header check
    // - claim_len == pkg_len (else Fallback -> non-Darwin claim)
    // - cert_len >= 100 (else Reject -> truncated WK6C)
    // - cert_base_const + cert_len <= MAX_CHK_ENV (else Reject)
    b.let_const(v_zero, 0);
    b.load(v_clen, MemWidth::U32, v_zero, OFF_CLAIM_LEN);
    b.binop(v_cmp, BinOpKind::Eq, v_clen, pkg_len as u64);
    b.guard_fallback(v_cmp);
    b.load(v_certlen, MemWidth::U32, v_zero, OFF_CERT_LEN);
    b.binop(v_cmp, BinOpKind::LtU, v_certlen, 100u64);
    b.if_zero(v_cmp, CheckIR::Seq(Vec::new()), CheckIR::Return(ReturnCode::Reject));
    b.binop(v_tmp, BinOpKind::Add, v_certlen, cert_base_const);
    b.binop(v_cmp, BinOpKind::LtU, v_tmp, (MAX_CHK_ENV as u64) + 1);
    b.guard_reject(v_cmp);

    // Phase 1: Exact Rule 5.4 `sig0 + n_ctx(3) + ctx[0..2] + claim_prefix` check (else Reject)
    let spec_prefix = emit_check_bytes_exact_chunked(
        &mut b, v_base, OFF_PKG_START, prefix_bytes, v_tmp, v_cmp, ReturnCode::Reject,
    );
    // Phase 2: Exact shared claim suffix `= (c0 = (c1 = c2))` check (else Fallback)
    let spec_suffix = emit_check_bytes_exact_chunked(
        &mut b, v_base, suffix_off, suffix_bytes, v_tmp, v_cmp, ReturnCode::Fallback,
    );

    // Phase 3: Live `WK6C` certificate verification (ALL read-only, else Reject!)
    b.let_const(v_base, cert_base_const);
    // [0..4): magic == "WK6C"
    b.load(v_tmp, MemWidth::U32, v_base, 0);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, u64::from(WK6C_MAGIC));
    b.guard_reject(v_cmp);
    // [4..8): target_id (0x0004) | (cert_kind (4) << 16)
    b.load(v_tmp, MemWidth::U32, v_base, 4);
    b.binop(
        v_cmp,
        BinOpKind::Eq,
        v_tmp,
        u64::from(TARGET_ID_DARWIN_ARM64) | (u64::from(WK6C_KIND_CONTAINER_ABI) << 16),
    );
    b.guard_reject(v_cmp);
    // [8..12): n_blocks (> 0 and <= 65536)
    b.load(v_rem, MemWidth::U32, v_base, 8);
    b.guard_reject(v_rem);
    b.binop(v_cmp, BinOpKind::LtU, v_rem, 65537u64);
    b.guard_reject(v_cmp);
    // [12..16): img_off == 36, [16..20): img_len == 32, [20..24): map_off == 68
    b.load(v_tmp, MemWidth::U32, v_base, 12);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, 36u64);
    b.guard_reject(v_cmp);
    b.load(v_tmp, MemWidth::U32, v_base, 16);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, 32u64);
    b.guard_reject(v_cmp);
    b.load(v_tmp, MemWidth::U32, v_base, 20);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, 68u64);
    b.guard_reject(v_cmp);
    // [24..28): map_len == n_blocks * 4
    b.load(v_tmp, MemWidth::U32, v_base, 24);
    b.binop(v_ptr, BinOpKind::Mul, v_rem, 4u64);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, v_ptr);
    b.guard_reject(v_cmp);
    // [28..32): taint_off == 68 + map_len, [32..36): taint_len == 32, taint_off + 32 == cert_len
    b.binop(v_taint, BinOpKind::Add, v_ptr, 68u64);
    b.load(v_tmp, MemWidth::U32, v_base, 28);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, v_taint);
    b.guard_reject(v_cmp);
    b.load(v_tmp, MemWidth::U32, v_base, 32);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, 32u64);
    b.guard_reject(v_cmp);
    b.binop(v_tmp, BinOpKind::Add, v_taint, 32u64);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, v_certlen);
    b.guard_reject(v_cmp);

    // Verify embedded Mach-O 64-bit header at cert_base + 36:
    // magic=0xFEEDFACF, cputype=0x0100000C, filetype=2, flags=0x00200085
    b.load(v_tmp, MemWidth::U32, v_base, 36);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, u64::from(MH_MAGIC_64));
    b.guard_reject(v_cmp);
    b.load(v_tmp, MemWidth::U32, v_base, 40);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, u64::from(CPU_TYPE_ARM64));
    b.guard_reject(v_cmp);
    b.load(v_tmp, MemWidth::U32, v_base, 48);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, u64::from(MH_EXECUTE));
    b.guard_reject(v_cmp);
    b.load(v_tmp, MemWidth::U32, v_base, 60);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, u64::from(MH_FLAGS_DARWIN_PIE));
    b.guard_reject(v_cmp);

    // CheckIR::While loop scanning ALL `n_blocks` ARM64 words in `WK6C[68..]` banning `SVC #0`!
    b.binop(v_ptr, BinOpKind::Add, v_base, 68u64);
    let mut scan_body = IrBuilder::new();
    scan_body.load(v_tmp, MemWidth::U32, v_ptr, 0);
    scan_body.binop(v_cmp, BinOpKind::Eq, v_tmp, u64::from(ARM64_SVC_0));
    scan_body.if_zero(v_cmp, CheckIR::Seq(Vec::new()), CheckIR::Return(ReturnCode::Reject));
    scan_body.binop(v_ptr, BinOpKind::Add, v_ptr, 4u64);
    scan_body.binop(v_rem, BinOpKind::Sub, v_rem, 1u64);
    b.while_nz(v_rem, LoopInvHol::named("darwin_scan_no_svc0"), scan_body.build());

    // Verify Darwin ABI/durability/security summary at `cert_base + taint_off`
    b.binop(v_taint, BinOpKind::Add, v_base, v_taint);
    // [0]: F_FULLFSYNC == 51
    b.load(v_tmp, MemWidth::U32, v_taint, 0);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, DARWIN_F_FULLFSYNC);
    b.guard_reject(v_cmp);
    // [1]: O_CREAT == 0x0200
    b.load(v_tmp, MemWidth::U32, v_taint, 4);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, DARWIN_O_CREAT);
    b.guard_reject(v_cmp);
    // [2]: x18_touches == 0
    b.load(v_tmp, MemWidth::U32, v_taint, 8);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, 0u64);
    b.guard_reject(v_cmp);
    // [3]: fsync_calls == 0
    b.load(v_tmp, MemWidth::U32, v_taint, 12);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, 0u64);
    b.guard_reject(v_cmp);
    // [4]: dylib_count == 1
    b.load(v_tmp, MemWidth::U32, v_taint, 16);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, 1u64);
    b.guard_reject(v_cmp);
    // [5]: CS_ADHOC | CS_LINKER_SIGNED == 0x00020002
    b.load(v_tmp, MemWidth::U32, v_taint, 20);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, u64::from(CS_FLAGS_ADHOC_LINKER_SIGNED));
    b.guard_reject(v_cmp);
    // [6]: svc0_count == 0
    b.load(v_tmp, MemWidth::U32, v_taint, 24);
    b.binop(v_cmp, BinOpKind::Eq, v_tmp, 0u64);
    b.guard_reject(v_cmp);

    // Phase 4: 3-machine claim dispatch (`Seats=10`, `Store=11`, `DurableStore=12`)
    // Load first differing byte at `mid_off` -> check exact middle slice for matching machine -> Accept!
    b.let_const(v_base, mid_off);
    b.load(v_tag, MemWidth::U8, v_base, 0);

    // Build nested IfZero dispatch for Seats (0), Store (1), DurableStore (2)
    let mut b_m2 = IrBuilder::new();
    let spec_mid2 = emit_check_bytes_exact_chunked(
        &mut b_m2, v_base, mid_off, &expected_pkgs[2][prefix_len..prefix_len + mid_len],
        v_tmp, v_cmp, ReturnCode::Fallback,
    );
    b_m2.load(v_tmp, MemWidth::U32, v_taint, 28);
    b_m2.binop(v_cmp, BinOpKind::Eq, v_tmp, 2u64);
    b_m2.guard_reject(v_cmp);
    b_m2.ret(ReturnCode::Accept);

    let mut b_m2_check = IrBuilder::new();
    b_m2_check.binop(v_cmp, BinOpKind::Eq, v_tag, u64::from(expected_pkgs[2][prefix_len]));
    b_m2_check.if_zero(v_cmp, CheckIR::Return(ReturnCode::Fallback), b_m2.build());

    let mut b_m1 = IrBuilder::new();
    let spec_mid1 = emit_check_bytes_exact_chunked(
        &mut b_m1, v_base, mid_off, &expected_pkgs[1][prefix_len..prefix_len + mid_len],
        v_tmp, v_cmp, ReturnCode::Fallback,
    );
    b_m1.load(v_tmp, MemWidth::U32, v_taint, 28);
    b_m1.binop(v_cmp, BinOpKind::Eq, v_tmp, 1u64);
    b_m1.guard_reject(v_cmp);
    b_m1.ret(ReturnCode::Accept);

    let mut b_m1_check = IrBuilder::new();
    b_m1_check.binop(v_cmp, BinOpKind::Eq, v_tag, u64::from(expected_pkgs[1][prefix_len]));
    b_m1_check.if_zero(v_cmp, b_m2_check.build(), b_m1.build());

    let mut b_m0 = IrBuilder::new();
    let spec_mid0 = emit_check_bytes_exact_chunked(
        &mut b_m0, v_base, mid_off, &expected_pkgs[0][prefix_len..prefix_len + mid_len],
        v_tmp, v_cmp, ReturnCode::Fallback,
    );
    b_m0.load(v_tmp, MemWidth::U32, v_taint, 28);
    b_m0.binop(v_cmp, BinOpKind::Eq, v_tmp, 0u64);
    b_m0.guard_reject(v_cmp);
    b_m0.ret(ReturnCode::Accept);

    b.binop(v_cmp, BinOpKind::Eq, v_tag, u64::from(expected_pkgs[0][prefix_len]));
    b.if_zero(v_cmp, b_m1_check.build(), b_m0.build());

    let compiled = lower_check_ir(&b.build())
        .map_err(|e| format!("lower K_darwin_arm64_lower: {e:?}"))?;

    // 5. Synthesize unconditional `0x07` soundness proof matching `soundness_template(&compiled.code)`!
    let load_traps = admit_load_trap_lemmas(core, bundle)?;
    let mut synth = ProofSynth::from_compiled(&compiled);
    let rej_pc = usize::from(
        compiled
            .pc_reject
            .ok_or_else(|| "K_darwin_arm64_lower missing pc_reject".to_string())?,
    );
    let fb_pc = usize::from(
        compiled
            .pc_fallback
            .ok_or_else(|| "K_darwin_arm64_lower missing pc_fallback".to_string())?,
    );
    let sink_rej_h = synth.ensure_sink_safe(core, bundle, rej_pc, false)?;
    let sink_fb_h = synth.ensure_sink_safe(core, bundle, fb_pc, true)?;

    // Locate exact PC boundaries cleanly by inspecting lowered code:
    // Header has 3 JZ instructions (clen==pkg_len -> fb, cert_len<100 skip, cert_end<=MAX -> rej)
    // Wait: `if_zero(v_cmp, empty, Return(Reject))` emits `JZ over_rej; JMP rej_pc`, followed by `JZ rej_pc`.
    // Let's find `header_end_pc` directly as the first `CONST v_base, OFF_PKG_START`!
    let base_reg = compiled
        .reg_of(v_base)
        .ok_or_else(|| "missing base_reg".to_string())?;
    let header_end_pc = find_const_u64_pc(&compiled, 0, base_reg, OFF_PKG_START)?;

    let (proof_prefix, pc_after_prefix) = synth.prove_bytes_eq_chunked(
        core, bundle, ram, &compiled, &spec_prefix, header_end_pc, "darwin_pre",
    )?;
    let (proof_suffix, pc_after_suffix) = synth.prove_bytes_eq_chunked(
        core, bundle, ram, &compiled, &spec_suffix, pc_after_prefix, "darwin_suf",
    )?;

    // Locate the 3 mid-slice PCs (each starts with `CONST v_base, mid_off` AFTER the loop exit!)
    let lp = compiled
        .loops
        .first()
        .ok_or_else(|| "missing While loop in K_darwin_arm64_lower".to_string())?;
    let loop_hdr_pc = usize::from(lp.header_pc);
    let loop_body_pc = usize::from(lp.body_start_pc);
    let loop_exit_pc = usize::from(lp.exit_pc);
    let loop_cond_reg = lp.cond_reg;

    // After `loop_exit_pc`, find `CONST v_base, mid_off` (dispatch load of v_tag), then the 3 branch mid checks!
    let dispatch_start_pc = find_const_u64_pc(&compiled, loop_exit_pc, base_reg, mid_off)?;
    let mid0_pc = find_const_u64_pc(&compiled, dispatch_start_pc + 1, base_reg, mid_off)?;
    let (proof_mid0, pc_after_mid0) = synth.prove_bytes_eq_chunked(
        core, bundle, ram, &compiled, &spec_mid0, mid0_pc, "darwin_mid0",
    )?;
    let mid1_pc = find_const_u64_pc(&compiled, pc_after_mid0, base_reg, mid_off)?;
    let (proof_mid1, pc_after_mid1) = synth.prove_bytes_eq_chunked(
        core, bundle, ram, &compiled, &spec_mid1, mid1_pc, "darwin_mid1",
    )?;
    let mid2_pc = find_const_u64_pc(&compiled, pc_after_mid1, base_reg, mid_off)?;
    let (proof_mid2, pc_after_mid2) = synth.prove_bytes_eq_chunked(
        core, bundle, ram, &compiled, &spec_mid2, mid2_pc, "darwin_mid2",
    )?;

    // Prove the full soundness theorem closing `C_VM_RUN_SPEC P (PACK_ENV h p c) fuel = VM_ACCEPT ==> C_PROV_HOLW_V2 p`!
    let soundness_thm = close_darwin_soundness(
        core,
        bundle,
        &compiled,
        &mut synth,
        &load_traps,
        sink_rej_h,
        sink_fb_h,
        &expected_pkgs,
        prefix_len,
        mid_len,
        &prov_lit_h,
        header_end_pc,
        pc_after_prefix,
        pc_after_suffix,
        loop_hdr_pc,
        loop_body_pc,
        loop_exit_pc,
        loop_cond_reg,
        dispatch_start_pc,
        [mid0_pc, mid1_pc, mid2_pc],
        [pc_after_mid0, pc_after_mid1, pc_after_mid2],
        proof_prefix.combined_thm,
        proof_suffix.combined_thm,
        [proof_mid0.combined_thm, proof_mid1.combined_thm, proof_mid2.combined_thm],
    )?;

    verify_soundness_template_exact(core, soundness_thm, &compiled.code)?;

    Ok(ForgedDarwinChecker {
        compiled,
        soundness_thm,
        spec_def_thm,
        non_vacuity_disproof,
        ctx_holb_v2,
        expected_pkgs,
        claim_fvar_ids: DARWIN_CLAIM_FVAR_IDS,
    })
}

fn find_const_u64_pc(
    compiled: &CompiledChecker,
    start_pc: usize,
    reg: u8,
    val: u64,
) -> Result<usize, String> {
    let n = compiled.code.len() / 4;
    let lo = (val & 0xFFFF) as u16;
    let lo_b = lo.to_le_bytes();
    for pc in start_pc..n {
        if let Some(w) = compiled.instr_at(pc) {
            // OP_CONST = 0, dst byte has low nibble = reg, bit 4 = 0 (MOVZ), bits 5..6 = 0 (lane 0)
            if w[0] == 0 && w[1] == reg && w[2] == lo_b[0] && w[3] == lo_b[1] {
                return Ok(pc);
            }
        }
    }
    Err(format!("CONST reg={reg} val={val} not found from pc {start_pc}"))
}

#[allow(clippy::too_many_arguments)]
fn close_darwin_soundness(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    compiled: &CompiledChecker,
    synth: &mut ProofSynth,
    load_traps: &[Hash; 3],
    sink_rej_h: Hash,
    sink_fb_h: Hash,
    expected_pkgs: &[Vec<u8>; 3],
    prefix_len: usize,
    mid_len: usize,
    prov_lit_h: &[Hash; 3],
    header_end_pc: usize,
    _pc_after_prefix: usize,
    pc_after_suffix: usize,
    loop_hdr_pc: usize,
    loop_body_pc: usize,
    loop_exit_pc: usize,
    loop_cond_reg: u8,
    _dispatch_start_pc: usize,
    mid_pcs: [usize; 3],
    after_mid_pcs: [usize; 3],
    proof_prefix_h: Hash,
    proof_suffix_h: Hash,
    proof_mid_hs: [Hash; 3],
) -> Result<Hash, String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    let pkg_len = expected_pkgs[0].len();
    let rej_pc = usize::from(compiled.pc_reject.ok_or_else(|| "missing pc_reject".to_string())?);
    let fb_pc = usize::from(compiled.pc_fallback.ok_or_else(|| "missing pc_fallback".to_string())?);

    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let prog_ty = ty_prog(&mut a);
    let inv_ty = ty_cf_inv(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);

    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vregs = a.mk_fvar(30, regs_ty);
    let vmem = a.mk_fvar(31, mem_ty);
    let vro = a.mk_fvar(32, nat);

    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let c_init = a.mk_const0(C_VM_INIT_STATE);
    let st0_tm = a.mk_app(c_init, env_tm);
    let mem_ro_ty = archive_theories::logic::ty_pair(&mut a, mem_ty, nat);
    let pc_mr_ty = archive_theories::logic::ty_pair(&mut a, nat, mem_ro_ty);
    let regs0_tm = archive_theories::logic::mk_fst(&mut a, regs_ty, pc_mr_ty, st0_tm);
    let rest1_tm = archive_theories::logic::mk_snd(&mut a, regs_ty, pc_mr_ty, st0_tm);
    let rest2_tm = archive_theories::logic::mk_snd(&mut a, nat, mem_ro_ty, rest1_tm);
    let mem0_tm = archive_theories::logic::mk_fst(&mut a, mem_ty, nat, rest2_tm);
    let c_blen = a.mk_const0(C_BYTES_LEN);
    let ro0_tm = a.mk_app(c_blen, env_tm);

    let goal_tm = mk_prov_holw_v2(&mut a, vp);
    let inv_mem_ro = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
    let init_inv_fn = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], inv_mem_ro);

    let len_h_128 = {
        let lh = a.mk_app(c_blen, vh);
        let n128 = a.mk_const0(C_N128);
        a.mk_eq_typed(nat, lh, n128)
    };
    let len_env_le = {
        let le_env = a.mk_app(c_blen, env_tm);
        let mce = a.mk_const0(C_MAX_CHK_ENV);
        mk_nat_le(&mut a, le_env, mce)
    };

    let len_p_eq_tm = {
        let lp_tm = a.mk_app(c_blen, vp);
        let n_pl = mk_cf_num(&mut a, pkg_len as u64);
        a.mk_eq_typed(nat, lp_tm, n_pl)
    };

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let a_len_h = tp.assume(len_h_128);
    let a_len_env = tp.assume(len_env_le);
    let a_len_p = tp.assume(len_p_eq_tm);

    // Extract exact (possibly chunk-nested) byte-equality conjunction terms directly from
    // `proof_prefix_h`, `proof_suffix_h`, and `proof_mid_hs[0..3]`!
    let extract_chunk_conj = |tp: &mut TheoryProof<'_>, h: Hash| -> Result<(Step, TermId), String> {
        let s = ref_core(core, tp, h)?;
        let s_i = tp.inst_term(s, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let (outer_imp, _) = dest_app_res(tp, s_i.concl, "chk outer")?;
        let (_, inner_imp) = dest_app_res(tp, outer_imp, "chk inner")?;
        let (in_f, _) = dest_app_res(tp, inner_imp, "chk inf")?;
        let (_, conj_tm) = dest_app_res(tp, in_f, "chk conj")?;
        Ok((s_i, conj_tm))
    };
    let (pp_i, prefix_conj) = extract_chunk_conj(&mut tp, proof_prefix_h)?;
    let (ps_i, suffix_conj) = extract_chunk_conj(&mut tp, proof_suffix_h)?;
    let (pm0_i, mc0) = extract_chunk_conj(&mut tp, proof_mid_hs[0])?;
    let (pm1_i, mc1) = extract_chunk_conj(&mut tp, proof_mid_hs[1])?;
    let (pm2_i, mc2) = extract_chunk_conj(&mut tp, proof_mid_hs[2])?;
    let pm_is = [pm0_i, pm1_i, pm2_i];
    let mid_conjs = [mc0, mc1, mc2];
    let a_pre = tp.assume(prefix_conj);
    let a_suf = tp.assume(suffix_conj);

    // Helper: given `a_len_h`, `a_len_p`, `a_pre`, `a_suf`, and `a_mid_k`, derive `⊢ C_PROV_HOLW_V2 vp`!
    let prove_goal_for_machine = |tp: &mut TheoryProof<'_>, k: usize, a_mid: Step| -> Result<Step, String> {
        let mut byte_eqs = Vec::with_capacity(pkg_len);
        extract_conj_steps(tp, l, a_pre, prefix_len, &mut byte_eqs);
        extract_conj_steps(tp, l, a_mid, mid_len, &mut byte_eqs);
        extract_conj_steps(tp, l, a_suf, pkg_len - prefix_len - mid_len, &mut byte_eqs);

        let lit_k = mk_bytes_lit(tp.arena_mut(), &expected_pkgs[k]);
        let len_lit = prove_bytes_lit_len(core, tp, prov, num, &expected_pkgs[k])?;
        let lit_len_eq = {
            let bl_def = unfold_const_app(core, tp, C_BYTES_LEN, &[], &[])?;
            let r_vp = tp.refl(vp);
            let bl_unf = tp.mk_comb(bl_def, r_vp);
            let bl_sym = tp.sym(bl_unf);
            let len_p_list = tp.trans(bl_sym, a_len_p);
            let len_l_sym = tp.sym(len_lit);
            tp.trans(len_p_list, len_l_sym)
        };

        // For each byte index `i < pkg_len`, prove `SND(LIST_NTH vp i) = SND(LIST_NTH lit_k i)`
        let mem_pack_r = ref_core(core, tp, vm.pack_env_pkg_byte)?;
        let mut snd_eqs = Vec::with_capacity(pkg_len);
        for (i, &mem_eq) in byte_eqs.iter().enumerate() {
            let ni = mk_cf_num(tp.arena_mut(), i as u64);
            let lt_i = {
                let lt_n = prove_cf_lt(tp, prov, num, i as u64, pkg_len as u64)?;
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let r_ni = tp.refl(ni);
                let lp_sym = tp.sym(a_len_p);
                let rw_lt = tp.app2_eq(lt_c, r_ni, lp_sym);
                tp.eq_mp(rw_lt, lt_n)
            };
            let mp_i = tp.inst_term(
                mem_pack_r,
                vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, ni)],
            );
            let m_at_136_i = tp.mp_many(l, mp_i, &[a_len_h, lt_i]);
            let add_eq = prove_cf_add(tp, prov, num, OFF_PKG_START, i as u64);
            let rw_idx = tp.app_eq(mem0_tm, add_eq);
            let rw_idx_s = tp.sym(rw_idx);
            let m_at_num = tp.trans(rw_idx_s, m_at_136_i);
            let m_sym = tp.sym(m_at_num);
            let snd_p_eq_b = tp.trans(m_sym, mem_eq);

            let nth_lit_eq = checker_forge::prove_bytes_lit_nth_snd(core, tp, prov, num, &expected_pkgs[k], i)?;
            let nth_sym = tp.sym(nth_lit_eq);
            let eq_i = tp.trans(snd_p_eq_b, nth_sym);
            snd_eqs.push(eq_i);
        }

        // Lift finite `i < pkg_len` equalities into `∀i. i < LIST_LEN vp ==> SND(LIST_NTH vp i) = SND(LIST_NTH lit_k i)`
        let all_snd = prove_forall_lt_from_cases(core, tp, bundle, vp, lit_k, pkg_len, a_len_p, &snd_eqs)?;
        let ext_r = ref_core(core, tp, hoare.bytes_eq_of_snd_nth)?;
        let ext_i = tp.inst_term(ext_r, vec![(0, bytes, vp), (1, bytes, lit_k)]);
        let p_eq_lit = tp.mp_many(l, ext_i, &[lit_len_eq, all_snd]);

        let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
        let p_lit = ref_core(core, tp, prov_lit_h[k])?;
        Ok({ let _u84 = tp.app_eq(prov_c, p_eq_lit); tp.eq_mp_rev(_u84,  p_lit) })
    };

    // Helper: prove `C_CF_SAFE P mid_pcs[k] inv_mem_ro goal_tm` for each of the 3 branches `k = 0, 1, 2`!
    let mut mid_branch_safes = Vec::with_capacity(3);
    for k in 0..3usize {
        let a_mid = tp.assume(mid_conjs[k]);
        let g_holds = prove_goal_for_machine(&mut tp, k, a_mid)?;
        // From `after_mid_pcs[k]` to `HALT 1` (there are 3 read-only checks + HALT 1):
        let mut halt_pc = after_mid_pcs[k];
        while let Some(w) = compiled.instr_at(halt_pc) {
            if w[0] == archive_theories::chkvm::OP_HALT {
                break;
            }
            halt_pc += 1;
        }
        let h_accept_goal = {
            let app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
            { let _u85 = tp.disch(l, app, g_holds); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u85) }
        };
        let mut cur = { let _p22 = mk_cf_num(tp.arena_mut(), halt_pc as u64); prove_safe_goal_at(
            core,  &mut tp,  bundle,  prog.term(), _p22,  inv_mem_ro,  goal_tm,  h_accept_goal, 
        )? };
        for pc in (after_mid_pcs[k]..halt_pc).rev() {
            cur = step_ro_instr_backward(
                core, &mut tp, bundle, &prog, compiled, &mut len_cache, load_traps, sink_rej_h,
                pc, None, inv_mem_ro, goal_tm, cur,
            )?;
        }
        // Apply `proof_mid_hs[k]` (`(mid_conj[k] ==> C_CF_SAFE after_mid) ==> C_CF_SAFE mid_pc`)!
        let d_mid = tp.disch(l, mid_conjs[k], cur);
        mid_branch_safes.push(tp.mp(l, pm_is[k], d_mid));
    }

    // Chain backward through the 3-way `IfZero` dispatch (`dispatch_start_pc .. mid_pcs[2]`)!
    // Each `IfZero(v_cmp, else_pc, then_pc)` is `CONST/EQ/JZ else_pc` followed immediately by `then_pc = mid_pcs[k]`,
    // and at the end of `m2_check`: `JZ fb_pc` followed by `mid_pcs[2]`!
    // Step backward from `mid_pcs[2]` -> `m2_check` -> `m1_check` -> `m0_check` -> `dispatch_start_pc`!
    let safe_at_fb = {
        let sf = ref_core(core, &mut tp, sink_fb_h)?;
        let sf_g = tp.inst_term(sf, vec![(2, b, goal_tm)]);
        let tru_inv = { let _a234 = mk_c_true(tp.arena_mut()); mk_lam_many(tp.arena_mut(),  &[(30, regs_ty), (31, mem_ty), (32, nat)], _a234) };
        let sw = ref_core(core, &mut tp, vm.safe_weaken)?;
        let sw_i = { let _u86 = vec![(0, prog_ty, prog.term()), (1, nat, mk_cf_num(tp.arena_mut(), fb_pc as u64)), (2, inv_ty, inv_mem_ro), (3, inv_ty, tru_inv), (4, b, goal_tm)]; tp.inst_term(
            sw, _u86, 
        ) };
        let app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let p_t = { let _u87 = tp.beta_n(tru_inv, &[vregs, vmem, vro]); let _u88 = tp.truth(l); tp.eq_mp_rev(_u87, _u88) };
        let imp_t = { let _u89 = tp.disch(l, app, p_t); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u89) };
        tp.mp_many(l, sw_i, &[imp_t, sf_g])
    };

    // Helper: weaken `sink_rej_h` to `inv_mem_ro` (with optional `fuel_opt`)
    let safe_at_rej_fn = |tp_r: &mut TheoryProof<'_>, fuel_opt: Option<TermId>| -> Result<Step, String> {
        let sr = ref_core(core, tp_r, sink_rej_h)?;
        let sr_g = tp_r.inst_term(sr, vec![(2, b, goal_tm)]);
        let ct = mk_c_true(tp_r.arena_mut());
        let tru_inv = mk_lam_many(tp_r.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);
        let sw = ref_core(core, tp_r, vm.safe_weaken)?;
        let rej_n = mk_cf_num(tp_r.arena_mut(), rej_pc as u64);
        let sw_i = tp_r.inst_term(
            sw,
            vec![(0, prog_ty, prog.term()), (1, nat, rej_n), (2, inv_ty, inv_mem_ro), (3, inv_ty, tru_inv), (4, b, goal_tm)],
        );
        let app = mk_app3(tp_r.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let bt_t = tp_r.beta_n(tru_inv, &[vregs, vmem, vro]);
        let tr = tp_r.truth(l);
        let p_t = tp_r.eq_mp_rev(bt_t, tr);
        let d_t = tp_r.disch(l, app, p_t);
        let imp_t = tp_r.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t);
        let s_all = tp_r.mp_many(l, sw_i, &[imp_t, sr_g]);
        if let Some(vf) = fuel_opt {
            let s2lt = ref_core(core, tp_r, vm.safe_lt_from_safe)?;
            let rej_n2 = mk_cf_num(tp_r.arena_mut(), rej_pc as u64);
            let s2lt_i = tp_r.inst_term(
                s2lt,
                vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, rej_n2), (3, inv_ty, inv_mem_ro), (4, b, goal_tm)],
            );
            Ok(tp_r.mp(l, s2lt_i, s_all))
        } else {
            Ok(s_all)
        }
    };

    // Helper: step backward across a `JZ tgt_pc` where BOTH `tgt_pc` and `pc+1` already have `C_CF_SAFE`!
    let step_jz_both_safe = |tp_j: &mut TheoryProof<'_>, lc: &mut HashMap<TermId, Step>, pc: usize, fuel_opt: Option<TermId>, s_taken: Step, s_fall: Step| -> Result<Step, String> {
        let word = compiled.instr_at(pc).ok_or_else(|| format!("missing JZ at pc {pc}"))?;
        let tgt = usize::from(u16::from_le_bytes([word[2], word[3]]));
        let step_eq = prove_vm_step_at_pc_norm(core, tp_j, chkvm, num, &bundle.steps, &prog, lc, pc, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(tp_j, step_eq.concl, "jz2 srhs")?;
        let (_, st_tm) = dest_app_res(tp_j, srhs, "jz2 st")?;
        let (_, pc_cond, _, _) = checker_forge::synth::dest_vm_state_fields(tp_j, st_tm, "jz2 st")?;
        let (p1, _) = dest_app_res(tp_j, pc_cond, "jz2 f")?;
        let (p2, _) = dest_app_res(tp_j, p1, "jz2 t")?;
        let (_, cond_body) = dest_app_res(tp_j, p2, "jz2 c")?;
        let cond_lam = mk_lam_many(tp_j.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
        let bt_c = tp_j.beta_n(cond_lam, &[vregs, vmem, vro]);
        let bt_cs = tp_j.sym(bt_c);
        let rw_c = rewrite_subterms(tp_j, srhs, &[(cond_body, bt_cs)])?;
        let step_l = tp_j.trans(step_eq, rw_c);
        let app = mk_app3(tp_j.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let d_st = tp_j.disch(l, app, step_l);
        let h_step = tp_j.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let c_app = mk_app3(tp_j.arena_mut(), cond_lam, vregs, vmem, vro);
        let not_c = mk_c_not(tp_j.arena_mut(), c_app);
        let a_app1 = tp_j.assume(app);
        let d_pt = tp_j.disch_many(l, &[app, c_app], a_app1);
        let h_pt = tp_j.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_pt);
        let a_app2 = tp_j.assume(app);
        let d_pf = tp_j.disch_many(l, &[app, not_c], a_app2);
        let h_pf = tp_j.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_pf);
        let p_pc = mk_cf_num(tp_j.arena_mut(), pc as u64);
        let p_tgt = mk_cf_num(tp_j.arena_mut(), tgt as u64);
        let p_next = mk_cf_num(tp_j.arena_mut(), (pc + 1) as u64);
        checker_forge::synth::prove_safe_jz_step(
            core, tp_j, bundle, prog.term(), fuel_opt, p_pc, p_tgt, p_next,
            inv_mem_ro, inv_mem_ro, inv_mem_ro, cond_lam, goal_tm,
            h_step, h_pt, h_pf, s_taken, s_fall,
        )
    };

    // Universal DAG/loop-body backward Hoare stepper over read-only ChkISA (handles JZ, JMP, HALT 0/2, LOAD8/32/64, ALU)!
    let step_ro_range_backward = |tp_r: &mut TheoryProof<'_>, lc: &mut HashMap<TermId, Step>, start_pc: usize, end_pc: usize, fuel_opt: Option<TermId>, backedge_hdr: Option<usize>, safe_at_end: Step| -> Result<Step, String> {
        let mut safe_map: HashMap<usize, Step> = HashMap::new();
        safe_map.insert(end_pc, safe_at_end);
        if let Some(hdr) = backedge_hdr {
            safe_map.insert(hdr, safe_at_end);
        }
        let s_rej = safe_at_rej_fn(tp_r, fuel_opt)?;
        safe_map.insert(rej_pc, s_rej);
        if fuel_opt.is_none() {
            safe_map.insert(fb_pc, safe_at_fb);
        }
        for pc in (start_pc..end_pc).rev() {
            let w = compiled.instr_at(pc).ok_or_else(|| format!("missing pc {pc}"))?;
            let s = if w[0] == archive_theories::chkvm::OP_HALT {
                let code_val = w[1];
                let (res_cid, neq_h) = match code_val {
                    0 => (archive_theories::chkvm::C_VM_REJECT, chkvm.vm_reject_neq_accept),
                    2 => (archive_theories::chkvm::C_VM_FALLBACK, chkvm.vm_fallback_neq_accept),
                    _ => return Err(format!("step_ro_range_backward: unexpected HALT {code_val} at pc {pc}")),
                };
                let step_eq = prove_vm_step_at_pc_norm(core, tp_r, chkvm, num, &bundle.steps, &prog, lc, pc, vregs, vmem, vro, &[])?;
                let app = mk_app3(tp_r.arena_mut(), inv_mem_ro, vregs, vmem, vro);
                let d_st = tp_r.disch(l, app, step_eq);
                let h_step = tp_r.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
                let res_c = tp_r.arena_mut().mk_const0(res_cid);
                let h_neq = ref_core(core, tp_r, neq_h)?;
                let vmr_ty = archive_theories::chkvm::ty_vmres(tp_r.arena_mut());
                let pc_n = mk_cf_num(tp_r.arena_mut(), pc as u64);
                if let Some(vf) = fuel_opt {
                    let r = ref_core(core, tp_r, vm.safe_lt_halt_nonaccept)?;
                    let inst = tp_r.inst_term(r, vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, pc_n), (3, inv_ty, inv_mem_ro), (4, b, goal_tm), (5, vmr_ty, res_c)]);
                    tp_r.mp_many(l, inst, &[h_step, h_neq])
                } else {
                    let r = ref_core(core, tp_r, vm.safe_halt_nonaccept)?;
                    let inst = tp_r.inst_term(r, vec![(0, prog_ty, prog.term()), (1, nat, pc_n), (2, inv_ty, inv_mem_ro), (3, b, goal_tm), (4, vmr_ty, res_c)]);
                    tp_r.mp_many(l, inst, &[h_step, h_neq])
                }
            } else if w[0] == OP_JZ {
                let tgt = usize::from(u16::from_le_bytes([w[2], w[3]]));
                let s_taken = *safe_map.get(&tgt).ok_or_else(|| format!("JZ at pc {pc} missing safe at tgt {tgt}"))?;
                let s_fall = *safe_map.get(&(pc + 1)).ok_or_else(|| format!("JZ at pc {pc} missing safe at {}", pc + 1))?;
                step_jz_both_safe(tp_r, lc, pc, fuel_opt, s_taken, s_fall)?
            } else if w[0] == archive_theories::chkvm::OP_JMP {
                let tgt = usize::from(u16::from_le_bytes([w[2], w[3]]));
                let s_tgt = *safe_map.get(&tgt).ok_or_else(|| format!("JMP at pc {pc} missing safe at tgt {tgt}"))?;
                step_ro_instr_backward(
                    core, tp_r, bundle, &prog, compiled, lc, load_traps, sink_rej_h,
                    pc, fuel_opt, inv_mem_ro, goal_tm, s_tgt,
                )?
            } else {
                let s_next = *safe_map.get(&(pc + 1)).ok_or_else(|| format!("instr at pc {pc} missing safe at {}", pc + 1))?;
                step_ro_instr_backward(
                    core, tp_r, bundle, &prog, compiled, lc, load_traps, sink_rej_h,
                    pc, fuel_opt, inv_mem_ro, goal_tm, s_next,
                )?
            };
            safe_map.insert(pc, s);
        }
        safe_map.get(&start_pc).copied().ok_or_else(|| format!("missing safe at start_pc {start_pc}"))
    };

    // Walk `dispatch_start_pc .. mid_pcs[0]`, `m1_check_start .. mid_pcs[1]`, `m2_check_start .. mid_pcs[2]`
    let jz2_pc = mid_pcs[2] - 1;
    let m2_check_start = find_jz_target_from(compiled, mid_pcs[1] - 1)?;
    let mut cur_s = step_jz_both_safe(&mut tp, &mut len_cache, jz2_pc, None, safe_at_fb, mid_branch_safes[2])?;
    cur_s = step_ro_range_backward(&mut tp, &mut len_cache, m2_check_start, jz2_pc, None, None, cur_s)?;

    let jz1_pc = mid_pcs[1] - 1;
    let m1_check_start = find_jz_target_from(compiled, mid_pcs[0] - 1)?;
    cur_s = step_jz_both_safe(&mut tp, &mut len_cache, jz1_pc, None, cur_s, mid_branch_safes[1])?;
    cur_s = step_ro_range_backward(&mut tp, &mut len_cache, m1_check_start, jz1_pc, None, None, cur_s)?;

    let jz0_pc = mid_pcs[0] - 1;
    cur_s = step_jz_both_safe(&mut tp, &mut len_cache, jz0_pc, None, cur_s, mid_branch_safes[0])?;
    cur_s = step_ro_range_backward(&mut tp, &mut len_cache, loop_exit_pc, jz0_pc, None, None, cur_s)?;

    // Step across the `While` `SVC_0` scan loop (`loop_hdr_pc .. loop_exit_pc`) via `ProofSynth::prove_while_safe`!
    cur_s = synth.prove_while_safe(
        core, &mut tp, bundle, &prog, &mut len_cache,
        loop_hdr_pc, loop_body_pc, loop_exit_pc, loop_cond_reg,
        inv_mem_ro, inv_mem_ro, inv_mem_ro, goal_tm, cur_s,
        |_tp, _vr, _vm, _vo, a_inv, _a_z| Ok(a_inv),
        |_tp, _vr, _vm, _vo, a_inv, _a_nz| Ok(a_inv),
        |tp_w, lc, vf, a_ih| {
            step_ro_range_backward(tp_w, lc, loop_body_pc, loop_exit_pc, Some(vf), Some(loop_hdr_pc), a_ih)
        },
    )?;

    // Step backward from `loop_hdr_pc` -> `pc_after_suffix` (all read-only WK6C header & Mach-O64 checks!)
    cur_s = step_ro_range_backward(&mut tp, &mut len_cache, pc_after_suffix, loop_hdr_pc, None, None, cur_s)?;

    // Apply `proof_suffix_h` (`suffix_conj ==> C_CF_SAFE pc_after_suffix`) -> `C_CF_SAFE pc_after_prefix`
    cur_s = {
        let d_suf = tp.disch(l, suffix_conj, cur_s);
        tp.mp(l, ps_i, d_suf)
    };

    // Apply `proof_prefix_h` (`prefix_conj ==> C_CF_SAFE pc_after_prefix`) -> `C_CF_SAFE header_end_pc`
    cur_s = {
        let d_pre = tp.disch(l, prefix_conj, cur_s);
        tp.mp(l, pp_i, d_pre)
    };

    // Step backward through Phase 0 header (`first_jz_pc + 1 .. header_end_pc`)
    let first_jz_pc = find_first_jz(compiled, 0)?;
    cur_s = step_ro_range_backward(&mut tp, &mut len_cache, first_jz_pc + 1, header_end_pc, None, None, cur_s)?;

    // Now discharge `a_len_p` (`C_BYTES_LEN vp = pkg_len`) via the first 5 header instructions (`0..=first_jz_pc`)!
    cur_s = step_header_claim_len_eq(
        core, &mut tp, bundle, &prog, compiled, &mut len_cache,
        first_jz_pc, pkg_len as u64, vh, vp, vc, mem0_tm, ro0_tm,
        inv_mem_ro, goal_tm, a_len_h, a_len_env, len_p_eq_tm, safe_at_fb, cur_s,
    )?;

    // Lift into `init_inv_fn` and close via `close_checker_soundness`!
    let n0_tm = mk_cf_num(tp.arena_mut(), 0);
    let h_safe_init = {
        let fn_bt = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
        let sf_c = tp.arena_mut().mk_const0(checker_forge::C_CF_SAFE);
        let sf_p0 = mk_app2(tp.arena_mut(), sf_c, prog.term(), n0_tm);
        let rw = { let _u98 = { let _u188 = tp.sym(fn_bt); tp.app_eq(sf_p0, _u188) }; let _u99 = tp.refl(goal_tm); tp.mk_comb(_u98, _u99) };
        let s0_fn = tp.eq_mp(rw, cur_s);
        let d = tp.disch_many(l, &[len_h_128, len_env_le], s0_fn);
        tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d)
    };
    let h_init = {
        let r_m = tp.refl(mem0_tm);
        let r_ro = tp.refl(ro0_tm);
        let p_inv = { let _u100 = tp.beta_n(inv_mem_ro, &[regs0_tm, mem0_tm, ro0_tm]); let _u101 = tp.conj(l, r_m, r_ro); tp.eq_mp_rev(_u100, _u101) };
        let fn_bt = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
        let rw = { let _u102 = { let _u189 = { let _u211 = tp.sym(fn_bt); let _u212 = tp.refl(regs0_tm); tp.mk_comb(_u211, _u212) }; tp.mk_comb(_u189,  r_m) }; tp.mk_comb(_u102,  r_ro) };
        let p_fn = tp.eq_mp(rw, p_inv);
        let d = tp.disch_many(l, &[len_h_128, len_env_le], p_fn);
        tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d)
    };

    close_checker_soundness(
        core, &mut tp, bundle, &compiled.code, prog.term(), init_inv_fn, h_safe_init, h_init,
        "k_darwin_arm64_lower_soundness",
    )
}

fn find_first_jz(compiled: &CompiledChecker, start_pc: usize) -> Result<usize, String> {
    let n = compiled.code.len() / 4;
    for pc in start_pc..n {
        if let Some(w) = compiled.instr_at(pc) {
            if w[0] == OP_JZ {
                return Ok(pc);
            }
        }
    }
    Err(format!("no JZ found from pc {start_pc}"))
}

fn find_jz_target_from(compiled: &CompiledChecker, jz_pc: usize) -> Result<usize, String> {
    let w = compiled
        .instr_at(jz_pc)
        .ok_or_else(|| format!("missing JZ at {jz_pc}"))?;
    if w[0] != OP_JZ {
        return Err(format!("expected JZ at {jz_pc}, got op {}", w[0]));
    }
    Ok(usize::from(u16::from_le_bytes([w[2], w[3]])))
}

fn extract_conj_steps(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    cur: Step,
    _count: usize,
    out: &mut Vec<Step>,
) {
    if let Ok((f1, _)) = dest_app_res(tp, cur.concl, "and1") {
        if let Ok((c, _)) = dest_app_res(tp, f1, "and2") {
            if matches!(
                tp.arena().terms.get(c),
                Ok(holw_core::hol::TermKind::Const(id, _)) if *id == holw_sdk::C_AND
            ) {
                let left = tp.conj_l(l, cur);
                let right = tp.conj_r(l, cur);
                extract_conj_steps(tp, l, left, 0, out);
                extract_conj_steps(tp, l, right, 0, out);
                return;
            }
        }
    }
    out.push(cur);
}

/// Proves `⊢ ∀i. i < LIST_LEN vp ==> SND(LIST_NTH vp i) = SND(LIST_NTH lit i)` from
/// individual proofs for `i = 0 .. n-1` (strong induction / case split on `i < n`).
#[allow(clippy::too_many_arguments)]
fn prove_forall_lt_from_cases(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    vp: TermId,
    lit: TermId,
    _n: usize,
    a_len_p: Step,
    case_eqs: &[Step],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let vi = tp.arena_mut().mk_fvar(40, nat);
    let nth_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_NTH, vec![byte]);
    let snd_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![b, byte]);
    let lhs_i = { let _m12 = mk_list_nth(tp.arena_mut(), byte, vp, vi); tp.arena_mut().mk_app(snd_c, _m12) };
    let rhs_i = { let _m13 = mk_list_nth(tp.arena_mut(), byte, lit, vi); tp.arena_mut().mk_app(snd_c, _m13) };
    let eq_i_tm = tp.arena_mut().mk_eq_typed(byte, lhs_i, rhs_i);
    let _ = nth_c;

    // Build backward from `i < 0 ==> P(i)` (vacuous) up to `i < n ==> P(i)`!
    let n0 = mk_cf_num(tp.arena_mut(), 0);
    let mut cur_imp = {
        let lt0 = mk_nat_lt(tp.arena_mut(), vi, n0);
        let a_lt0 = tp.assume(lt0);
        let nlt0 = ref_core(core, tp, prov.nat_not_lt_zero)?;
        let nlt0_i = tp.inst_term(nlt0, vec![(0, nat, vi)]);
        let fls = tp.not_elim(l, nlt0_i, a_lt0);
        let fe = tp.false_elim(l, fls, eq_i_tm);
        tp.disch(l, lt0, fe)
    };

    let lt_suc_r = ref_core(core, tp, prov.nat_lt_suc_iff)?;
    let nlt_le_r = ref_core(core, tp, prov.nat_not_lt_imp_le)?;
    let ant_h = {
        let mut aa = TheoryArena::new();
        register_cf_vm_sigs(&mut aa);
        let nn = ty_nat(&mut aa);
        let x0 = aa.mk_fvar(0, nn);
        let x1 = aa.mk_fvar(1, nn);
        let le01 = mk_nat_le(&mut aa, x0, x1);
        let le10 = mk_nat_le(&mut aa, x1, x0);
        let eq01 = aa.mk_eq_typed(nn, x0, x1);
        let imp2 = holw_sdk::mk_c_imp(&mut aa, le10, eq01);
        let c = holw_sdk::mk_c_imp(&mut aa, le01, imp2);
        holw_core::holb::hash_thm_concl(&aa, c).map_err(|err| format!("nat_le_antisym: {err:?}"))?
    };
    let ant_r = ref_core(core, tp, ant_h)?;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

    for (k, &case_k) in case_eqs.iter().enumerate() {
        let nk = mk_cf_num(tp.arena_mut(), k as u64);
        let nk1 = mk_cf_num(tp.arena_mut(), (k + 1) as u64);
        let lt_k1 = mk_nat_lt(tp.arena_mut(), vi, nk1);
        let a_lt_k1 = tp.assume(lt_k1);
        let suc_eq = checker_forge::prove_cf_suc(tp, prov, num, k as u64);
        let r_vi = tp.refl(vi);
        let suc_s = tp.sym(suc_eq);
        let rw_lt = tp.app2_eq(lt_c, r_vi, suc_s);
        let p_lt_suc = tp.eq_mp(rw_lt, a_lt_k1);
        let lts_i = tp.inst_term(lt_suc_r, vec![(0, nat, vi), (1, nat, nk)]);
        let p_le_k = tp.eq_mp(lts_i, p_lt_suc);

        let lt_k = mk_nat_lt(tp.arena_mut(), vi, nk);
        let not_lt_k = mk_c_not(tp.arena_mut(), lt_k);
        // Case 1: `vi < nk` -> apply `cur_imp`
        let a_lt_k = tp.assume(lt_k);
        let br1_body = tp.mp(l, cur_imp, a_lt_k);
        // Case 2: `~(vi < nk)` -> `nk <= vi`, with `vi <= nk` -> `vi = nk` -> rewrite `case_k`
        let a_nlt_k = tp.assume(not_lt_k);
        let nlt_i = tp.inst_term(nlt_le_r, vec![(0, nat, vi), (1, nat, nk)]);
        let p_k_le_vi = tp.mp(l, nlt_i, a_nlt_k);
        let ant_i = tp.inst_term(ant_r, vec![(0, nat, vi), (1, nat, nk)]);
        let p_eq_vk = tp.mp_many(l, ant_i, &[p_le_k, p_k_le_vi]);
        let rw_eq = rewrite_subterms(tp, eq_i_tm, &[(vi, p_eq_vk)])?;
        let br2_body = tp.eq_mp_rev(rw_eq, case_k);

        let br1 = tp.disch(l, lt_k, br1_body);
        let br2 = tp.disch(l, not_lt_k, br2_body);
        let done_k = cases_on_prop(tp, l, lt_k, br1, br2);
        cur_imp = tp.disch(l, lt_k1, done_k);
        let _ = suc_c;
    }

    // Rewrite `n` -> `LIST_LEN vp` via `a_len_p`
    let bl_def = unfold_const_app(core, tp, C_BYTES_LEN, &[], &[])?;
    let r_vp = tp.refl(vp);
    let bl_unf = tp.mk_comb(bl_def, r_vp);
    let len_p_list = { let _u103 = tp.sym(bl_unf); tp.trans(_u103,  a_len_p) };
    let lt_len_p = { let _a237 = archive_theories::prov_holw_v2::mk_list_len(tp.arena_mut(), byte, vp); mk_nat_lt(tp.arena_mut(),  vi, _a237) };
    let a_lt_lp = tp.assume(lt_len_p);
    let p_lt_n = { let _u104 = { let _u190 = tp.refl(vi); tp.app2_eq(lt_c, _u190,  len_p_list) }; tp.eq_mp(_u104,  a_lt_lp) };
    let body_ok = tp.mp(l, cur_imp, p_lt_n);
    Ok({ let _u105 = tp.disch(l, lt_len_p, body_ok); tp.forall_intro(l,  40,  nat, _u105) })
}

/// Steps backward across the first 5 header instructions (`CONST r0, 0; LOAD32 r1, r0, 128;
/// CONST r15, pkg_len; EQ r4, r1, r15; JZ fb_pc`), discharging `len_p_eq_tm` (`C_BYTES_LEN vp = pkg_len`)!
#[allow(clippy::too_many_arguments)]
fn step_header_claim_len_eq(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog: &ProgTreeNode,
    compiled: &CompiledChecker,
    len_cache: &mut HashMap<TermId, Step>,
    first_jz_pc: usize,
    pkg_len: u64,
    vh: TermId,
    vp: TermId,
    vc: TermId,
    mem0_tm: TermId,
    ro0_tm: TermId,
    inv_mem_ro: TermId,
    goal_tm: TermId,
    a_len_h: Step,
    a_len_env: Step,
    len_p_eq_tm: TermId,
    safe_at_fb: Step,
    safe_after_jz_with_hyp: Step,
) -> Result<Step, String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
    let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
    let vro = tp.arena_mut().mk_fvar(32, nat);

    let r0 = compiled.reg_of(VarId(0)).ok_or_else(|| "missing r0".to_string())?;
    let r1 = compiled.reg_of(VarId(1)).ok_or_else(|| "missing r1".to_string())?;
    let r4 = compiled.reg_of(VarId(4)).ok_or_else(|| "missing r4".to_string())?;
    let r_tmp_const = compiled
        .instr_at(2)
        .ok_or_else(|| "missing pc 2".to_string())?[1]
        & 0x0F;

    let rn0 = mk_cf_num(tp.arena_mut(), u64::from(r0));
    let rn1 = mk_cf_num(tp.arena_mut(), u64::from(r1));
    let rn4 = mk_cf_num(tp.arena_mut(), u64::from(r4));
    let rnt = mk_cf_num(tp.arena_mut(), u64::from(r_tmp_const));
    let n0 = mk_cf_num(tp.arena_mut(), 0);
    let n128 = mk_cf_num(tp.arena_mut(), 128);
    let n_pl = mk_cf_num(tp.arena_mut(), pkg_len);
    let bv0 = mk_bv64_of_nat(tp.arena_mut(), n0);
    let bv_pl = mk_bv64_of_nat(tp.arena_mut(), n_pl);
    let l32_128 = mk_mem_load32(tp.arena_mut(), mem0_tm, n128);
    let bv_l32 = mk_bv64_of_nat(tp.arena_mut(), l32_128);

    // Prove `⊢ C_MEM_LOAD32 mem0 128 = C_BYTES_LEN vp` from `vm.pack_env_load32_claim_len`!
    let l32_eq_len_p = {
        let r = ref_core(core, tp, vm.pack_env_load32_claim_len)?;
        let inst = tp.inst_term(r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        tp.mp_many(l, inst, &[a_len_h, a_len_env])
    };

    // Build exact invariants across pc 0..=4:
    // inv_mr_r0: inv_mem_ro /\ regs[r0] = bv(0)
    // inv_after_1: inv_mem_ro /\ regs[r1] = bv(load32(mem0, 128))
    // inv_after_2: inv_after_1 /\ regs[r_tmp] = bv(pkg_len)
    // inv_after_3: inv_mem_ro /\ (regs[r4] != bv(0) ==> C_BYTES_LEN vp = pkg_len)
    let imr_app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
    let inv_mr_r0 = {
        let eq0 = { let _m14 = tp.arena_mut().mk_app(vregs, rn0); tp.arena_mut().mk_eq_typed(bv, _m14,  bv0) };
        { let _a238 = mk_c_and(tp.arena_mut(), imr_app, eq0); mk_lam_many(tp.arena_mut(),  &[(30, regs_ty), (31, mem_ty), (32, nat)], _a238) }
    };
    let inv_after_1 = {
        let eq1 = { let _m15 = tp.arena_mut().mk_app(vregs, rn1); tp.arena_mut().mk_eq_typed(bv, _m15,  bv_l32) };
        { let _a239 = mk_c_and(tp.arena_mut(), imr_app, eq1); mk_lam_many(tp.arena_mut(),  &[(30, regs_ty), (31, mem_ty), (32, nat)], _a239) }
    };
    let inv_after_2 = {
        let a1_app = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
        let eq2 = { let _m16 = tp.arena_mut().mk_app(vregs, rnt); tp.arena_mut().mk_eq_typed(bv, _m16,  bv_pl) };
        { let _a240 = mk_c_and(tp.arena_mut(), a1_app, eq2); mk_lam_many(tp.arena_mut(),  &[(30, regs_ty), (31, mem_ty), (32, nat)], _a240) }
    };
    let r4_eq0 = { let _m17 = { let _a241 = tp.arena_mut().mk_app(vregs, rn4); mk_nat_of_bv64(tp.arena_mut(), _a241) }; tp.arena_mut().mk_eq_typed(nat, _m17,  n0) };
    let r4_nz_imp = { let _a242 = mk_c_not(tp.arena_mut(), r4_eq0); holw_sdk::mk_c_imp(tp.arena_mut(), _a242,  len_p_eq_tm) };
    let inv_after_3 = { let _a243 = mk_c_and(tp.arena_mut(), imr_app, r4_nz_imp); mk_lam_many(
        tp.arena_mut(), 
        &[(30, regs_ty), (31, mem_ty), (32, nat)], _a243, 
    ) };
    let inv_after_jz = { let _a244 = mk_c_and(tp.arena_mut(), imr_app, len_p_eq_tm); mk_lam_many(
        tp.arena_mut(), 
        &[(30, regs_ty), (31, mem_ty), (32, nat)], _a244, 
    ) };

    // 1. Lift `len_p_eq_tm ==> C_CF_SAFE (first_jz_pc + 1) inv_mem_ro goal_tm` into `C_CF_SAFE (first_jz_pc + 1) inv_after_jz goal_tm`
    let safe_fall = {
        let d_lp = tp.disch(l, len_p_eq_tm, safe_after_jz_with_hyp);
        let app_ajz = mk_app3(tp.arena_mut(), inv_after_jz, vregs, vmem, vro);
        let a_ajz = tp.assume(app_ajz);
        let h_split = { let _u106 = { let _u191 = { let _u213 = tp.beta_n(inv_after_jz, &[vregs, vmem, vro]); tp.eq_mp(_u213,  a_ajz) }; tp.disch(l,  app_ajz, _u191) }; tp.forall_intro_many(
            l, 
            &[(30, regs_ty), (31, mem_ty), (32, nat)], _u106, 
        ) };
        { let _p26 = mk_cf_num(tp.arena_mut(), (first_jz_pc + 1) as u64); checker_forge::synth::prove_safe_extract_prop(
            core,  tp,  bundle,  prog.term(), _p26, 
            inv_after_jz,  inv_mem_ro,  len_p_eq_tm,  goal_tm,  h_split,  d_lp, 
        )? }
    };

    // 2. Step JZ at `first_jz_pc`: `inv_after_3` -> `taken = safe_at_fb`, `fall = safe_fall` (`inv_after_jz`)!
    let mut cur_s = {
        let w = compiled.instr_at(first_jz_pc).ok_or_else(|| "missing first_jz_pc".to_string())?;
        let fb_tgt = usize::from(u16::from_le_bytes([w[2], w[3]]));
        let step_eq = prove_vm_step_at_pc_norm(core, tp, chkvm, num, &bundle.steps, prog, len_cache, first_jz_pc, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "fjz srhs")?;
        let (_, st_tm) = dest_app_res(tp, srhs, "fjz st")?;
        let (_, pc_cond, _, _) = checker_forge::synth::dest_vm_state_fields(tp, st_tm, "fjz st")?;
        let (p1, _) = dest_app_res(tp, pc_cond, "fjz f")?;
        let (p2, _) = dest_app_res(tp, p1, "fjz t")?;
        let (_, cond_body) = dest_app_res(tp, p2, "fjz c")?;
        let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
        let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
        let step_l = { let _u107 = { let _a245 = &[(cond_body, tp.sym(bt_c))]; rewrite_subterms(tp,  srhs, _a245)? }; tp.trans(step_eq, _u107) };
        let app3 = mk_app3(tp.arena_mut(), inv_after_3, vregs, vmem, vro);
        let h_step = { let _u108 = tp.disch(l, app3, step_l); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u108) };

        let c_app = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
        let not_c = mk_c_not(tp.arena_mut(), c_app);
        let h_pt = {
            let a3 = tp.assume(app3);
            let p_imr = { let _u109 = { let _u192 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]); tp.eq_mp(_u192,  a3) }; tp.conj_l(l, _u109) };
            { let _u110 = tp.disch_many(l, &[app3, c_app], p_imr); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u110) }
        };
        let h_pf = {
            let a3 = tp.assume(app3);
            let a_nc = tp.assume(not_c);
            let cj3 = { let _u111 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]); tp.eq_mp(_u111,  a3) };
            let p_imr = tp.conj_l(l, cj3);
            let p_imp = tp.conj_r(l, cj3);
            // `not_c` is `~(cond_lam vregs vmem vro)`, beta-equiv to `~(rep(regs r4) = 0)`!
            let not_c_eq = { let _u112 = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT); tp.app_eq(_u112,  bt_c) };
            let p_r4_nz = tp.eq_mp(not_c_eq, a_nc);
            let p_lp = tp.mp(l, p_imp, p_r4_nz);
            let p_ajz = { let _u113 = tp.beta_n(inv_after_jz, &[vregs, vmem, vro]); let _u114 = tp.conj(l, p_imr, p_lp); tp.eq_mp_rev(_u113, _u114) };
            { let _u115 = tp.disch_many(l, &[app3, not_c], p_ajz); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u115) }
        };
        { let _p27 = mk_cf_num(tp.arena_mut(), first_jz_pc as u64); let _p28 = mk_cf_num(tp.arena_mut(), fb_tgt as u64); let _p29 = mk_cf_num(tp.arena_mut(), (first_jz_pc + 1) as u64); checker_forge::synth::prove_safe_jz_step(
            core,  tp,  bundle,  prog.term(),  None, _p27, _p28, _p29, 
            inv_after_3,  inv_mem_ro,  inv_after_jz,  cond_lam,  goal_tm, 
            h_step,  h_pt,  h_pf,  safe_at_fb,  safe_fall, 
        )? }
    };

    let rse = ref_core(core, tp, vm.reg_set_eq)?;
    let rsn = ref_core(core, tp, vm.reg_set_neq)?;

    // 3. Step pc 3 (`EQ r4, r1, r_tmp`): `inv_after_2` -> `inv_after_3`!
    cur_s = {
        let eq_pc = first_jz_pc - 1;
        let step_eq = prove_vm_step_at_pc_norm(core, tp, chkvm, num, &bundle.steps, prog, len_cache, eq_pc, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "eq srhs")?;
        let (_, st_tm) = dest_app_res(tp, srhs, "eq st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(tp, st_tm, "eq st")?;
        let (_, eq_bv_raw) = dest_app_res(tp, nr_body, "eq bv")?;
        let app2 = mk_app3(tp.arena_mut(), inv_after_2, vregs, vmem, vro);
        let a2 = tp.assume(app2);
        let cj2 = { let _u116 = tp.beta_n(inv_after_2, &[vregs, vmem, vro]); tp.eq_mp(_u116,  a2) };
        let p_a1 = tp.conj_l(l, cj2);
        let p_rt = tp.conj_r(l, cj2);
        let cj1 = { let _u117 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]); tp.eq_mp(_u117,  p_a1) };
        let p_imr_old = tp.conj_l(l, cj1);
        let p_r1 = tp.conj_r(l, cj1);
        let p_imr_new = { let _u118 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]); let _u119 = { let _u193 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]); tp.eq_mp(_u193,  p_imr_old) }; tp.eq_mp_rev(_u118, _u119) };

        // Prove `~(rep(nr_body r4) = 0) ==> C_BYTES_LEN vp = pkg_len`!
        let r4_new_eq0 = { let _m18 = { let _a246 = tp.arena_mut().mk_app(nr_body, rn4); mk_nat_of_bv64(tp.arena_mut(), _a246) }; tp.arena_mut().mk_eq_typed(nat, _m18,  n0) };
        let not_r4_new0 = mk_c_not(tp.arena_mut(), r4_new_eq0);
        let p_imp_lp = {
            let a_nz = tp.assume(not_r4_new0);
            let rse_4 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn4), (2, bv, eq_bv_raw)]);
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let rep_r4_eq = tp.app_eq(rep_c, rse_4);
            let eq0_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
            let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
            let p_raw_nz = { let _u120 = { let _u194 = { let _u214 = tp.refl(n0); tp.app2_eq(eq0_c,  rep_r4_eq, _u214) }; tp.app_eq(not_c, _u194) }; tp.eq_mp(_u120,  a_nz) };
            let (_, cond_nat) = dest_app_res(tp, eq_bv_raw, "eq cond_nat")?;
            let (_, cond_eq_bv, _) = {
                let (c1, _) = dest_app_res(tp, cond_nat, "eq cond else")?;
                let (c2, _) = dest_app_res(tp, c1, "eq cond then")?;
                let (_, g) = dest_app_res(tp, c2, "eq cond g")?;
                (c1, g, c2)
            };
            let bv01_r = ref_core(core, tp, bundle.hoare.bv64_cond01_nz)?;
            let p_cond_holds = { let _u121 = tp.inst_term(bv01_r, vec![(0, b, cond_eq_bv)]); tp.mp(l, _u121,  p_raw_nz) };
            // `cond_eq_bv` is `rep(regs r1) = rep(regs r_tmp)`!
            let rep_r1_eq = {
                let s1 = tp.app_eq(rep_c, p_r1);
                let l32_lt_p32 = {
                    let r = ref_core(core, tp, bundle.hoare.mem_load32_lt_p32)?;
                    tp.inst_term(r, vec![(0, mem_ty, mem0_tm), (1, nat, n128)])
                };
                let p32_lt_p64 = unreachable_free_p32_lt_p64(core, tp, bundle)?;
                let llt = ref_core(core, tp, vm.nat_lt_trans)?;
                let p32_c = tp.arena_mut().mk_const0(C_POW2_32);
                let p64_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_64);
                let llt_i = tp.inst_term(llt, vec![(0, nat, l32_128), (1, nat, p32_c), (2, nat, p64_c)]);
                let l32_lt_p64 = tp.mp_many(l, llt_i, &[l32_lt_p32, p32_lt_p64]);
                let rofn = ref_core(core, tp, vm.bv64_rep_of_nat_lt)?;
                let s2 = { let _u122 = tp.inst_term(rofn, vec![(0, nat, l32_128)]); tp.mp(l, _u122,  l32_lt_p64) };
                tp.trans_chain(&[s1, s2, l32_eq_len_p])
            };
            let rep_rt_eq = {
                let s1 = tp.app_eq(rep_c, p_rt);
                let s2 = prove_bv64_of_num_id(core, tp, bundle, pkg_len)?;
                tp.trans(s1, s2)
            };
            let eq_rw = tp.app2_eq(eq0_c, rep_r1_eq, rep_rt_eq);
            let p_lp = tp.eq_mp(eq_rw, p_cond_holds);
            tp.disch(l, not_r4_new0, p_lp)
        };

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let nr_sym = { let _u123 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_u123) };
        let nm_sym = { let _u124 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_u124) };
        let step_l = { let _u125 = rewrite_subterms(tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _u125) };
        let h_step = { let _u126 = tp.disch(l, app2, step_l); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u126) };
        let p_af = { let _u127 = tp.beta_n(inv_after_3, &[nr_body, vmem, vro]); let _u128 = tp.conj(l, p_imr_new, p_imp_lp); tp.eq_mp_rev(_u127, _u128) };
        let ap = { let _u129 = { let _u195 = tp.app_eq(inv_after_3, nr_sym); tp.mk_comb(_u195,  nm_sym) }; let _u130 = tp.refl(vro); tp.mk_comb(_u129, _u130) };
        let h_post = { let _u131 = { let _u196 = tp.eq_mp(ap, p_af); tp.disch(l,  app2, _u196) }; tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u131) };
        { let _p30 = mk_cf_num(tp.arena_mut(), eq_pc as u64); prove_safe_step_cont(
            core,  tp,  bundle,  prog.term(),  None, _p30,  pc2_tm,  inv_after_2,  inv_after_3, 
            goal_tm,  nr_tm,  nm_tm,  h_step,  h_post,  cur_s, 
        )? }
    };

    // 4. Step pc 2 (`CONST r_tmp, pkg_len`): `inv_after_1` -> `inv_after_2`!
    cur_s = {
        let c_pc = 2usize;
        let step_eq = prove_vm_step_at_pc_norm(core, tp, chkvm, num, &bundle.steps, prog, len_cache, c_pc, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "p2 srhs")?;
        let (_, st_tm) = dest_app_res(tp, srhs, "p2 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(tp, st_tm, "p2 st")?;
        let (_, c_bv_raw) = dest_app_res(tp, nr_body, "p2 bv")?;
        let app1 = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
        let a1 = tp.assume(app1);
        let cj1 = { let _u132 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]); tp.eq_mp(_u132,  a1) };
        let p_imr_old = tp.conj_l(l, cj1);
        let p_r1_old = tp.conj_r(l, cj1);
        let p_imr_new = { let _u133 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]); let _u134 = { let _u197 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]); tp.eq_mp(_u197,  p_imr_old) }; tp.eq_mp_rev(_u133, _u134) };
        let neq_rt_r1 = prove_cf_neq(tp, prov, num, u64::from(r1), u64::from(r_tmp_const))?;
        let rsn_1 = { let _u135 = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rnt), (2, bv, c_bv_raw), (3, nat, rn1)]); tp.mp(l, _u135,  neq_rt_r1) };
        let p_r1_new = tp.trans(rsn_1, p_r1_old);
        let p_a1_new = { let _u136 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]); let _u137 = tp.conj(l, p_imr_new, p_r1_new); tp.eq_mp_rev(_u136, _u137) };
        let rse_t = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rnt), (2, bv, c_bv_raw)]);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let mul1 = checker_forge::prove_cf_mul(tp, prov, num, pkg_len, 1);
        let p_rt_new = { let _u138 = tp.app_eq(bv_c, mul1); tp.trans(rse_t, _u138) };
        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let nr_sym = { let _u139 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_u139) };
        let nm_sym = { let _u140 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_u140) };
        let step_l = { let _u141 = rewrite_subterms(tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _u141) };
        let h_step = { let _u142 = tp.disch(l, app1, step_l); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u142) };
        let p_af = { let _u143 = tp.beta_n(inv_after_2, &[nr_body, vmem, vro]); let _u144 = tp.conj(l, p_a1_new, p_rt_new); tp.eq_mp_rev(_u143, _u144) };
        let ap = { let _u145 = { let _u198 = tp.app_eq(inv_after_2, nr_sym); tp.mk_comb(_u198,  nm_sym) }; let _u146 = tp.refl(vro); tp.mk_comb(_u145, _u146) };
        let h_post = { let _u147 = { let _u199 = tp.eq_mp(ap, p_af); tp.disch(l,  app1, _u199) }; tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u147) };
        { let _p31 = mk_cf_num(tp.arena_mut(), 2); prove_safe_step_cont(
            core,  tp,  bundle,  prog.term(),  None, _p31,  pc2_tm,  inv_after_1,  inv_after_2, 
            goal_tm,  nr_tm,  nm_tm,  h_step,  h_post,  cur_s, 
        )? }
    };

    // 5. Step pc 1 (`LOAD32 r1, r0, 128`): `inv_mr_r0` -> `inv_after_1`!
    cur_s = {
        let app0 = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a0 = tp.assume(app0);
        let cj0 = { let _u148 = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]); tp.eq_mp(_u148,  a0) };
        let p_imr_old = tp.conj_l(l, cj0);
        let p_r0 = tp.conj_r(l, cj0);
        let eq_m = { let _u149 = { let _u200 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]); tp.eq_mp(_u200,  p_imr_old) }; tp.conj_l(l, _u149) };
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let rep_r0_0 = { let _u150 = tp.app_eq(rep_c, p_r0); let _u151 = prove_bv64_of_num_id(core, tp, bundle, 0)?; tp.trans(_u150, _u151) };
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let ea_eq = { let _u152 = { let _u201 = tp.refl(n128); tp.app2_eq(add_c,  rep_r0_0, _u201) }; let _u153 = prove_cf_add(tp, prov, num, 0, 128); tp.trans(_u152, _u153) };
        let end_eq = { let _u154 = { let _u202 = { let _u215 = mk_cf_num(tp.arena_mut(), 4); tp.refl(_u215) }; tp.app2_eq(add_c,  ea_eq, _u202) }; let _u155 = prove_cf_add(tp, prov, num, 128, 4); tp.trans(_u154, _u155) };
        let cap_eq = ref_core(core, tp, num.vm_mem_bytes_eq_num)?;
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let le_n = prove_cf_le(tp, prov, num, 132, holw_sdk::v2::VM_MEM_BYTES as u64)?;
        let p_inb = { let _u156 = tp.app2_eq(le_c, end_eq, cap_eq); tp.eq_mp_rev(_u156,  le_n) };

        let step_eq = prove_vm_step_at_pc_norm(core, tp, chkvm, num, &bundle.steps, prog, len_cache, 1, vregs, vmem, vro, &[p_inb])?;
        let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "p1 srhs")?;
        let (_, st_tm) = dest_app_res(tp, srhs, "p1 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(tp, st_tm, "p1 st")?;
        let (_, load_bv_raw) = dest_app_res(tp, nr_body, "p1 bv")?;
        let p_imr_new = { let _u157 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]); let _u158 = { let _u203 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]); tp.eq_mp(_u203,  p_imr_old) }; tp.eq_mp_rev(_u157, _u158) };
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let rse_1 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw)]);
        let p_r1_new = { let _u159 = { let _u204 = tp.app2_eq(l32_c, eq_m, ea_eq); tp.app_eq(bv_c, _u204) }; tp.trans(rse_1, _u159) };
        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let nr_sym = { let _u160 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_u160) };
        let nm_sym = { let _u161 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_u161) };
        let step_l = { let _u162 = rewrite_subterms(tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _u162) };
        let h_step = { let _u163 = tp.disch(l, app0, step_l); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u163) };
        let p_af = { let _u164 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]); let _u165 = tp.conj(l, p_imr_new, p_r1_new); tp.eq_mp_rev(_u164, _u165) };
        let ap = { let _u166 = { let _u205 = tp.app_eq(inv_after_1, nr_sym); tp.mk_comb(_u205,  nm_sym) }; let _u167 = tp.refl(vro); tp.mk_comb(_u166, _u167) };
        let h_post = { let _u168 = { let _u206 = tp.eq_mp(ap, p_af); tp.disch(l,  app0, _u206) }; tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u168) };
        { let _p32 = mk_cf_num(tp.arena_mut(), 1); prove_safe_step_cont(
            core,  tp,  bundle,  prog.term(),  None, _p32,  pc2_tm,  inv_mr_r0,  inv_after_1, 
            goal_tm,  nr_tm,  nm_tm,  h_step,  h_post,  cur_s, 
        )? }
    };

    // 6. Step pc 0 (`CONST r0, 0`): `inv_mem_ro` -> `inv_mr_r0`!
    let step_eq = prove_vm_step_at_pc_norm(core, tp, chkvm, num, &bundle.steps, prog, len_cache, 0, vregs, vmem, vro, &[])?;
    let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "p0 srhs")?;
    let (_, st_tm) = dest_app_res(tp, srhs, "p0 st")?;
    let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(tp, st_tm, "p0 st")?;
    let (_, c0_bv_raw) = dest_app_res(tp, nr_body, "p0 bv")?;
    let a_imr = tp.assume(imr_app);
    let p_imr_new = { let _u169 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]); let _u170 = { let _u207 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]); tp.eq_mp(_u207,  a_imr) }; tp.eq_mp_rev(_u169, _u170) };
    let rse_0 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn0), (2, bv, c0_bv_raw)]);
    let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
    let p_r0_new = { let _u171 = { let _u208 = checker_forge::prove_cf_mul(tp, prov, num, 0, 1); tp.app_eq(bv_c, _u208) }; tp.trans(rse_0, _u171) };
    let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
    let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
    let nr_sym = { let _u172 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_u172) };
    let nm_sym = { let _u173 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_u173) };
    let step_l = { let _u174 = rewrite_subterms(tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _u174) };
    let h_step = { let _u175 = tp.disch(l, imr_app, step_l); tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u175) };
    let p_af = { let _u176 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]); let _u177 = tp.conj(l, p_imr_new, p_r0_new); tp.eq_mp_rev(_u176, _u177) };
    let ap = { let _u178 = { let _u209 = tp.app_eq(inv_mr_r0, nr_sym); tp.mk_comb(_u209,  nm_sym) }; let _u179 = tp.refl(vro); tp.mk_comb(_u178, _u179) };
    let h_post = { let _u180 = { let _u210 = tp.eq_mp(ap, p_af); tp.disch(l,  imr_app, _u210) }; tp.forall_intro_many(l,  &[(30, regs_ty), (31, mem_ty), (32, nat)], _u180) };
    let _ = (ro0_tm, C_LIST_FLATMAP);
    prove_safe_step_cont(
        core, tp, bundle, prog.term(), None,
        n0, pc2_tm, inv_mem_ro, inv_mr_r0,
        goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s,
    )
}

/// Proves `⊢ C_POW2_32 < C_POW2_64` in `0x07` cleanly using `prove_cf_suc(u64::MAX)`.
fn unreachable_free_p32_lt_p64(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let k_tm = mk_cf_num(tp.arena_mut(), 1u64 << 32);
    let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p64_eq = ref_core(core, tp, num.pow2_64_eq_num)?;
    let le_max = prove_cf_le(tp, prov, num, 1u64 << 32, u64::MAX)?;
    let lsi = ref_core(core, tp, prov.nat_lt_suc_iff)?;
    let lsi_i = tp.inst_term(lsi, vec![(0, nat, k_tm), (1, nat, max_tm)]);
    let lt_smax = tp.eq_mp_rev(lsi_i, le_max);
    let suc_max = checker_forge::prove_cf_suc(tp, prov, num, u64::MAX);
    let r_k = tp.refl(k_tm);
    let rw_lt1 = tp.app2_eq(lt_c, r_k, suc_max);
    let lt_p64_num = tp.eq_mp(rw_lt1, lt_smax);
    let rw_lt2 = tp.app2_eq(lt_c, p32_eq, p64_eq);
    Ok(tp.eq_mp_rev(rw_lt2, lt_p64_num))
}

/// Helper: computes the v2 theorem digest of one of the 3 Darwin corpus claims (`0=Seats, 1=Store, 2=DurableStore`).
pub fn darwin_claim_v2_digest(machine_idx: usize) -> Result<Digest128, String> {
    let (arena, _, claims) = build_darwin_claim_arena();
    let cl = *claims
        .get(machine_idx)
        .ok_or_else(|| format!("invalid darwin machine_idx {machine_idx}"))?;
    hash_v2_thm_from_legacy(&arena, cl).map_err(|e| format!("hash darwin claim: {e}"))
}
