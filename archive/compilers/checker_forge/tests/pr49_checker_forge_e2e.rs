//! End-to-end Stage 4 PR-49 Shard A1 integration test for `checker-forge`:
//!
//! 1. Compiles a real non-trivial `CheckIR` checker (`K_ctx0_loop`) using `pkg_reader`
//!    (`emit_load_header`, `emit_check_bytes_eq`, `emit_verify_ctx_exact` for Lock 1 Rule 5.4),
//!    `IfZero`, `Guard`, `While`, and `Return(Reject | Accept | Fallback)`.
//! 2. Synthesizes its unconditional `0x07` HOL-W soundness proof (`used_axioms <= 0x07`,
//!    empty hyps, `conditional_bridges = 0`) matching `holw_sdk::v2::soundness_template(&code)`
//!    byte-for-byte, using compositional `CheckerForgeBundle`, memoized `ProgTreeNode` fetch,
//!    normalized 1-step dispatch, `exec_step_cont_direct` / `exec_step_jz_guard_nonaccept`,
//!    `prove_safe_while_ind` (`nat_strong_ind` loop induction), `prove_mem_load{32,64}_eq_lits`,
//!    `bytes_eq_of_snd_nth`, and `prov_holw_intro` + `hol_deriv_refl`.
//! 3. Live `SeedCore` (`kernel/c99/build/holw-seed`) verification:
//!    - Admits PR-47 reflection theories (`prov_holw_v2` + `chkvm`), verifies
//!      `seed.defgraph() == PIN_REFLECT_DEFGRAPH` (exact 128-byte dual-family digest).
//!    - Admits `checker-forge` + synthesized soundness `.holb` + prerequisite `ctx[0]` theorem.
//!    - Registers the forged `.reg` checker via `SeedCore::register_checker`.
//!    - Verifies 1-byte bytecode mutation in `.reg` is REJECTED.
//!    - Verifies missing `ctx[0]` (`used = []`, Rule 5.4) is REJECTED.
//!    - Verifies tampered `ctx[0]` (`used = [other_thm]`, Rule 5.4) is REJECTED.
//!    - Verifies tampered claim (caught by `CheckIR::While` loop) is REJECTED.
//!    - Verifies non-empty cert returns `Fallback` (`HALT 2`) and is REJECTED.
//!    - Admits a brand-new live `.chk` theorem (`(x0 = x0) = (x0 = x0)`) via `SeedCore::admit_chk`
//!      citing `used = [thm(x0 = x0)]`.
//!    - Writes the entire live v2 CAS ledger and replays it cleanly from genesis via the
//!      external `kernel/c99/build/holw-seed replay --cas <dir>` and `has-thm` CLI commands!

use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::{
    compute_pin_reflect_defgraph, exec_chkisa_ref, mk_nat_of_bv64, mk_pack_env,
    pack_chk_env_bytes, ty_bv64, ty_prog, VmStatus, C_BYTES_LEN, C_MAX_CHK_ENV, C_N128,
    C_VM_ACCEPT, C_VM_FALLBACK, C_VM_INIT_STATE, C_VM_REJECT, OP_ADD, OP_CONST, OP_EQ, OP_JMP,
    OP_JZ, OP_LOAD32, OP_LOAD64, OP_LOAD8, OP_LTU, OP_MOV, OP_SUB,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_forall, mk_c_not, mk_fst, mk_lam, mk_lam_many, mk_pair,
    mk_snd, ty_pair, Step, TheoryArena, TheoryProof, C_FST, C_SND,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, list_fold_nil_step, mk_append, mk_cons, mk_nat_pred,
    mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat, C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_htm_app, mk_htm_const, mk_htm_fvar, mk_list_len, mk_list_map, mk_list_nth,
    mk_nat_add, mk_nat_le, mk_nat_lit, mk_nat_lt, mk_nat_mul, mk_nat_sub, mk_prov_holw_v2, ty_byte,
    ty_bytes_v2, ty_htm, ty_hty, ty_sig, C_CANON_TERM, C_ENC_LE16, C_ENC_LE32, C_ENCODE_PKG,
    C_HTM_EQ, C_HTY_BOOL, C_HTY_FUN, C_HTY_REC, C_LIST_ALL, C_LIST_FLATMAP, C_LIST_LEN, C_LIST_NTH,
    C_LIST_STRICT_ASC, C_LIST_SUBSET, C_N64, C_NAT_ADD, C_NAT_LE, C_NAT_LT, C_NAT_MUL, C_NAT_SUB,
    C_PKG_WF, C_POW2_16, C_POW2_32, C_POW2_64, C_PROV_HOLW_V2, C_SIG_CONST_SIG, C_SIG_CTOR_ARITY,
    C_SIG_EXTENDS, C_SIG_WF, C_TM_HAS_TY, C_TM_IN_RANGE, C_TY_IN_RANGE, C_TY_MAX_VAR_LT,
    C_TY_SUBST_LIST, C_TY_WF,
};
use checker_forge::num_lemmas::{
    admit_unfold_kernel_const, lookup_const_def_thm, lookup_thm_concl, prove_cf_div_mod,
    prove_cf_le, prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_sub, prove_cf_suc,
    prove_cf_unary_eq_num,
};
use checker_forge::proof_helpers::{
    admit_tp, cases_on_prop, cond_if_true, dest_app_res, dest_eq_res,
};
use checker_forge::{
    build_v2_chk_blob, build_v2_reg_blob, close_checker_soundness, emit_check_bytes_eq,
    emit_load_header, emit_verify_ctx_exact, lower_check_ir, mk_bytes_lit, mk_cf_num,
    mk_cf_safe_lt, mk_mem_load32, mk_mem_load64, mk_vm_state, prove_bytes_lit_len,
    prove_bytes_lit_nth_snd, prove_mem_load32_eq_lits, prove_mem_load64_eq_lits,
    prove_safe_while_ind, prove_vm_step_at_pc_norm, register_cf_vm_sigs, sync_core_to_seed,
    ty_cf_inv, verify_soundness_template_exact, write_v2_cas_ledger, BinOpKind, CheckIR,
    CheckerForgeBundle, CompiledChecker, IrBuilder, LoopInvHol, MemWidth, PkgHeaderVars,
    ProgTreeNode, ReturnCode, VarId,
};
use holw_sdk::core::Core;
use holw_sdk::hol::{HolArena, ProofOp, TermId, TypeId, CONST_EQ};
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::sha256::Hash;
use holw_sdk::v2::{
    canon_term_from_legacy, encode_holb_v2_from_legacy, encode_pkg_from_arena,
    hash_v2_thm_from_legacy, Digest128, ALLOWED_AXIOMS_V2, MAX_CHK_ENV, VM_MEM_BYTES,
};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("wrela_pr49_cf_{tag}_{pid}_{nanos}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for &b in d {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

/// Builds a fresh `HolArena` containing:
/// - `cl_src`: `(x0:Bool) = (x0:Bool)`
/// - `cl_dst`: `((x0:Bool) = (x0:Bool)) = ((x0:Bool) = (x0:Bool))`
/// - `cl_other`: `(x1:Bool) = (x1:Bool)`
/// - `cl_bad`: `((x0:Bool) = (x0:Bool)) = ((x1:Bool) = (x1:Bool))`
fn build_demo_terms() -> (HolArena, TermId, TermId, TermId, TermId) {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let x0 = a.mk_fvar(0, b);
    let x1 = a.mk_fvar(1, b);
    let cl_src = a.mk_eq_typed(b, x0, x0);
    let cl_dst = a.mk_eq_typed(b, cl_src, cl_src);
    let cl_other = a.mk_eq_typed(b, x1, x1);
    let cl_bad = a.mk_eq_typed(b, cl_src, cl_other);
    (a, cl_src, cl_dst, cl_other, cl_bad)
}

/// Builds a v2 `.holb` blob proving `⊢ x_id = x_id` (`used_axioms = 0`, 1-step `REFL`).
fn build_refl_fvar_holb_v2(fvar_id: u32) -> Vec<u8> {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let x = a.mk_fvar(fvar_id, b);
    let ops = vec![ProofOp::Refl(x)];
    encode_holb_v2_from_legacy(&a, &ops, |_| {
        Err(holw_sdk::v2::V2Error::InvalidArg("unexpected ref".into()))
    })
    .expect("encode refl v2 holb")
}

/// Compiles our real non-trivial `CheckIR` checker `K_ctx0_loop`:
/// - `emit_load_header` (`pkg_reader`)
/// - `IfZero` exact package length check (`pkg_end == 136 + total_len`)
/// - `Guard` empty cert check (`cert_end == pkg_end`, else `ReturnCode::Fallback`)
/// - `emit_check_bytes_eq` on `sig0` (8 bytes)
/// - `emit_verify_ctx_exact` on `&[&canon_cl_src]` (Lock 1 Rule 5.4: `n_ctx == 1` + 40-byte `ctx[0]`)
/// - `emit_check_bytes_eq` on `eq_bool_prefix` (16 bytes)
/// - `CheckIR::While` lockstep loop comparing all 40 bytes of `claim` LHS and RHS against `ctx[0]`
/// - `Return(ReturnCode::Accept)`
fn build_ctx0_loop_checker(
    sig0_bytes: &[u8],
    canon_cl_src: &[u8],
    eq_bool_prefix: &[u8],
) -> CompiledChecker {
    let total_pkg_len =
        (sig0_bytes.len() + 4 + canon_cl_src.len() + eq_bool_prefix.len() + 2 * canon_cl_src.len())
            as u64;
    let ctx0_off = 136u64 + (sig0_bytes.len() as u64) + 4;
    let cl_len = canon_cl_src.len() as u64;

    let cur = VarId(0);
    let pkg_end = VarId(1);
    let cert_end = VarId(2);
    let tmp1 = VarId(3);
    let tmp2 = VarId(4);
    let ctx_ptr = VarId(5);
    let lhs_ptr = VarId(6);
    let rhs_ptr = VarId(7);
    let rem = VarId(8);
    let b_ctx = VarId(9);

    let mut b = IrBuilder::new();
    emit_load_header(
        &mut b,
        PkgHeaderVars {
            cur,
            pkg_end,
            cert_end,
            tmp: tmp1,
        },
    );
    b.binop(tmp1, BinOpKind::Eq, pkg_end, 136u64 + total_pkg_len);
    b.if_zero(
        tmp1,
        CheckIR::Return(ReturnCode::Reject),
        CheckIR::Seq(Vec::new()),
    );
    b.binop(tmp1, BinOpKind::Eq, cert_end, pkg_end);
    b.guard_fallback(tmp1);
    emit_check_bytes_eq(
        &mut b,
        cur,
        pkg_end,
        sig0_bytes,
        tmp1,
        tmp2,
        ReturnCode::Reject,
    );
    emit_verify_ctx_exact(
        &mut b,
        cur,
        pkg_end,
        &[canon_cl_src],
        tmp1,
        tmp2,
        ReturnCode::Reject,
    );
    emit_check_bytes_eq(
        &mut b,
        cur,
        pkg_end,
        eq_bool_prefix,
        tmp1,
        tmp2,
        ReturnCode::Reject,
    );
    b.let_const(ctx_ptr, ctx0_off);
    b.let_var(lhs_ptr, cur);
    b.binop(rhs_ptr, BinOpKind::Add, cur, cl_len);
    b.let_const(rem, cl_len);

    let mut body = IrBuilder::new();
    body.load(b_ctx, MemWidth::U8, ctx_ptr, 0);
    body.load(tmp1, MemWidth::U8, lhs_ptr, 0);
    body.binop(tmp2, BinOpKind::Eq, b_ctx, tmp1);
    body.guard_reject(tmp2);
    body.load(tmp1, MemWidth::U8, rhs_ptr, 0);
    body.binop(tmp2, BinOpKind::Eq, b_ctx, tmp1);
    body.guard_reject(tmp2);
    body.binop(ctx_ptr, BinOpKind::Add, ctx_ptr, 1u64);
    body.binop(lhs_ptr, BinOpKind::Add, lhs_ptr, 1u64);
    body.binop(rhs_ptr, BinOpKind::Add, rhs_ptr, 1u64);
    body.binop(rem, BinOpKind::Sub, rem, 1u64);
    b.while_nz(rem, LoopInvHol::named("ctx0_eq_lockstep"), body.build());

    b.ret(ReturnCode::Accept);
    lower_check_ir(&b.build()).expect("lower K_ctx0_loop")
}

// ============================================================================
// Small Reusable `0x07` Arithmetic & List Helpers
// ============================================================================

fn unfold_const_in_tp(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    cid: u32,
    arg_tys: Vec<TypeId>,
) -> Result<Step, String> {
    let (dh, dc, _) = lookup_const_def_thm(core, cid, tp.arena_mut())?;
    let d = tp.ref_thm_concl(dh, dc);
    let args: Vec<TermId> = arg_tys
        .into_iter()
        .enumerate()
        .map(|(i, ty)| tp.arena_mut().mk_fvar(i as u32, ty))
        .collect();
    Ok(tp.unfold_const_app(d, &args))
}

fn prove_append_bytes_lit(
    tp: &mut TheoryProof<'_>,
    nl: &archive_theories::nat_list::NatListHashes,
    bs: &[u8],
    ys: TermId,
) -> Step {
    let byte = ty_byte(tp.arena_mut());
    let cons_c = tp
        .arena_mut()
        .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
    let mut tails = Vec::with_capacity(bs.len() + 1);
    let mut cur = mk_nil(tp.arena_mut(), byte);
    tails.push(cur);
    for &bv in bs.iter().rev() {
        let bl = mk_byte_lit(tp.arena_mut(), bv);
        cur = mk_cons(tp.arena_mut(), byte, bl, cur);
        tails.push(cur);
    }
    tails.reverse();

    let mut eq = append_nil_step(tp, nl, byte, ys);
    for i in (0..bs.len()).rev() {
        let bl = mk_byte_lit(tp.arena_mut(), bs[i]);
        let step_c = append_cons_step(tp, nl, byte, bl, tails[i + 1], ys);
        let r_bl = tp.refl(bl);
        let lift = tp.app2_eq(cons_c, r_bl, eq);
        eq = tp.trans(step_c, lift);
    }
    eq
}

fn prove_nat_to_byte_lit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    b_val: u8,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bl = mk_byte_lit(tp.arena_mut(), b_val);
    let btn_bl = checker_forge::prove_cf_byte_to_nat(tp, prov, num, b_val);
    let b_num = mk_cf_num(tp.arena_mut(), u64::from(b_val));
    let ntb_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let b_lt_p8 = {
        let lt_n = prove_cf_lt(tp, prov, num, u64::from(b_val), 256)?;
        let rb = tp.refl(b_num);
        let rw = tp.app2_eq(lt_c, rb, p8_eq);
        tp.eq_mp_rev(rw, lt_n)
    };
    let bton = ref_core(core, tp, prov.byte_to_nat_of_nat)?;
    let bton_i = tp.inst_term(bton, vec![(0, nat, b_num)]);
    let p8 = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_8);
    let mid = ref_core(core, tp, prov.nat_mod_id)?;
    let mid_i = tp.inst_term(mid, vec![(0, nat, b_num), (1, nat, p8)]);
    let mod_eq = tp.mp(l, mid_i, b_lt_p8);
    let bton_ok = tp.trans(bton_i, mod_eq);
    let btn_s = tp.sym(btn_bl);
    let eq_btn = tp.trans(bton_ok, btn_s);
    let binj = ref_core(core, tp, bundle.hoare.byte_to_nat_inj)?;
    let ntb_b = tp.arena_mut().mk_app(ntb_c, b_num);
    let binj_i = tp.inst_term(binj, vec![(0, byte, ntb_b), (1, byte, bl)]);
    Ok(tp.mp(l, binj_i, eq_btn))
}

fn prove_enc_le16_small(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    n: u16,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let u = unfold_const_in_tp(core, tp, C_ENC_LE16, vec![nat])?;
    let n_u = mk_nat_lit(tp.arena_mut(), u32::from(n));
    let n_eq = prove_cf_unary_eq_num(tp, prov, num, u32::from(n));
    let u_i = tp.inst_term(u, vec![(0, nat, n_u)]);
    let div_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
    let ntb_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
    let bcons_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_BCONS);
    let cons_c = tp
        .arena_mut()
        .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
    let (bc_dh, bc_dc, _) =
        lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BCONS, tp.arena_mut())?;
    let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
    let (bn_dh, bn_dc, _) =
        lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
    let bn_def = tp.ref_thm_concl(bn_dh, bn_dc);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;

    let (q1, _) = prove_cf_div_mod(tp, prov, num, u64::from(n), 256)?;
    let b0_eq = {
        let s1 = tp.app_eq(ntb_c, n_eq);
        let s2 = prove_nat_to_byte_lit(core, tp, bundle, (n & 0xff) as u8)?;
        tp.trans(s1, s2)
    };
    let b1_eq = {
        let d1 = tp.app2_eq(div_c, n_eq, p8_eq);
        let q1_eq = tp.trans(d1, q1);
        let s1 = tp.app_eq(ntb_c, q1_eq);
        let s2 = prove_nat_to_byte_lit(core, tp, bundle, (n >> 8) as u8)?;
        tp.trans(s1, s2)
    };
    let bl0 = mk_byte_lit(tp.arena_mut(), (n & 0xff) as u8);
    let bl1 = mk_byte_lit(tp.arena_mut(), (n >> 8) as u8);
    let nil_b = mk_nil(tp.arena_mut(), byte);
    let tail1 = mk_cons(tp.arena_mut(), byte, bl1, nil_b);
    let _ = (cons_c, bytes);
    let bc1_u = tp.unfold_const_app(bc_def, &[bl1, nil_b]);
    let c1_raw = tp.app2_eq(bcons_c, b1_eq, bn_def);
    let c1 = tp.trans(c1_raw, bc1_u);
    let bc0_u = tp.unfold_const_app(bc_def, &[bl0, tail1]);
    let c0_raw = tp.app2_eq(bcons_c, b0_eq, c1);
    let c0 = tp.trans(c0_raw, bc0_u);
    Ok(tp.trans(u_i, c0))
}

fn prove_enc_le32_small(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    n: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let u = unfold_const_in_tp(core, tp, C_ENC_LE32, vec![nat])?;
    let n_u = mk_nat_lit(tp.arena_mut(), n);
    let n_eq = prove_cf_unary_eq_num(tp, prov, num, n);
    let u_i = tp.inst_term(u, vec![(0, nat, n_u)]);
    let div_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
    let ntb_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
    let bcons_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_BCONS);
    let (bc_dh, bc_dc, _) =
        lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BCONS, tp.arena_mut())?;
    let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
    let (bn_dh, bn_dc, _) =
        lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
    let bn_def = tp.ref_thm_concl(bn_dh, bn_dc);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;

    let v0 = u64::from(n);
    let v1 = v0 / 256;
    let v2 = v1 / 256;
    let v3 = v2 / 256;
    let (q1_step, _) = prove_cf_div_mod(tp, prov, num, v0, 256)?;
    let (q2_step, _) = prove_cf_div_mod(tp, prov, num, v1, 256)?;
    let (q3_step, _) = prove_cf_div_mod(tp, prov, num, v2, 256)?;
    let d1 = tp.app2_eq(div_c, n_eq, p8_eq);
    let q1_eq = tp.trans(d1, q1_step);
    let d2 = tp.app2_eq(div_c, q1_eq, p8_eq);
    let q2_eq = tp.trans(d2, q2_step);
    let d3 = tp.app2_eq(div_c, q2_eq, p8_eq);
    let q3_eq = tp.trans(d3, q3_step);

    let bs = n.to_le_bytes();
    let e0 = {
        let s1 = tp.app_eq(ntb_c, n_eq);
        let s2 = prove_nat_to_byte_lit(core, tp, bundle, bs[0])?;
        tp.trans(s1, s2)
    };
    let e1 = {
        let s1 = tp.app_eq(ntb_c, q1_eq);
        let s2 = prove_nat_to_byte_lit(core, tp, bundle, bs[1])?;
        tp.trans(s1, s2)
    };
    let e2 = {
        let s1 = tp.app_eq(ntb_c, q2_eq);
        let s2 = prove_nat_to_byte_lit(core, tp, bundle, bs[2])?;
        tp.trans(s1, s2)
    };
    let e3 = {
        let s1 = tp.app_eq(ntb_c, q3_eq);
        let s2 = prove_nat_to_byte_lit(core, tp, bundle, bs[3])?;
        tp.trans(s1, s2)
    };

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

    let _ = v3;
    let c3_raw = tp.app2_eq(bcons_c, e3, bn_def);
    let bc3_u = tp.unfold_const_app(bc_def, &[bls[3], t0]);
    let c3 = tp.trans(c3_raw, bc3_u);
    let c2_raw = tp.app2_eq(bcons_c, e2, c3);
    let bc2_u = tp.unfold_const_app(bc_def, &[bls[2], t1]);
    let c2 = tp.trans(c2_raw, bc2_u);
    let c1_raw = tp.app2_eq(bcons_c, e1, c2);
    let bc1_u = tp.unfold_const_app(bc_def, &[bls[1], t2]);
    let c1 = tp.trans(c1_raw, bc1_u);
    let c0_raw = tp.app2_eq(bcons_c, e0, c1);
    let bc0_u = tp.unfold_const_app(bc_def, &[bls[0], t3]);
    let c0 = tp.trans(c0_raw, bc0_u);
    Ok(tp.trans(u_i, c0))
}

/// Admits `⊢ a < SUC b ==> a < b \/ a = b` in `0x07`.
fn admit_nat_lt_suc_or_eq(core: &mut Core, bundle: &CheckerForgeBundle) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a2 = TheoryArena::new();
    register_cf_vm_sigs(&mut a2);
    let b_ty = a2.ty_bool();
    let nat2 = ty_nat(&mut a2);
    let va = a2.mk_fvar(0, nat2);
    let vb = a2.mk_fvar(1, nat2);
    let vm = a2.mk_fvar(2, nat2);
    let nz2 = mk_nat_zero(&mut a2);
    let mk_stmt = |a: &mut HolArena, x: TermId, y: TermId| {
        let sy = mk_nat_suc(a, y);
        let h = mk_nat_lt(a, x, sy);
        let c1 = mk_nat_lt(a, x, y);
        let c2 = a.mk_eq_typed(nat2, x, y);
        let or_t = archive_theories::logic::mk_c_or(a, c1, c2);
        mk_c_imp(a, h, or_t)
    };
    let stmt_ab = mk_stmt(&mut a2, va, vb);
    let all_a_st = mk_c_forall(&mut a2, 0, nat2, stmt_ab);
    let pred_b = mk_lam(&mut a2, 1, nat2, all_a_st);

    let mut tp2 = TheoryProof::new(&mut a2);
    let nc2 = ref_core(core, &mut tp2, bundle.vm.nat_cases)?;
    let nlt0_2 = ref_core(core, &mut tp2, prov.nat_not_lt_zero)?;
    let lsi_2 = ref_core(core, &mut tp2, prov.nat_lt_suc_iff)?;
    let ltu_2 = unfold_const_in_tp(core, &mut tp2, C_NAT_LT, vec![nat2, nat2])?;
    let lt_c2 = tp2.arena_mut().mk_const0(C_NAT_LT);
    let suc_c2 = tp2.arena_mut().mk_const0(C_NAT_SUC);

    let p_zero = {
        let s0 = mk_nat_suc(tp2.arena_mut(), nz2);
        let h = mk_nat_lt(tp2.arena_mut(), va, s0);
        let lt_0 = mk_nat_lt(tp2.arena_mut(), va, nz2);
        let eq_0 = tp2.arena_mut().mk_eq_typed(nat2, va, nz2);
        let or_g = archive_theories::logic::mk_c_or(tp2.arena_mut(), lt_0, eq_0);
        let a_h = tp2.assume(h);
        let br0 = {
            let a0 = tp2.assume(eq_0);
            let r = tp2.or_intro_r(l, lt_0, a0);
            tp2.disch(l, eq_0, r)
        };
        let sm = mk_nat_suc(tp2.arena_mut(), vm);
        let a_eq_sm = tp2.arena_mut().mk_eq_typed(nat2, va, sm);
        let brs = {
            let asm = tp2.assume(a_eq_sm);
            let rs0 = tp2.refl(s0);
            let rw = tp2.app2_eq(lt_c2, asm, rs0);
            let sm_lt_s0 = tp2.eq_mp(rw, a_h);
            let lsi_i = tp2.inst_term(lsi_2, vec![(0, nat2, sm), (1, nat2, nz2)]);
            let sm_le_0 = tp2.eq_mp(lsi_i, sm_lt_s0);
            let ltu_i = tp2.inst_term(ltu_2, vec![(0, nat2, vm), (1, nat2, nz2)]);
            let m_lt_0 = tp2.eq_mp_rev(ltu_i, sm_le_0);
            let nlt_i = tp2.inst_term(nlt0_2, vec![(0, nat2, vm)]);
            let fls = tp2.not_elim(l, nlt_i, m_lt_0);
            let g = tp2.false_elim(l, fls, or_g);
            let d = tp2.disch(l, a_eq_sm, g);
            tp2.forall_intro(l, 2, nat2, d)
        };
        let nc_i = tp2.inst_term(nc2, vec![(0, nat2, va), (1, b_ty, or_g)]);
        let done = tp2.mp_many(l, nc_i, &[br0, brs]);
        let d_h = tp2.disch(l, h, done);
        let all_a = tp2.forall_intro(l, 0, nat2, d_h);
        let bz = tp2.beta(pred_b, nz2);
        tp2.eq_mp_rev(bz, all_a)
    };
    let p_step = {
        let pb_app = tp2.arena_mut().mk_app(pred_b, vb);
        let a_pb = tp2.assume(pb_app);
        let b_vb = tp2.beta(pred_b, vb);
        let ih = tp2.eq_mp(b_vb, a_pb);
        let sb = mk_nat_suc(tp2.arena_mut(), vb);
        let ssb = mk_nat_suc(tp2.arena_mut(), sb);
        let h = mk_nat_lt(tp2.arena_mut(), va, ssb);
        let lt_sb = mk_nat_lt(tp2.arena_mut(), va, sb);
        let eq_sb = tp2.arena_mut().mk_eq_typed(nat2, va, sb);
        let or_g = archive_theories::logic::mk_c_or(tp2.arena_mut(), lt_sb, eq_sb);
        let a_h = tp2.assume(h);
        let a_eq0 = tp2.arena_mut().mk_eq_typed(nat2, va, nz2);
        let br0 = {
            let a0 = tp2.assume(a_eq0);
            let lz_2 = ref_core(core, &mut tp2, prov.nat_le_zero)?;
            let lsi_i = tp2.inst_term(lsi_2, vec![(0, nat2, nz2), (1, nat2, vb)]);
            let lz_i = tp2.inst_term(lz_2, vec![(0, nat2, vb)]);
            let z_lt_sb = tp2.eq_mp_rev(lsi_i, lz_i);
            let rsb = tp2.refl(sb);
            let rw = tp2.app2_eq(lt_c2, a0, rsb);
            let a_lt_sb = tp2.eq_mp_rev(rw, z_lt_sb);
            let r = tp2.or_intro_l(l, a_lt_sb, eq_sb);
            tp2.disch(l, a_eq0, r)
        };
        let sm = mk_nat_suc(tp2.arena_mut(), vm);
        let a_eq_sm = tp2.arena_mut().mk_eq_typed(nat2, va, sm);
        let brs = {
            let asm = tp2.assume(a_eq_sm);
            let rssb = tp2.refl(ssb);
            let rw = tp2.app2_eq(lt_c2, asm, rssb);
            let sm_lt_ssb = tp2.eq_mp(rw, a_h);
            let lsi_i = tp2.inst_term(lsi_2, vec![(0, nat2, sm), (1, nat2, sb)]);
            let sm_le_sb = tp2.eq_mp(lsi_i, sm_lt_ssb);
            let ltu_i = tp2.inst_term(ltu_2, vec![(0, nat2, vm), (1, nat2, sb)]);
            let m_lt_sb = tp2.eq_mp_rev(ltu_i, sm_le_sb);
            let ih_f = tp2.forall_elim(l, ih, vm);
            let ih_m = tp2.mp(l, ih_f, m_lt_sb);
            let m_lt_b = mk_nat_lt(tp2.arena_mut(), vm, vb);
            let m_eq_b = tp2.arena_mut().mk_eq_typed(nat2, vm, vb);
            let b_l = {
                let am = tp2.assume(m_lt_b);
                let ltu_b = tp2.inst_term(ltu_2, vec![(0, nat2, vm), (1, nat2, vb)]);
                let sm_le_b = tp2.eq_mp(ltu_b, am);
                let lsi_b = tp2.inst_term(lsi_2, vec![(0, nat2, sm), (1, nat2, vb)]);
                let sm_lt_sb = tp2.eq_mp_rev(lsi_b, sm_le_b);
                let rsb = tp2.refl(sb);
                let rw2 = tp2.app2_eq(lt_c2, asm, rsb);
                let a_lt_sb = tp2.eq_mp_rev(rw2, sm_lt_sb);
                let r = tp2.or_intro_l(l, a_lt_sb, eq_sb);
                tp2.disch(l, m_lt_b, r)
            };
            let b_r = {
                let am = tp2.assume(m_eq_b);
                let sm_eq_sb = tp2.app_eq(suc_c2, am);
                let a_eq_sb = tp2.trans(asm, sm_eq_sb);
                let r = tp2.or_intro_r(l, lt_sb, a_eq_sb);
                tp2.disch(l, m_eq_b, r)
            };
            let g = tp2.or_elim(l, ih_m, b_l, b_r);
            let d = tp2.disch(l, a_eq_sm, g);
            tp2.forall_intro(l, 2, nat2, d)
        };
        let nc_i = tp2.inst_term(nc2, vec![(0, nat2, va), (1, b_ty, or_g)]);
        let done = tp2.mp_many(l, nc_i, &[br0, brs]);
        let d_h = tp2.disch(l, h, done);
        let all_a = tp2.forall_intro(l, 0, nat2, d_h);
        let b_sb = tp2.beta(pred_b, sb);
        let psb = tp2.eq_mp_rev(b_sb, all_a);
        let d_pb = tp2.disch(l, pb_app, psb);
        tp2.forall_intro(l, 1, nat2, d_pb)
    };
    let all_b = checker_forge::proof_helpers::nat_induction_step(&mut tp2, nl, pred_b, p_zero, p_step);
    let pb_fin = tp2.forall_elim(l, all_b, vb);
    let _ = tp2.forall_elim(l, pb_fin, va);
    admit_tp(core, &tp2, "e2e_nat_lt_suc_or_eq")
}

/// Admits `⊢ x <= y ==> a + x <= a + y` in `0x07`.
fn admit_nat_le_add_l(core: &mut Core, bundle: &CheckerForgeBundle) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let va = a.mk_fvar(0, nat);
    let vx = a.mk_fvar(1, nat);
    let vy = a.mk_fvar(2, nat);
    let nz = mk_nat_zero(&mut a);
    let h = mk_nat_le(&mut a, vx, vy);
    let ax0 = mk_nat_add(&mut a, va, vx);
    let ay0 = mk_nat_add(&mut a, va, vy);
    let g0 = mk_nat_le(&mut a, ax0, ay0);
    let imp0 = mk_c_imp(&mut a, h, g0);
    let pred = mk_lam(&mut a, 0, nat, imp0);

    let mut tp = TheoryProof::new(&mut a);
    let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
    let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
    let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
    let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);

    let p0 = {
        let ah = tp.assume(h);
        let s1 = tp.inst_term(az, vec![(0, nat, vx)]);
        let s2 = tp.inst_term(az, vec![(0, nat, vy)]);
        let rw = tp.app2_eq(le_c, s1, s2);
        let g = tp.eq_mp_rev(rw, ah);
        let d = tp.disch(l, h, g);
        let bz = tp.beta(pred, nz);
        tp.eq_mp_rev(bz, d)
    };
    let ps = {
        let pa = tp.arena_mut().mk_app(pred, va);
        let apa = tp.assume(pa);
        let ah = tp.assume(h);
        let bva = tp.beta(pred, va);
        let p_imp = tp.eq_mp(bva, apa);
        let ih = tp.mp(l, p_imp, ah);
        let ax = mk_nat_add(tp.arena_mut(), va, vx);
        let ay = mk_nat_add(tp.arena_mut(), va, vy);
        let lsi_i = tp.inst_term(lsi, vec![(0, nat, ax), (1, nat, ay)]);
        let ax_lt_say = tp.eq_mp_rev(lsi_i, ih);
        let say = mk_nat_suc(tp.arena_mut(), ay);
        let ltu_i = tp.inst_term(ltu, vec![(0, nat, ax), (1, nat, say)]);
        let sax_le_say = tp.eq_mp(ltu_i, ax_lt_say);
        let s1 = tp.inst_term(as_r, vec![(0, nat, va), (1, nat, vx)]);
        let s2 = tp.inst_term(as_r, vec![(0, nat, va), (1, nat, vy)]);
        let rw = tp.app2_eq(le_c, s1, s2);
        let g = tp.eq_mp_rev(rw, sax_le_say);
        let d = tp.disch(l, h, g);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let bsa = tp.beta(pred, sa);
        let psa = tp.eq_mp_rev(bsa, d);
        let dp = tp.disch(l, pa, psa);
        tp.forall_intro(l, 0, nat, dp)
    };
    let all_a = checker_forge::proof_helpers::nat_induction_step(&mut tp, nl, pred, p0, ps);
    let _ = tp.forall_elim(l, all_a, va);
    admit_tp(core, &tp, "e2e_nat_le_add_l")
}

/// Admits `⊢ a <= b ==> a + (b - a) = b` in `0x07`.
fn admit_nat_add_sub_of_le(core: &mut Core, bundle: &CheckerForgeBundle) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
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
    let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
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
    let all_a = checker_forge::proof_helpers::nat_induction_step(&mut tp, nl, pred, p_zero, p_step);
    let pa = tp.forall_elim(l, all_a, va);
    let _ = tp.forall_elim(l, pa, vb);
    admit_tp(core, &tp, "e2e_nat_add_sub_of_le")
}

/// Admits `⊢ j < a + k ==> a <= j ==> j - a < k` in `0x07`.
fn admit_nat_sub_lt_of_lt_add(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    add_sub_h: Hash,
    le_add_h: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let mut a2 = TheoryArena::new();
    register_cf_vm_sigs(&mut a2);
    let nat2 = ty_nat(&mut a2);
    let vj2 = a2.mk_fvar(0, nat2);
    let va2 = a2.mk_fvar(1, nat2);
    let vk2 = a2.mk_fvar(2, nat2);
    let ak = mk_nat_add(&mut a2, va2, vk2);
    let h_lt = mk_nat_lt(&mut a2, vj2, ak);
    let a_le_j = mk_nat_le(&mut a2, va2, vj2);
    let jma2 = mk_nat_sub(&mut a2, vj2, va2);
    let goal2 = mk_nat_lt(&mut a2, jma2, vk2);

    let mut tp2 = TheoryProof::new(&mut a2);
    let add_sub2 = ref_core(core, &mut tp2, add_sub_h)?;
    let lol2 = ref_core(core, &mut tp2, prov.nat_le_or_lt)?;
    let lt_le2 = ref_core(core, &mut tp2, prov.nat_lt_le_trans)?;
    let lt_ne2 = ref_core(core, &mut tp2, prov.nat_lt_not_eq)?;
    let le_add2 = ref_core(core, &mut tp2, le_add_h)?;
    let le_c2 = tp2.arena_mut().mk_const0(C_NAT_LE);

    let a_hlt = tp2.assume(h_lt);
    let al = tp2.assume(a_le_j);
    let as_i = tp2.inst_term(add_sub2, vec![(0, nat2, va2), (1, nat2, vj2)]);
    let eq_j = tp2.mp(l, as_i, al);
    let c_ge = mk_nat_le(tp2.arena_mut(), vk2, jma2);
    let or_k = tp2.inst_term(lol2, vec![(0, nat2, vk2), (1, nat2, jma2)]);
    let b_ge = {
        let age = tp2.assume(c_ge);
        let la_i = tp2.inst_term(le_add2, vec![(0, nat2, va2), (1, nat2, vk2), (2, nat2, jma2)]);
        let ak_le = tp2.mp(l, la_i, age);
        let rak = tp2.refl(ak);
        let rw = tp2.app2_eq(le_c2, rak, eq_j);
        let ak_le_j = tp2.eq_mp(rw, ak_le);
        let ltl_i = tp2.inst_term(lt_le2, vec![(0, nat2, vj2), (1, nat2, ak), (2, nat2, vj2)]);
        let j_lt_j = tp2.mp_many(l, ltl_i, &[a_hlt, ak_le_j]);
        let lne_i = tp2.inst_term(lt_ne2, vec![(0, nat2, vj2), (1, nat2, vj2)]);
        let ne_j = tp2.mp(l, lne_i, j_lt_j);
        let rj = tp2.refl(vj2);
        let fls = tp2.not_elim(l, ne_j, rj);
        let g = tp2.false_elim(l, fls, goal2);
        tp2.disch(l, c_ge, g)
    };
    let b_lt = {
        let ag = tp2.assume(goal2);
        tp2.disch(l, goal2, ag)
    };
    let done = tp2.or_elim(l, or_k, b_ge, b_lt);
    let _ = tp2.disch_many(l, &[h_lt, a_le_j], done);
    admit_tp(core, &tp2, "e2e_nat_sub_lt_of_lt_add")
}

/// Admits `⊢ C_MEM_LOAD64 mem ea < C_POW2_64` in `0x07` from `mem_load32_lt_p32`.
fn admit_mem_load64_lt_p64(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    add_sub_h: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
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
    let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
    let lta_r = ref_core(core, &mut tp, bundle.hoare.nat_lt_add_r)?;
    let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
    let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
    let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
    let add_sub = ref_core(core, &mut tp, add_sub_h)?;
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
    admit_tp(core, &tp, "e2e_mem_load64_lt_p64")
}

/// Proves `⊢ ∀k. k < num(cases.len()) ==> pred k` from `cases[m] : ⊢ pred (num m)`.
fn prove_forall_lt_from_cases(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    lt_suc_or_eq_h: Hash,
    pred: TermId,
    cases: &[Step],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let nlt0 = ref_core(core, tp, prov.nat_not_lt_zero)?;
    let lt_suc_or_eq = ref_core(core, tp, lt_suc_or_eq_h)?;

    let vk = tp.arena_mut().mk_fvar(95, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let mut cur = {
        let h0 = mk_nat_lt(tp.arena_mut(), vk, nz);
        let a0 = tp.assume(h0);
        let nlt_i = tp.inst_term(nlt0, vec![(0, nat, vk)]);
        let fls = tp.not_elim(l, nlt_i, a0);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let g = tp.false_elim(l, fls, pk);
        let d = tp.disch(l, h0, g);
        tp.forall_intro(l, 95, nat, d)
    };

    for (m, &case_m) in cases.iter().enumerate() {
        let m_tm = mk_cf_num(tp.arena_mut(), m as u64);
        let m1_tm = mk_cf_num(tp.arena_mut(), (m + 1) as u64);
        let suc_eq = prove_cf_suc(tp, prov, num, m as u64);
        let h_lt = mk_nat_lt(tp.arena_mut(), vk, m1_tm);
        let a_lt = tp.assume(h_lt);
        let rk = tp.refl(vk);
        let rw = tp.app2_eq(lt_c, rk, suc_eq);
        let k_lt_sm = tp.eq_mp_rev(rw, a_lt);
        let lso_i = tp.inst_term(lt_suc_or_eq, vec![(0, nat, vk), (1, nat, m_tm)]);
        let or_th = tp.mp(l, lso_i, k_lt_sm);
        let k_lt_m = mk_nat_lt(tp.arena_mut(), vk, m_tm);
        let k_eq_m = tp.arena_mut().mk_eq_typed(nat, vk, m_tm);
        let br_l = {
            let al = tp.assume(k_lt_m);
            let fe = tp.forall_elim(l, cur, vk);
            let pm = tp.mp(l, fe, al);
            tp.disch(l, k_lt_m, pm)
        };
        let br_r = {
            let ar = tp.assume(k_eq_m);
            let rw_p = tp.app_eq(pred, ar);
            let pk = tp.eq_mp_rev(rw_p, case_m);
            tp.disch(l, k_eq_m, pk)
        };
        let pk = tp.or_elim(l, or_th, br_l, br_r);
        let d = tp.disch(l, h_lt, pk);
        cur = tp.forall_intro(l, 95, nat, d);
    }
    Ok(cur)
}

/// Evaluates `C_NAT_OF_BV64 (C_BV64_OF_NAT (num val)) = num val` for any `val: u64`.
fn prove_bv64_of_num_id(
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

    let v_lt_p64 = if val < p63 {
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
        tp.eq_mp_rev(rw, lt_sum)
    } else {
        let rem = val - p63;
        let rem_lt = prove_cf_lt(tp, prov, num, rem, p63)?;
        let sum_eq = checker_forge::prove_cf_add(tp, prov, num, rem, p63);
        let ltar = ref_core(core, tp, bundle.hoare.nat_lt_add_r)?;
        let rem_tm = mk_cf_num(tp.arena_mut(), rem);
        let ltar_i = tp.inst_term(ltar, vec![(0, nat, rem_tm), (1, nat, p63_tm), (2, nat, p63_tm)]);
        let lt_sum = tp.mp(l, ltar_i, rem_lt);
        let rp63_2 = tp.refl(p63_2);
        let rw1 = tp.app2_eq(lt_c, sum_eq, rp63_2);
        let lt_v = tp.eq_mp(rw1, lt_sum);
        let rw2 = tp.app2_eq(lt_c, rv, p64_sum);
        tp.eq_mp_rev(rw2, lt_v)
    };
    let rep_lt = ref_core(core, tp, bundle.vm.bv64_rep_of_nat_lt)?;
    let rep_i = tp.inst_term(rep_lt, vec![(0, nat, v_tm)]);
    Ok(tp.mp(l, rep_i, v_lt_p64))
}

// ============================================================================
// Part 1: Pure `0x07` Proof of `⊢ C_PROV_HOLW (prefix68 ++ (cl_src_lit ++ cl_src_lit))`
// ============================================================================

fn admit_prov_holw_ctx0_refl_pkg(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    expected_pkg: &[u8],
    canon_cl_src: &[u8],
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    let swf_unf = admit_unfold_kernel_const(
        core,
        C_SIG_WF,
        |a| vec![ty_sig(a)],
        register_cf_vm_sigs,
        "e2e_sig_wf_unf",
    )?;
    let pwf_unf = admit_unfold_kernel_const(
        core,
        C_PKG_WF,
        |a| {
            let htm = ty_htm(a);
            vec![ty_sig(a), ty_list(a, htm), htm]
        },
        register_cf_vm_sigs,
        "e2e_pkg_wf_unf",
    )?;
    let tyr_unf = admit_unfold_kernel_const(
        core,
        C_TY_IN_RANGE,
        |a| vec![ty_hty(a)],
        register_cf_vm_sigs,
        "e2e_ty_in_range_unf",
    )?;
    let tmr_unf = admit_unfold_kernel_const(
        core,
        C_TM_IN_RANGE,
        |a| vec![ty_htm(a)],
        register_cf_vm_sigs,
        "e2e_tm_in_range_unf",
    )?;
    let ht_unf = admit_unfold_kernel_const(
        core,
        C_TM_HAS_TY,
        |a| {
            let hty = ty_hty(a);
            vec![ty_sig(a), ty_list(a, hty), ty_htm(a), hty]
        },
        register_cf_vm_sigs,
        "e2e_tm_has_ty_unf",
    )?;
    let enc_pkg_unf = admit_unfold_kernel_const(
        core,
        C_ENCODE_PKG,
        |a| {
            let htm = ty_htm(a);
            vec![ty_sig(a), ty_list(a, htm), htm]
        },
        register_cf_vm_sigs,
        "e2e_encode_pkg_unf",
    )?;

    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let hty = ty_hty(&mut a);
    let lhty = ty_list(&mut a, hty);
    let htm = ty_htm(&mut a);
    let lhtm = ty_list(&mut a, htm);
    let sig = ty_sig(&mut a);
    let tyc_e = ty_pair(&mut a, nat, nat);
    let ltyc = ty_list(&mut a, tyc_e);
    let ar_ty = ty_pair(&mut a, nat, hty);
    let const_e = ty_pair(&mut a, nat, ar_ty);
    let lconst = ty_list(&mut a, const_e);

    let nz = mk_nat_zero(&mut a);
    let n1 = mk_nat_lit(&mut a, 1);
    let n2 = mk_nat_lit(&mut a, 2);
    let n64 = a.mk_const0(C_N64);
    let p16 = a.mk_const0(C_POW2_16);
    let p32 = a.mk_const0(C_POW2_32);
    let hbool = a.mk_const0(C_HTY_BOOL);
    let hfun = a.mk_const0(C_HTY_FUN);
    let heq = a.mk_const0(C_HTM_EQ);
    let c_tywf = a.mk_const0(C_TY_WF);
    let c_tyr = a.mk_const0(C_TY_IN_RANGE);
    let c_tr = a.mk_const0(C_TM_IN_RANGE);
    let c_has_ty = a.mk_const0(C_TM_HAS_TY);
    let c_tsl = a.mk_const0(C_TY_SUBST_LIST);
    let nil_tyc = mk_nil(&mut a, tyc_e);
    let nil_const = mk_nil(&mut a, const_e);
    let nil_ty = mk_nil(&mut a, hty);
    let nil_tm = mk_nil(&mut a, htm);
    let sig0 = mk_pair(&mut a, ltyc, lconst, nil_tyc, nil_const);
    let x0 = mk_htm_fvar(&mut a, nz, hbool);
    let cl_src = mk_app3(&mut a, heq, hbool, x0, x0);
    let cl_dst = mk_app3(&mut a, heq, hbool, cl_src, cl_src);
    let ctx1 = mk_cons(&mut a, htm, cl_src, nil_tm);

    let mut tp = TheoryProof::new(&mut a);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
    let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
    let an_r = ref_core(core, &mut tp, prov.list_all_nil)?;
    let ac_r = ref_core(core, &mut tp, prov.list_all_cons)?;
    let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
    let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
    let (hb_dh, hb_dc, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
    let hb_def = tp.ref_thm_concl(hb_dh, hb_dc);
    let (hf_dh, hf_dc, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
    let hfun_def = tp.ref_thm_concl(hf_dh, hf_dc);
    let (heq_dh, heq_dc, _) = lookup_const_def_thm(core, C_HTM_EQ, tp.arena_mut())?;
    let heq_def = tp.ref_thm_concl(heq_dh, heq_dc);
    let (sasc_dh, sasc_dc, _) = lookup_const_def_thm(core, C_LIST_STRICT_ASC, tp.arena_mut())?;
    let sasc_r = tp.ref_thm_concl(sasc_dh, sasc_dc);
    let (sub_dh, sub_dc, _) = lookup_const_def_thm(core, C_LIST_SUBSET, tp.arena_mut())?;
    let sub_r = tp.ref_thm_concl(sub_dh, sub_dc);
    let (sext_dh, sext_dc, _) = lookup_const_def_thm(core, C_SIG_EXTENDS, tp.arena_mut())?;
    let sext_r = tp.ref_thm_concl(sext_dh, sext_dc);
    let (tywf_dh, tywf_dc, _) = lookup_const_def_thm(core, C_TY_WF, tp.arena_mut())?;
    let tywf_r = tp.ref_thm_concl(tywf_dh, tywf_dc);
    let (sca_dh, sca_dc, _) = lookup_const_def_thm(core, C_SIG_CTOR_ARITY, tp.arena_mut())?;
    let sca_r = tp.ref_thm_concl(sca_dh, sca_dc);
    let (scs_dh, scs_dc, _) = lookup_const_def_thm(core, C_SIG_CONST_SIG, tp.arena_mut())?;
    let scs_r = tp.ref_thm_concl(scs_dh, scs_dc);
    let (tsl_dh, tsl_dc, _) = lookup_const_def_thm(core, C_TY_SUBST_LIST, tp.arena_mut())?;
    let tsl_r = tp.ref_thm_concl(tsl_dh, tsl_dc);
    let (map_dh, map_dc, _) =
        lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_LIST_MAP, tp.arena_mut())?;
    let map_r = tp.ref_thm_concl(map_dh, map_dc);
    let hty_rv_r = ref_core(core, &mut tp, prov.hty_rec_var)?;
    let hty_ra_r = ref_core(core, &mut tp, prov.hty_rec_app)?;
    let htm_rf_r = ref_core(core, &mut tp, prov.htm_rec_fvar)?;
    let htm_rc_r = ref_core(core, &mut tp, prov.htm_rec_const)?;
    let htm_ra_r = ref_core(core, &mut tp, prov.htm_rec_app)?;

    let p16_eq = ref_core(core, &mut tp, num.pow2_16_eq_num)?;
    let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
    let prove_u_lt_pow =
        |tp: &mut TheoryProof<'_>, k: u32, p_eq: Step, p_val: u64| -> Result<Step, String> {
            let ku = prove_cf_unary_eq_num(tp, prov, num, k);
            let lt_n = prove_cf_lt(tp, prov, num, u64::from(k), p_val)?;
            let rw = tp.app2_eq(lt_c, ku, p_eq);
            Ok(tp.eq_mp_rev(rw, lt_n))
        };
    let z_lt_p16 = prove_u_lt_pow(&mut tp, 0, p16_eq, 65_536)?;
    let n1_lt_p16 = prove_u_lt_pow(&mut tp, 1, p16_eq, 65_536)?;
    let z_lt_p32 = prove_u_lt_pow(&mut tp, 0, p32_eq, 1u64 << 32)?;
    let n1_lt_p32 = prove_u_lt_pow(&mut tp, 1, p32_eq, 1u64 << 32)?;

    let prove_map_nil =
        |tp: &mut TheoryProof<'_>, ta: TypeId, tb: TypeId, f: TermId| -> Result<Step, String> {
            let nil_a = mk_nil(tp.arena_mut(), ta);
            let lb = ty_list(tp.arena_mut(), tb);
            let mt = tp.inst_type(map_r, vec![(0, ta), (1, tb)]);
            let u = tp.unfold_const_app(mt, &[f, nil_a]);
            let (_, _, rhs) = dest_eq_res(tp, u.concl, "map_nil")?;
            let (f1, _) = dest_app_res(tp, rhs, "map_nil f1")?;
            let (f2, step_fn) = dest_app_res(tp, f1, "map_nil step")?;
            let (_, base_tm) = dest_app_res(tp, f2, "map_nil base")?;
            let fnil = list_fold_nil_step(tp, nl, ta, lb, base_tm, step_fn);
            Ok(tp.trans(u, fnil))
        };
    let prove_sasc_nil =
        |tp: &mut TheoryProof<'_>, ty_e: TypeId, key: TermId| -> Result<Step, String> {
            let hd_ty = ty_pair(tp.arena_mut(), b, nat);
            let acc_ty = ty_pair(tp.arena_mut(), b, hd_ty);
            let sasc_e = tp.inst_type(sasc_r, vec![(0, ty_e)]);
            let nil_e = mk_nil(tp.arena_mut(), ty_e);
            let u = tp.unfold_const_app(sasc_e, &[key, nil_e]);
            let (_, _, rhs) = dest_eq_res(tp, u.concl, "sasc_nil")?;
            let (_, fold_tm) = dest_app_res(tp, rhs, "sasc_nil fold")?;
            let (f1, _) = dest_app_res(tp, fold_tm, "sasc_nil f1")?;
            let (f2, step_fn) = dest_app_res(tp, f1, "sasc_nil step")?;
            let (_, base_tm) = dest_app_res(tp, f2, "sasc_nil base")?;
            let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, hd_ty]);
            let fnil = list_fold_nil_step(tp, nl, ty_e, acc_ty, base_tm, step_fn);
            let (_, hd_val) = dest_app_res(tp, base_tm, "sasc_nil hd_val")?;
            let ct = mk_c_true(tp.arena_mut());
            let fp = tp.fst_pair_step(l, b, hd_ty, ct, hd_val);
            let af = tp.app_eq(fst_c, fnil);
            let eq_t = tp.trans_chain(&[u, af, fp]);
            let tr = tp.truth(l);
            Ok(tp.eq_mp_rev(eq_t, tr))
        };

    // 1. `sig_wf sig0` and `sig_extends sig0 sig0`
    let fst_sig0 = tp.fst_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
    let snd_sig0 = tp.snd_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
    let swf_sig0 = {
        let u_r = ref_core(core, &mut tp, swf_unf)?;
        let u = tp.inst_term(u_r, vec![(0, sig, sig0)]);
        // Extract exact `tyc_key`, `const_key`, `tyc_ok`, `const_ok` directly from `u`'s RHS
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "swf rhs")?;
        let (_, r1) = dest_app_res(&tp, u_rhs, "swf r1")?;
        let (_, r2) = dest_app_res(&tp, r1, "swf r2")?;
        let (p3, r3) = dest_app_res(&tp, r2, "swf r3")?;
        let (_, sa_t_tm) = dest_app_res(&tp, p3, "swf sat")?;
        let (p4, r4) = dest_app_res(&tp, r3, "swf r4")?;
        let (_, sa_k_tm) = dest_app_res(&tp, p4, "swf sak")?;
        let (p5, all_k_tm) = dest_app_res(&tp, r4, "swf allk")?;
        let (_, all_t_tm) = dest_app_res(&tp, p5, "swf allt")?;
        let (sa_t_f, _) = dest_app_res(&tp, sa_t_tm, "swf sat f")?;
        let (_, tyc_key) = dest_app_res(&tp, sa_t_f, "swf tyc_key")?;
        let (sa_k_f, _) = dest_app_res(&tp, sa_k_tm, "swf sak f")?;
        let (_, const_key) = dest_app_res(&tp, sa_k_f, "swf const_key")?;
        let (all_t_f, _) = dest_app_res(&tp, all_t_tm, "swf allt f")?;
        let (_, tyc_ok) = dest_app_res(&tp, all_t_f, "swf tyc_ok")?;
        let (all_k_f, _) = dest_app_res(&tp, all_k_tm, "swf allk f")?;
        let (_, const_ok) = dest_app_res(&tp, all_k_f, "swf const_ok")?;
        let _ = (n2, n64, C_TY_MAX_VAR_LT);
        let len_t = {
            let l_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tyc_e]);
            let s1 = tp.app_eq(l_c, fst_sig0);
            let s2 = tp.inst_type(ln_r, vec![(0, tyc_e)]);
            let s12 = tp.trans(s1, s2);
            let rp = tp.refl(p32);
            let rw = tp.app2_eq(lt_c, s12, rp);
            tp.eq_mp_rev(rw, z_lt_p32)
        };
        let len_k = {
            let l_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![const_e]);
            let s1 = tp.app_eq(l_c, snd_sig0);
            let s2 = tp.inst_type(ln_r, vec![(0, const_e)]);
            let s12 = tp.trans(s1, s2);
            let rp = tp.refl(p32);
            let rw = tp.app2_eq(lt_c, s12, rp);
            tp.eq_mp_rev(rw, z_lt_p32)
        };
        let sa_t = {
            let c = tp.arena_mut().mk_const(C_LIST_STRICT_ASC, vec![tyc_e]);
            let rk = tp.refl(tyc_key);
            let rw = tp.app2_eq(c, rk, fst_sig0);
            let sn = prove_sasc_nil(&mut tp, tyc_e, tyc_key)?;
            tp.eq_mp_rev(rw, sn)
        };
        let sa_k = {
            let c = tp.arena_mut().mk_const(C_LIST_STRICT_ASC, vec![const_e]);
            let rk = tp.refl(const_key);
            let rw = tp.app2_eq(c, rk, snd_sig0);
            let sn = prove_sasc_nil(&mut tp, const_e, const_key)?;
            tp.eq_mp_rev(rw, sn)
        };
        let all_t = {
            let c = tp.arena_mut().mk_const(C_LIST_ALL, vec![tyc_e]);
            let rk = tp.refl(tyc_ok);
            let s1 = tp.app2_eq(c, rk, fst_sig0);
            let an_e = tp.inst_type(an_r, vec![(0, tyc_e)]);
            let pty = tp.arena_mut().ty_fun(tyc_e, b);
            let s2 = tp.inst_term(an_e, vec![(0, pty, tyc_ok)]);
            let s12 = tp.trans(s1, s2);
            let tr = tp.truth(l);
            tp.eq_mp_rev(s12, tr)
        };
        let all_k = {
            let c = tp.arena_mut().mk_const(C_LIST_ALL, vec![const_e]);
            let rk = tp.refl(const_ok);
            let s1 = tp.app2_eq(c, rk, snd_sig0);
            let an_e = tp.inst_type(an_r, vec![(0, const_e)]);
            let pty = tp.arena_mut().ty_fun(const_e, b);
            let s2 = tp.inst_term(an_e, vec![(0, pty, const_ok)]);
            let s12 = tp.trans(s1, s2);
            let tr = tp.truth(l);
            tp.eq_mp_rev(s12, tr)
        };
        let c56 = tp.conj(l, all_t, all_k);
        let c46 = tp.conj(l, sa_k, c56);
        let c36 = tp.conj(l, sa_t, c46);
        let c26 = tp.conj(l, len_k, c36);
        let all = tp.conj(l, len_t, c26);
        tp.eq_mp_rev(u, all)
    };
    let prove_sub_nil = |tp: &mut TheoryProof<'_>, ty_e: TypeId| -> Result<Step, String> {
        let nil_e = mk_nil(tp.arena_mut(), ty_e);
        let sub_e = tp.inst_type(sub_r, vec![(0, ty_e)]);
        let u = tp.unfold_const_app(sub_e, &[nil_e, nil_e]);
        let (_, _, rhs) = dest_eq_res(tp, u.concl, "sub_nil")?;
        let (f1, _) = dest_app_res(tp, rhs, "sub_nil f1")?;
        let (_, pred_m) = dest_app_res(tp, f1, "sub_nil pred")?;
        let an_e = tp.inst_type(an_r, vec![(0, ty_e)]);
        let pty = tp.arena_mut().ty_fun(ty_e, b);
        let s2 = tp.inst_term(an_e, vec![(0, pty, pred_m)]);
        let s12 = tp.trans(u, s2);
        let tr = tp.truth(l);
        Ok(tp.eq_mp_rev(s12, tr))
    };
    let sig_ext_00 = {
        let u = tp.unfold_const_app(sext_r, &[sig0, sig0]);
        let st = {
            let c = tp.arena_mut().mk_const(C_LIST_SUBSET, vec![tyc_e]);
            let rw = tp.app2_eq(c, fst_sig0, fst_sig0);
            let sn = prove_sub_nil(&mut tp, tyc_e)?;
            tp.eq_mp_rev(rw, sn)
        };
        let sk = {
            let c = tp.arena_mut().mk_const(C_LIST_SUBSET, vec![const_e]);
            let rw = tp.app2_eq(c, snd_sig0, snd_sig0);
            let sn = prove_sub_nil(&mut tp, const_e)?;
            tp.eq_mp_rev(rw, sn)
        };
        let st_sk = tp.conj(l, st, sk);
        let both = tp.conj(l, swf_sig0, st_sk);
        tp.eq_mp_rev(u, both)
    };

    // 2. `ty_in_range HTY_BOOL`, `tm_in_range cl_src`, `tm_in_range cl_dst`, `pkg_wf sig0 ctx1 cl_dst`
    let ty_rng_bool = {
        let u_r = ref_core(core, &mut tp, tyr_unf)?;
        let u = tp.inst_term(u_r, vec![(0, hty, hbool)]);
        let (_, _, rhs) = dest_eq_res(&tp, u.concl, "ty_rng_bool")?;
        let (f1, _) = dest_app_res(&tp, rhs, "ty_rng_bool f1")?;
        let (f2, fa) = dest_app_res(&tp, f1, "ty_rng_bool fa")?;
        let (_, fv) = dest_app_res(&tp, f2, "ty_rng_bool fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, b);
        let lb = ty_list(tp.arena_mut(), b);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lb, b);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let rec_fn = {
            let c = tp.arena_mut().mk_const(C_HTY_REC, vec![b]);
            mk_app2(tp.arena_mut(), c, fv, fa)
        };
        let hty_ra_b = tp.inst_type(hty_ra_r, vec![(0, b)]);
        let ra = tp.inst_term(
            hty_ra_b,
            vec![(0, fv_ty, fv), (1, fa_ty, fa), (2, nat, nz), (3, lhty, nil_ty)],
        );
        let m0 = prove_map_nil(&mut tp, hty, b, rec_fn)?;
        let id_b = {
            let v = tp.arena_mut().mk_fvar(5, b);
            mk_lam(tp.arena_mut(), 5, b, v)
        };
        let len_lt = {
            let s1 = tp.inst_type(ln_r, vec![(0, hty)]);
            let rp = tp.refl(p16);
            let rw = tp.app2_eq(lt_c, s1, rp);
            tp.eq_mp_rev(rw, z_lt_p16)
        };
        let all_nil_b = {
            let c = tp.arena_mut().mk_const(C_LIST_ALL, vec![b]);
            let ri = tp.refl(id_b);
            let s1 = tp.app2_eq(c, ri, m0);
            let an_b = tp.inst_type(an_r, vec![(0, b)]);
            let pty = tp.arena_mut().ty_fun(b, b);
            let s2 = tp.inst_term(an_b, vec![(0, pty, id_b)]);
            let s12 = tp.trans(s1, s2);
            let tr = tp.truth(l);
            tp.eq_mp_rev(s12, tr)
        };
        let map_nil = mk_list_map(tp.arena_mut(), hty, b, rec_fn, nil_ty);
        let b_fa = tp.beta_n(fa, &[nz, nil_ty, map_nil]);
        let r_hb = tp.app_eq(rec_fn, hb_def);
        let body_eq = tp.trans_chain(&[u, r_hb, ra, b_fa]);
        let c23 = tp.conj(l, len_lt, all_nil_b);
        let all = tp.conj(l, z_lt_p32, c23);
        tp.eq_mp_rev(body_eq, all)
    };
    let (tm_rng_cl_src, tm_rng_cl_dst) = {
        let u_r = ref_core(core, &mut tp, tmr_unf)?;
        let u0 = tp.inst_term(u_r, vec![(0, htm, x0)]);
        let (_, _, rhs0) = dest_eq_res(&tp, u0.concl, "tm_rng")?;
        let (rec_fn, _) = dest_app_res(&tp, rhs0, "tm_rng rec")?;
        let (f4, fl) = dest_app_res(&tp, rec_fn, "tm_rng fl")?;
        let (f3, fa) = dest_app_res(&tp, f4, "tm_rng fa")?;
        let (f2, fc) = dest_app_res(&tp, f3, "tm_rng fc")?;
        let (f1, ff) = dest_app_res(&tp, f2, "tm_rng ff")?;
        let (_, fb) = dest_app_res(&tp, f1, "tm_rng fb")?;
        let fb_ty = {
            let t = tp.arena_mut().ty_fun(hty, b);
            tp.arena_mut().ty_fun(nat, t)
        };
        let fc_ty = {
            let t = tp.arena_mut().ty_fun(lhty, b);
            tp.arena_mut().ty_fun(nat, t)
        };
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(b, b);
            let t2 = tp.arena_mut().ty_fun(b, t1);
            let t3 = tp.arena_mut().ty_fun(htm, t2);
            tp.arena_mut().ty_fun(htm, t3)
        };
        let fl_ty = {
            let t1 = tp.arena_mut().ty_fun(b, b);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(hty, t2)
        };
        let rf_ty = tp.inst_type(htm_rf_r, vec![(0, b)]);
        let rf_b = tp.inst_term(
            rf_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (8, nat, nz),
                (9, hty, hbool),
            ],
        );
        let tr_x0 = {
            let bf = tp.beta_n(ff, &[nz, hbool]);
            let eq = tp.trans_chain(&[u0, rf_b, bf]);
            let cj = tp.conj(l, z_lt_p32, ty_rng_bool);
            tp.eq_mp_rev(eq, cj)
        };
        let l_hb = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let eq_c = mk_htm_const(tp.arena_mut(), nz, l_hb);
        let rc_ty = tp.inst_type(htm_rc_r, vec![(0, b)]);
        let rc_b = tp.inst_term(
            rc_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (8, nat, nz),
                (10, lhty, l_hb),
            ],
        );
        let len_1 = {
            let lc_ty = tp.inst_type(lc_r, vec![(0, hty)]);
            let lc_h = tp.inst_term(lc_ty, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let ln_h = tp.inst_type(ln_r, vec![(0, hty)]);
            let sln = tp.app_eq(suc_c, ln_h);
            tp.trans(lc_h, sln)
        };
        let len_1_lt = {
            let rp = tp.refl(p16);
            let rw = tp.app2_eq(lt_c, len_1, rp);
            tp.eq_mp_rev(rw, n1_lt_p16)
        };
        let all_hb = {
            let ac_h = tp.inst_type(ac_r, vec![(0, hty)]);
            let pty = tp.arena_mut().ty_fun(hty, b);
            let s_ac = tp.inst_term(ac_h, vec![(0, pty, c_tyr), (1, hty, hbool), (2, lhty, nil_ty)]);
            let an_ty = tp.inst_type(an_r, vec![(0, hty)]);
            let an_h = tp.inst_term(an_ty, vec![(0, pty, c_tyr)]);
            let tr = tp.truth(l);
            let all_nil = tp.eq_mp_rev(an_h, tr);
            let cj = tp.conj(l, ty_rng_bool, all_nil);
            tp.eq_mp_rev(s_ac, cj)
        };
        let tr_eqc = {
            let u_c = tp.inst_term(u_r, vec![(0, htm, eq_c)]);
            let bc = tp.beta_n(fc, &[nz, l_hb]);
            let eq = tp.trans_chain(&[u_c, rc_b, bc]);
            let c23 = tp.conj(l, len_1_lt, all_hb);
            let all = tp.conj(l, z_lt_p32, c23);
            tp.eq_mp_rev(eq, all)
        };
        let ra_ty = tp.inst_type(htm_ra_r, vec![(0, b)]);
        let ra_i = tp.inst_term(
            ra_ty,
            vec![
                (0, fb_ty, fb),
                (1, fb_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
            ],
        );
        let mk_tr_app = |tp: &mut TheoryProof<'_>, f: TermId, x: TermId, tf: Step, tx: Step| -> Step {
            let ap = mk_htm_app(tp.arena_mut(), f, x);
            let u_ap = tp.inst_term(u_r, vec![(0, htm, ap)]);
            let ra_s = tp.inst_term(ra_i, vec![(11, htm, f), (12, htm, x)]);
            let rf = tp.arena_mut().mk_app(rec_fn, f);
            let rx = tp.arena_mut().mk_app(rec_fn, x);
            let bf = tp.beta_n(fa, &[f, x, rf, rx]);
            let and_c = tp.arena_mut().mk_const0(holw_sdk::C_AND);
            let uf = tp.inst_term(u_r, vec![(0, htm, f)]);
            let uf_s = tp.sym(uf);
            let ux = tp.inst_term(u_r, vec![(0, htm, x)]);
            let ux_s = tp.sym(ux);
            let aeq = tp.app2_eq(and_c, uf_s, ux_s);
            let eq = tp.trans_chain(&[u_ap, ra_s, bf, aeq]);
            let cj = tp.conj(l, tf, tx);
            tp.eq_mp_rev(eq, cj)
        };
        let eq_x = mk_htm_app(tp.arena_mut(), eq_c, x0);
        let tr_eq_x = mk_tr_app(&mut tp, eq_c, x0, tr_eqc, tr_x0);
        let tr_eq_xx = mk_tr_app(&mut tp, eq_x, x0, tr_eq_x, tr_x0);
        let heq_src = tp.unfold_const_app(heq_def, &[hbool, x0, x0]);
        let rw_src = tp.app_eq(c_tr, heq_src);
        let tr_src = tp.eq_mp_rev(rw_src, tr_eq_xx);

        let eq_s = mk_htm_app(tp.arena_mut(), eq_c, cl_src);
        let tr_eq_s = mk_tr_app(&mut tp, eq_c, cl_src, tr_eqc, tr_src);
        let tr_eq_ss = mk_tr_app(&mut tp, eq_s, cl_src, tr_eq_s, tr_src);
        let heq_dst = tp.unfold_const_app(heq_def, &[hbool, cl_src, cl_src]);
        let rw_dst = tp.app_eq(c_tr, heq_dst);
        let tr_dst = tp.eq_mp_rev(rw_dst, tr_eq_ss);
        (tr_src, tr_dst)
    };
    let pkg_wf_1 = {
        let u_r = ref_core(core, &mut tp, pwf_unf)?;
        let u = tp.inst_term(u_r, vec![(0, sig, sig0), (1, lhtm, ctx1), (2, htm, cl_dst)]);
        let len_ctx1 = {
            let lc_ty = tp.inst_type(lc_r, vec![(0, htm)]);
            let lc_t = tp.inst_term(lc_ty, vec![(0, htm, cl_src), (1, lhtm, nil_tm)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let ln_t = tp.inst_type(ln_r, vec![(0, htm)]);
            let sln = tp.app_eq(suc_c, ln_t);
            let l1 = tp.trans(lc_t, sln);
            let rp = tp.refl(p32);
            let rw = tp.app2_eq(lt_c, l1, rp);
            tp.eq_mp_rev(rw, n1_lt_p32)
        };
        let all_ctx1 = {
            let pty = tp.arena_mut().ty_fun(htm, b);
            let ac_ty = tp.inst_type(ac_r, vec![(0, htm)]);
            let ac_t = tp.inst_term(ac_ty, vec![(0, pty, c_tr), (1, htm, cl_src), (2, lhtm, nil_tm)]);
            let an_ty = tp.inst_type(an_r, vec![(0, htm)]);
            let an_t = tp.inst_term(an_ty, vec![(0, pty, c_tr)]);
            let tr = tp.truth(l);
            let all_nil = tp.eq_mp_rev(an_t, tr);
            let cj = tp.conj(l, tm_rng_cl_src, all_nil);
            tp.eq_mp_rev(ac_t, cj)
        };
        let c34 = tp.conj(l, all_ctx1, tm_rng_cl_dst);
        let c24 = tp.conj(l, len_ctx1, c34);
        let all = tp.conj(l, swf_sig0, c24);
        tp.eq_mp_rev(u, all)
    };

    // 3. `ty_wf sig0 HTY_BOOL`, `tm_has_ty sig0 NIL cl_src HTY_BOOL`, `tm_has_ty sig0 NIL cl_dst HTY_BOOL`
    let ty_wf_bool = {
        let u = tp.unfold_const_app(tywf_r, &[sig0, hbool]);
        let (_, _, rhs) = dest_eq_res(&tp, u.concl, "ty_wf_bool")?;
        let (rec_fn, _) = dest_app_res(&tp, rhs, "ty_wf_bool rec")?;
        let (f1, fa) = dest_app_res(&tp, rec_fn, "ty_wf_bool fa")?;
        let (_, fv) = dest_app_res(&tp, f1, "ty_wf_bool fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, b);
        let lb = ty_list(tp.arena_mut(), b);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lb, b);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let ra_ty = tp.inst_type(hty_ra_r, vec![(0, b)]);
        let ra = tp.inst_term(
            ra_ty,
            vec![(0, fv_ty, fv), (1, fa_ty, fa), (2, nat, nz), (3, lhty, nil_ty)],
        );
        let map_nil = mk_list_map(tp.arena_mut(), hty, b, rec_fn, nil_ty);
        let b_fa = tp.beta_n(fa, &[nz, nil_ty, map_nil]);
        let r_hb = tp.app_eq(rec_fn, hb_def);
        let body_eq = tp.trans_chain(&[u, r_hb, ra, b_fa]);
        let ca_u = tp.unfold_const_app(sca_r, &[sig0, nz]);
        let (_, _, ca_rhs) = dest_eq_res(&tp, ca_u.concl, "ca_u")?;
        let (cf1, ca_else) = dest_app_res(&tp, ca_rhs, "ca else")?;
        let (cf2, ca_then) = dest_app_res(&tp, cf1, "ca then")?;
        let (_, ca_cond) = dest_app_res(&tp, cf2, "ca cond")?;
        let bn_ty = ty_pair(tp.arena_mut(), b, nat);
        let rnz = tp.refl(nz);
        let c_true = cond_if_true(&mut tp, l, bn_ty, ca_cond, ca_then, ca_else, rnz);
        let ca_eq = tp.trans(ca_u, c_true);
        let fst_ca = {
            let fc = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
            let ct = mk_c_true(tp.arena_mut());
            let fp = tp.fst_pair_step(l, b, nat, ct, nz);
            let a_fc = tp.app_eq(fc, ca_eq);
            let tr = tp.truth(l);
            let eq_t = tp.trans(a_fc, fp);
            tp.eq_mp_rev(eq_t, tr)
        };
        let snd_ca = {
            let sc = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
            let ct = mk_c_true(tp.arena_mut());
            let sp = tp.snd_pair_step(l, b, nat, ct, nz);
            let a_sc = tp.app_eq(sc, ca_eq);
            tp.trans(a_sc, sp)
        };
        let ln_h = tp.inst_type(ln_r, vec![(0, hty)]);
        let sc_s = tp.sym(snd_ca);
        let len_eq = tp.trans(ln_h, sc_s);
        let m0 = prove_map_nil(&mut tp, hty, b, rec_fn)?;
        let id_b = {
            let v = tp.arena_mut().mk_fvar(6, b);
            mk_lam(tp.arena_mut(), 6, b, v)
        };
        let all_nil_b = {
            let c = tp.arena_mut().mk_const(C_LIST_ALL, vec![b]);
            let ri = tp.refl(id_b);
            let s1 = tp.app2_eq(c, ri, m0);
            let pty = tp.arena_mut().ty_fun(b, b);
            let an_ty = tp.inst_type(an_r, vec![(0, b)]);
            let s2 = tp.inst_term(an_ty, vec![(0, pty, id_b)]);
            let s12 = tp.trans(s1, s2);
            let tr = tp.truth(l);
            tp.eq_mp_rev(s12, tr)
        };
        let c12 = tp.conj(l, fst_ca, len_eq);
        let all = tp.conj(l, c12, all_nil_b);
        tp.eq_mp_rev(body_eq, all)
    };

    let (ht_cl_src, ht_cl_dst) = {
        let ht_u_r = ref_core(core, &mut tp, ht_unf)?;
        let rel_ty = {
            let t1 = tp.arena_mut().ty_fun(hty, b);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(lhty, t2)
        };
        let vr = tp.arena_mut().mk_fvar(4, rel_ty);
        let cs_u = tp.unfold_const_app(scs_r, &[sig0, nz]);
        let (_, _, cs_rhs) = dest_eq_res(&tp, cs_u.concl, "cs_u")?;
        let (f1, cs_else) = dest_app_res(&tp, cs_rhs, "cs else")?;
        let (f2, cs_then) = dest_app_res(&tp, f1, "cs then")?;
        let (_, cs_cond) = dest_app_res(&tp, f2, "cs cond")?;
        let b_ar_ty = ty_pair(tp.arena_mut(), b, ar_ty);
        let rnz = tp.refl(nz);
        let c_true = cond_if_true(&mut tp, l, b_ar_ty, cs_cond, cs_then, cs_else, rnz);
        let cs_eq = tp.trans(cs_u, c_true);
        let (_, inner_ar_ty) = dest_app_res(&tp, cs_then, "cs inner")?;
        let (p_ar, st_eq_tm) = dest_app_res(&tp, inner_ar_ty, "cs st")?;
        let (_, ar_eq_tm) = dest_app_res(&tp, p_ar, "cs ar")?;
        let ct = mk_c_true(tp.arena_mut());
        let fst_cs = {
            let fc = tp.arena_mut().mk_const(C_FST, vec![b, ar_ty]);
            let fp = tp.fst_pair_step(l, b, ar_ty, ct, inner_ar_ty);
            let a_fc = tp.app_eq(fc, cs_eq);
            let tr = tp.truth(l);
            let eq_t = tp.trans(a_fc, fp);
            tp.eq_mp_rev(eq_t, tr)
        };
        let snd_cs = {
            let sc = tp.arena_mut().mk_const(C_SND, vec![b, ar_ty]);
            let sp = tp.snd_pair_step(l, b, ar_ty, ct, inner_ar_ty);
            let a_sc = tp.app_eq(sc, cs_eq);
            tp.trans(a_sc, sp)
        };
        let ar_eq = {
            let fc = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
            let fp = tp.fst_pair_step(l, nat, hty, ar_eq_tm, st_eq_tm);
            let a_fc = tp.app_eq(fc, snd_cs);
            tp.trans(a_fc, fp)
        };
        let st_eq = {
            let sc = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
            let sp = tp.snd_pair_step(l, nat, hty, ar_eq_tm, st_eq_tm);
            let a_sc = tp.app_eq(sc, snd_cs);
            tp.trans(a_sc, sp)
        };

        let l_hb = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let tsl_full = {
            let n0_r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            let tv0_h = archive_theories::prov_holw_v2::mk_hty_var(tp.arena_mut(), nz);
            let u_tv0 = tp.unfold_const_app(tsl_r, &[l_hb, tv0_h]);
            let (_, _, rhs0) = dest_eq_res(&tp, u_tv0.concl, "tsl")?;
            let (rec_fn, _) = dest_app_res(&tp, rhs0, "tsl rec")?;
            let (rf1, fa) = dest_app_res(&tp, rec_fn, "tsl fa")?;
            let (_, fv) = dest_app_res(&tp, rf1, "tsl fv")?;
            let fv_ty = tp.arena_mut().ty_fun(nat, hty);
            let fa_ty = {
                let t1 = tp.arena_mut().ty_fun(lhty, hty);
                let t2 = tp.arena_mut().ty_fun(lhty, t1);
                tp.arena_mut().ty_fun(nat, t2)
            };
            let rv_ty = tp.inst_type(hty_rv_r, vec![(0, hty)]);
            let rv_h = tp.inst_term(rv_ty, vec![(0, fv_ty, fv), (1, fa_ty, fa), (2, nat, nz)]);
            let b_fv = tp.beta(fv, nz);
            let (_, _, fv_body) = dest_eq_res(&tp, b_fv.concl, "tsl fv")?;
            let (c1, e_br) = dest_app_res(&tp, fv_body, "tsl e")?;
            let (c2, t_br) = dest_app_res(&tp, c1, "tsl t")?;
            let (_, cond_m) = dest_app_res(&tp, c2, "tsl c")?;
            let n0_ty = tp.inst_type(n0_r, vec![(0, hty)]);
            let nth0 = tp.inst_term(n0_ty, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            let fst_nth = {
                let fc = tp.arena_mut().mk_const(C_FST, vec![b, hty]);
                let fp = tp.fst_pair_step(l, b, hty, ct, hbool);
                let a_fc = tp.app_eq(fc, nth0);
                let tr = tp.truth(l);
                let eq_t = tp.trans(a_fc, fp);
                tp.eq_mp_rev(eq_t, tr)
            };
            let c_t = cond_if_true(&mut tp, l, hty, cond_m, t_br, e_br, fst_nth);
            let snd_nth = {
                let sc = tp.arena_mut().mk_const(C_SND, vec![b, hty]);
                let sp = tp.snd_pair_step(l, b, hty, ct, hbool);
                let a_sc = tp.app_eq(sc, nth0);
                tp.trans(a_sc, sp)
            };
            let tsl_tv0 = tp.trans_chain(&[u_tv0, rv_h, b_fv, c_t, snd_nth]);

            let ra_ty = tp.inst_type(hty_ra_r, vec![(0, hty)]);
            let ra_h = tp.inst_term(ra_ty, vec![(0, fv_ty, fv), (1, fa_ty, fa)]);
            let tsl_hb = {
                let u_hb = tp.unfold_const_app(tsl_r, &[l_hb, hbool]);
                let ra0 = tp.inst_term(ra_h, vec![(2, nat, nz), (3, lhty, nil_ty)]);
                let mn = prove_map_nil(&mut tp, hty, hty, rec_fn)?;
                let map_t = mk_list_map(tp.arena_mut(), hty, hty, rec_fn, nil_ty);
                let bfa = tp.beta_n(fa, &[nz, nil_ty, map_t]);
                let app_c = tp
                    .arena_mut()
                    .mk_const0(archive_theories::prov_holw_v2::C_HTY_APP);
                let rnz2 = tp.refl(nz);
                let a_eq = tp.app2_eq(app_c, rnz2, mn);
                let r_hb = tp.app_eq(rec_fn, hb_def);
                let hb_s = tp.sym(hb_def);
                tp.trans_chain(&[u_hb, r_hb, ra0, bfa, a_eq, hb_s])
            };

            let prove_map_cons = |tp: &mut TheoryProof<'_>,
                                  h_el: TermId,
                                  t_el: TermId|
             -> Result<Step, String> {
                let c_tm = mk_cons(tp.arena_mut(), hty, h_el, t_el);
                let m_ty = tp.inst_type(map_r, vec![(0, hty), (1, hty)]);
                let u1 = tp.unfold_const_app(m_ty, &[rec_fn, c_tm]);
                let (_, _, r1) = dest_eq_res(tp, u1.concl, "mc1")?;
                let (f1, _) = dest_app_res(tp, r1, "mc1 f1")?;
                let (f2, sfn) = dest_app_res(tp, f1, "mc1 sfn")?;
                let (_, btm) = dest_app_res(tp, f2, "mc1 btm")?;
                let fc = archive_theories::nat_list::list_fold_cons_step(
                    tp, nl, hty, lhty, btm, sfn, h_el, t_el,
                );
                let fold_t = {
                    let f_c = tp
                        .arena_mut()
                        .mk_const(archive_theories::nat_list::C_LIST_FOLD, vec![hty, lhty]);
                    mk_app3(tp.arena_mut(), f_c, btm, sfn, t_el)
                };
                let b_sfn = tp.beta_n(sfn, &[h_el, fold_t]);
                let u2 = tp.unfold_const_app(m_ty, &[rec_fn, t_el]);
                let cons_h = tp
                    .arena_mut()
                    .mk_const(archive_theories::nat_list::C_CONS, vec![hty]);
                let fh_tm = tp.arena_mut().mk_app(rec_fn, h_el);
                let rfh = tp.refl(fh_tm);
                let u2_s = tp.sym(u2);
                let aeq = tp.app2_eq(cons_h, rfh, u2_s);
                Ok(tp.trans_chain(&[u1, fc, b_sfn, aeq]))
            };
            let tsl_fun = |tp: &mut TheoryProof<'_>,
                           ta: TermId,
                           tb: TermId,
                           eq_a: Step,
                           eq_b: Step|
             -> Result<Step, String> {
                let fab = mk_app2(tp.arena_mut(), hfun, ta, tb);
                let u_f = tp.unfold_const_app(tsl_r, &[l_hb, fab]);
                let hfu = tp.unfold_const_app(hfun_def, &[ta, tb]);
                let args1 = mk_cons(tp.arena_mut(), hty, tb, nil_ty);
                let args2 = mk_cons(tp.arena_mut(), hty, ta, args1);
                let ra1 = tp.inst_term(ra_h, vec![(2, nat, n1), (3, lhty, args2)]);
                let map_t = mk_list_map(tp.arena_mut(), hty, hty, rec_fn, args2);
                let bfa = tp.beta_n(fa, &[n1, args2, map_t]);
                let mc1 = prove_map_cons(tp, ta, args1)?;
                let mc2 = prove_map_cons(tp, tb, nil_ty)?;
                let mn = prove_map_nil(tp, hty, hty, rec_fn)?;
                let cons_h = tp
                    .arena_mut()
                    .mk_const(archive_theories::nat_list::C_CONS, vec![hty]);
                let u_ta0 = tp.unfold_const_app(tsl_r, &[l_hb, ta]);
                let u_ta = tp.sym(u_ta0);
                let u_tb0 = tp.unfold_const_app(tsl_r, &[l_hb, tb]);
                let u_tb = tp.sym(u_tb0);
                let ra_eq = tp.trans(u_ta, eq_a);
                let rb_eq = tp.trans(u_tb, eq_b);
                let c2_eq = tp.app2_eq(cons_h, rb_eq, mn);
                let tail1 = tp.trans(mc2, c2_eq);
                let c1_eq = tp.app2_eq(cons_h, ra_eq, tail1);
                let full_l = tp.trans(mc1, c1_eq);
                let app_c = tp
                    .arena_mut()
                    .mk_const0(archive_theories::prov_holw_v2::C_HTY_APP);
                let rn1 = tp.refl(n1);
                let a_eq = tp.app2_eq(app_c, rn1, full_l);
                let (_, _, ta2) = dest_eq_res(tp, eq_a.concl, "ta2")?;
                let (_, _, tb2) = dest_eq_res(tp, eq_b.concl, "tb2")?;
                let hfu2_raw = tp.unfold_const_app(hfun_def, &[ta2, tb2]);
                let hfu2 = tp.sym(hfu2_raw);
                let r_hf = tp.app_eq(rec_fn, hfu);
                Ok(tp.trans_chain(&[u_f, r_hf, ra1, bfa, a_eq, hfu2]))
            };
            let tsl_f1 = tsl_fun(&mut tp, tv0_h, hbool, tsl_tv0, tsl_hb)?;
            let f1_tm = mk_app2(tp.arena_mut(), hfun, tv0_h, hbool);
            tsl_fun(&mut tp, tv0_h, f1_tm, tsl_tv0, tsl_f1)?
        };

        let eq_c = mk_htm_const(tp.arena_mut(), nz, l_hb);
        let bb = mk_app2(tp.arena_mut(), hfun, hbool, hbool);
        let len_1 = {
            let lc_ty = tp.inst_type(lc_r, vec![(0, hty)]);
            let lc_h = tp.inst_term(lc_ty, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let ln_h = tp.inst_type(ln_r, vec![(0, hty)]);
            let sln = tp.app_eq(suc_c, ln_h);
            tp.trans(lc_h, sln)
        };
        let ar_s = tp.sym(ar_eq);
        let len_eq_ar = tp.trans(len_1, ar_s);
        let all_twf = {
            let pty = tp.arena_mut().ty_fun(hty, b);
            let tw_s0 = tp.arena_mut().mk_app(c_tywf, sig0);
            let ac_ty = tp.inst_type(ac_r, vec![(0, hty)]);
            let ac_h = tp.inst_term(ac_ty, vec![(0, pty, tw_s0), (1, hty, hbool), (2, lhty, nil_ty)]);
            let an_ty = tp.inst_type(an_r, vec![(0, hty)]);
            let an_h = tp.inst_term(an_ty, vec![(0, pty, tw_s0)]);
            let tr = tp.truth(l);
            let all_nil = tp.eq_mp_rev(an_h, tr);
            let cj = tp.conj(l, ty_wf_bool, all_nil);
            tp.eq_mp_rev(ac_h, cj)
        };
        let tsl_cs = {
            let rl = tp.refl(l_hb);
            let a_st = tp.app2_eq(c_tsl, rl, st_eq);
            tp.trans(a_st, tsl_full)
        };

        let prove_ht_eq_tt = |tp: &mut TheoryProof<'_>,
                              t_tm: TermId,
                              mk_vr_t: &dyn Fn(&mut TheoryProof<'_>, Step, Step, Step) -> Step|
         -> Result<Step, String> {
            let eq_t = mk_htm_app(tp.arena_mut(), eq_c, t_tm);
            let eq_tt = mk_htm_app(tp.arena_mut(), eq_t, t_tm);
            let u_cl = tp.inst_term(
                ht_u_r,
                vec![(0, sig, sig0), (1, lhty, nil_ty), (2, htm, eq_tt), (3, hty, hbool)],
            );
            let (_, _, rhs) = dest_eq_res(tp, u_cl.concl, "ht_eq_tt")?;
            let (_, lam) = dest_app_res(tp, rhs, "ht_eq_tt lam")?;
            let cl_body = {
                let b_eq = tp.beta(lam, vr);
                let (_, _, imp_t) = dest_eq_res(tp, b_eq.concl, "ht_eq_tt beta")?;
                let (cl_t, _) =
                    archive_theories::logic::dest_binop_const(tp.arena(), imp_t, holw_sdk::C_IMP)
                        .map_err(|e| format!("ht_eq_tt imp: {e:?}"))?;
                cl_t
            };
            let a_cl = tp.assume(cl_body);
            let r1 = tp.conj_r(l, a_cl);
            let c2 = tp.conj_l(l, r1);
            let r2 = tp.conj_r(l, r1);
            let c3 = tp.conj_l(l, r2);
            let r3 = tp.conj_r(l, r2);
            let c4 = tp.conj_l(l, r3);
            let vr_eqc_raw = {
                let fe = tp.forall_elim_many(l, c3, &[nil_ty, nz, l_hb]);
                let c23 = tp.conj(l, len_eq_ar, all_twf);
                let c123 = tp.conj(l, fst_cs, c23);
                tp.mp(l, fe, c123)
            };
            let vr_eqc = {
                let f_ap = mk_app2(tp.arena_mut(), vr, nil_ty, eq_c);
                let rw = tp.app_eq(f_ap, tsl_cs);
                tp.eq_mp(rw, vr_eqc_raw)
            };
            let vr_t = mk_vr_t(tp, c2, c3, c4);
            let vr_eq_t = {
                let fe = tp.forall_elim_many(l, c4, &[nil_ty, eq_c, t_tm, hbool, bb]);
                let cj = tp.conj(l, vr_eqc, vr_t);
                tp.mp(l, fe, cj)
            };
            let vr_eq_tt = {
                let fe = tp.forall_elim_many(l, c4, &[nil_ty, eq_t, t_tm, hbool, hbool]);
                let cj = tp.conj(l, vr_eq_t, vr_t);
                tp.mp(l, fe, cj)
            };
            let d = tp.disch(l, cl_body, vr_eq_tt);
            let all_r = tp.forall_intro(l, 4, rel_ty, d);
            let ht_eq_tt = tp.eq_mp_rev(u_cl, all_r);
            let heq_u = tp.unfold_const_app(heq_def, &[hbool, t_tm, t_tm]);
            let r_s0 = tp.refl(sig0);
            let r_nt = tp.refl(nil_ty);
            let r_hb = tp.refl(hbool);
            let rw = tp.app_many_eq(c_has_ty, &[r_s0, r_nt, heq_u, r_hb]);
            Ok(tp.eq_mp_rev(rw, ht_eq_tt))
        };

        let ht_src = prove_ht_eq_tt(&mut tp, x0, &|tp, c2, _c3, _c4| {
            let fe = tp.forall_elim_many(l, c2, &[nil_ty, nz, hbool]);
            tp.mp(l, fe, ty_wf_bool)
        })?;
        let ht_dst = prove_ht_eq_tt(&mut tp, cl_src, &|tp, c2, c3, c4| {
            let vr_x0 = {
                let fe = tp.forall_elim_many(l, c2, &[nil_ty, nz, hbool]);
                tp.mp(l, fe, ty_wf_bool)
            };
            let vr_eqc_raw = {
                let fe = tp.forall_elim_many(l, c3, &[nil_ty, nz, l_hb]);
                let c23 = tp.conj(l, len_eq_ar, all_twf);
                let c123 = tp.conj(l, fst_cs, c23);
                tp.mp(l, fe, c123)
            };
            let vr_eqc = {
                let f_ap = mk_app2(tp.arena_mut(), vr, nil_ty, eq_c);
                let rw = tp.app_eq(f_ap, tsl_cs);
                tp.eq_mp(rw, vr_eqc_raw)
            };
            let eq_x = mk_htm_app(tp.arena_mut(), eq_c, x0);
            let vr_eq_x = {
                let fe = tp.forall_elim_many(l, c4, &[nil_ty, eq_c, x0, hbool, bb]);
                let cj = tp.conj(l, vr_eqc, vr_x0);
                tp.mp(l, fe, cj)
            };
            let vr_eq_xx = {
                let fe = tp.forall_elim_many(l, c4, &[nil_ty, eq_x, x0, hbool, hbool]);
                let cj = tp.conj(l, vr_eq_x, vr_x0);
                tp.mp(l, fe, cj)
            };
            let heq_u = tp.unfold_const_app(heq_def, &[hbool, x0, x0]);
            let v_nil = tp.arena_mut().mk_app(vr, nil_ty);
            let r_hb = tp.refl(hbool);
            let rw = tp.app_many_eq(v_nil, &[heq_u, r_hb]);
            tp.eq_mp_rev(rw, vr_eq_xx)
        })?;
        (ht_src, ht_dst)
    };

    // 4. `C_PROV_HOLW (ENCODE_PKG sig0 ctx1 cl_dst)` via `prov_holw_intro` + `hol_deriv_refl`!
    let prov_enc = {
        let refl_r = ref_core(core, &mut tp, prov.hol_deriv_refl)?;
        let deriv_dst = {
            let inst = tp.inst_term(
                refl_r,
                vec![
                    (0, sig, sig0),
                    (1, lhtm, ctx1),
                    (12, htm, cl_src),
                    (16, hty, hbool),
                ],
            );
            tp.mp(l, inst, ht_cl_src)
        };
        let ctx_ty_1 = {
            let va = tp.arena_mut().mk_fvar(5, htm);
            let p_ctx = {
                let app = mk_app_many(tp.arena_mut(), c_has_ty, &[sig0, nil_ty, va, hbool]);
                mk_lam(tp.arena_mut(), 5, htm, app)
            };
            let pty = tp.arena_mut().ty_fun(htm, b);
            let ac_ty = tp.inst_type(ac_r, vec![(0, htm)]);
            let ac_t = tp.inst_term(ac_ty, vec![(0, pty, p_ctx), (1, htm, cl_src), (2, lhtm, nil_tm)]);
            let an_ty = tp.inst_type(an_r, vec![(0, htm)]);
            let an_t = tp.inst_term(an_ty, vec![(0, pty, p_ctx)]);
            let tr = tp.truth(l);
            let all_nil = tp.eq_mp_rev(an_t, tr);
            let b_src = tp.beta(p_ctx, cl_src);
            let p_src = tp.eq_mp_rev(b_src, ht_cl_src);
            let cj = tp.conj(l, p_src, all_nil);
            tp.eq_mp_rev(ac_t, cj)
        };
        let pintro_r = ref_core(core, &mut tp, prov.prov_holw_intro)?;
        let inst = tp.inst_term(
            pintro_r,
            vec![
                (1, sig, sig0),
                (2, lhtm, ctx1),
                (3, htm, cl_dst),
                (4, sig, sig0),
            ],
        );
        tp.mp_many(l, inst, &[pkg_wf_1, sig_ext_00, ctx_ty_1, ht_cl_dst, deriv_dst])
    };

    // 5. Evaluate `ENCODE_PKG sig0 ctx1 cl_dst = prefix68 ++ (cl_src_lit ++ cl_src_lit)`!
    let enc_eq_target = {
        let app_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
        let cons_c = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
        let ct_app_r = ref_core(core, &mut tp, prov.canon_type_app)?;
        let tm_fv_r = ref_core(core, &mut tp, prov.canon_term_fvar)?;
        let tm_cn_r = ref_core(core, &mut tp, prov.canon_term_const)?;
        let tm_ap_r = ref_core(core, &mut tp, prov.canon_term_app)?;
        let aa_r = ref_core(core, &mut tp, prov.append_assoc)?;
        let aa_b = tp.inst_type(aa_r, vec![(0, byte)]);
        let anr = ref_core(core, &mut tp, prov.append_nil_r)?;
        let anr_b = tp.inst_type(anr, vec![(0, byte)]);

        let le32_0 = prove_enc_le32_small(core, &mut tp, bundle, 0)?;
        let le32_1 = prove_enc_le32_small(core, &mut tp, bundle, 1)?;
        let le16_0 = prove_enc_le16_small(core, &mut tp, bundle, 0)?;
        let le16_1 = prove_enc_le16_small(core, &mut tp, bundle, 1)?;

        let bcons_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_BCONS);
        let (bc_dh, bc_dc, _) =
            lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BCONS, tp.arena_mut())?;
        let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
        let lift_bcons = |tp: &mut TheoryProof<'_>, tag_v: u8, tail_eq: Step| -> Result<Step, String> {
            let tag_tm = mk_byte_lit(tp.arena_mut(), tag_v);
            let r_tag = tp.refl(tag_tm);
            let (_, _, tail_rhs) = dest_eq_res(tp, tail_eq.concl, "lift_bcons")?;
            let a_bc = tp.app2_eq(bcons_c, r_tag, tail_eq);
            let bc_u = tp.unfold_const_app(bc_def, &[tag_tm, tail_rhs]);
            Ok(tp.trans(a_bc, bc_u))
        };

        let canon_bool_bs: [u8; 7] = [1, 0, 0, 0, 0, 0, 0];
        let canon_bool_eq = {
            let ct_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
            let s0 = tp.app_eq(ct_c, hb_def);
            let s1 = tp.inst_term(ct_app_r, vec![(0, nat, nz), (1, lhty, nil_ty)]);
            let len0 = tp.inst_type(ln_r, vec![(0, hty)]);
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let a_l0 = tp.app_eq(enc16_c, len0);
            let enc_len0 = tp.trans(a_l0, le16_0);
            let fm_ty = tp.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
            let hty_b = tp.arena_mut().ty_fun(hty, bytes);
            let fmn = tp.inst_term(fm_ty, vec![(0, hty_b, ct_c)]);
            let a_tail = {
                let s = tp.app2_eq(app_c, enc_len0, fmn);
                let nil_b = mk_nil(tp.arena_mut(), byte);
                let p = prove_append_bytes_lit(&mut tp, nl, &[0, 0], nil_b);
                tp.trans(s, p)
            };
            let a_body = {
                let s = tp.app2_eq(app_c, le32_0, a_tail);
                let tail_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0]);
                let p = prove_append_bytes_lit(&mut tp, nl, &[0, 0, 0, 0], tail_lit);
                tp.trans(s, p)
            };
            let c_eq = lift_bcons(&mut tp, 1, a_body)?;
            tp.trans_chain(&[s0, s1, c_eq])
        };

        let canon_x0_bs: [u8; 12] = [0x11, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0];
        let canon_x0_eq = {
            let s1 = tp.inst_term(tm_fv_r, vec![(0, nat, nz), (1, hty, hbool)]);
            let s2 = tp.app2_eq(app_c, le32_0, canon_bool_eq);
            let b_lit = mk_bytes_lit(tp.arena_mut(), &canon_bool_bs);
            let s3 = prove_append_bytes_lit(&mut tp, nl, &[0, 0, 0, 0], b_lit);
            let s23 = tp.trans(s2, s3);
            let c_eq = lift_bcons(&mut tp, 0x11, s23)?;
            tp.trans(s1, c_eq)
        };

        let l_hb = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let eq_c = mk_htm_const(tp.arena_mut(), nz, l_hb);
        let canon_eqc_bs: [u8; 14] = [0x12, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0];
        let canon_eqc_eq = {
            let ct_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
            let s1 = tp.inst_term(tm_cn_r, vec![(0, nat, nz), (1, lhty, l_hb)]);
            let len1 = {
                let lc_ty = tp.inst_type(lc_r, vec![(0, hty)]);
                let lc_h = tp.inst_term(lc_ty, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let ln_h = tp.inst_type(ln_r, vec![(0, hty)]);
                let sln = tp.app_eq(suc_c, ln_h);
                tp.trans(lc_h, sln)
            };
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let a_l1 = tp.app_eq(enc16_c, len1);
            let enc_len1 = tp.trans(a_l1, le16_1);
            let fm_hb = {
                let fmc_ty = tp.inst_type(fm_cons_r, vec![(0, hty), (1, byte)]);
                let hty_b = tp.arena_mut().ty_fun(hty, bytes);
                let fmc = tp.inst_term(fmc_ty, vec![(0, hty_b, ct_c), (1, hty, hbool), (2, lhty, nil_ty)]);
                let fmn_ty = tp.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
                let fmn = tp.inst_term(fmn_ty, vec![(0, hty_b, ct_c)]);
                let b_lit = mk_bytes_lit(tp.arena_mut(), &canon_bool_bs);
                let anr_i = tp.inst_term(anr_b, vec![(0, bytes, b_lit)]);
                let aeq = tp.app2_eq(app_c, canon_bool_eq, fmn);
                tp.trans_chain(&[fmc, aeq, anr_i])
            };
            let a_tail = {
                let b_lit = mk_bytes_lit(tp.arena_mut(), &canon_bool_bs);
                let aeq = tp.app2_eq(app_c, enc_len1, fm_hb);
                let p = prove_append_bytes_lit(&mut tp, nl, &[1, 0], b_lit);
                tp.trans(aeq, p)
            };
            let tail9_lit = mk_bytes_lit(tp.arena_mut(), &canon_eqc_bs[5..]);
            let a_body = {
                let aeq = tp.app2_eq(app_c, le32_0, a_tail);
                let p = prove_append_bytes_lit(&mut tp, nl, &[0, 0, 0, 0], tail9_lit);
                tp.trans(aeq, p)
            };
            let c_eq = lift_bcons(&mut tp, 0x12, a_body)?;
            tp.trans(s1, c_eq)
        };

        let eq_x = mk_htm_app(tp.arena_mut(), eq_c, x0);
        let canon_src_eq = {
            let ctm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
            let heq_src = tp.unfold_const_app(heq_def, &[hbool, x0, x0]);
            let s0 = tp.app_eq(ctm_c, heq_src);
            let s1 = tp.inst_term(tm_ap_r, vec![(0, htm, eq_x), (1, htm, x0)]);
            let s_eqx = {
                let a1 = tp.inst_term(tm_ap_r, vec![(0, htm, eq_c), (1, htm, x0)]);
                let x0_lit = mk_bytes_lit(tp.arena_mut(), &canon_x0_bs);
                let a2 = tp.app2_eq(app_c, canon_eqc_eq, canon_x0_eq);
                let a3 = prove_append_bytes_lit(&mut tp, nl, &canon_eqc_bs, x0_lit);
                let a23 = tp.trans(a2, a3);
                let c_eq = lift_bcons(&mut tp, 0x13, a23)?;
                tp.trans(a1, c_eq)
            };
            let eqx_bs: Vec<u8> = std::iter::once(0x13u8)
                .chain(canon_eqc_bs)
                .chain(canon_x0_bs)
                .collect();
            let x0_lit = mk_bytes_lit(tp.arena_mut(), &canon_x0_bs);
            let a_eq = tp.app2_eq(app_c, s_eqx, canon_x0_eq);
            let a_p = prove_append_bytes_lit(&mut tp, nl, &eqx_bs, x0_lit);
            let a_out = tp.trans(a_eq, a_p);
            let c_eq = lift_bcons(&mut tp, 0x13, a_out)?;
            tp.trans_chain(&[s0, s1, c_eq])
        };
        let cl_src_lit = mk_bytes_lit(tp.arena_mut(), canon_cl_src);
        let eq_pref_bs: [u8; 16] = [0x13, 0x13, 0x12, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0];
        let eq_pref_lit = mk_bytes_lit(tp.arena_mut(), &eq_pref_bs);

        let canon_dst_eq = {
            let ctm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
            let heq_dst = tp.unfold_const_app(heq_def, &[hbool, cl_src, cl_src]);
            let eq_s = mk_htm_app(tp.arena_mut(), eq_c, cl_src);
            let s0 = tp.app_eq(ctm_c, heq_dst);
            let s1 = tp.inst_term(tm_ap_r, vec![(0, htm, eq_s), (1, htm, cl_src)]);
            let tag3 = mk_byte_lit(tp.arena_mut(), 0x13);
            let r_t3 = tp.refl(tag3);
            let s_eqs = {
                let a1 = tp.inst_term(tm_ap_r, vec![(0, htm, eq_c), (1, htm, cl_src)]);
                let a2 = tp.app2_eq(app_c, canon_eqc_eq, canon_src_eq);
                let c_eq = lift_bcons(&mut tp, 0x13, a2)?;
                tp.trans(a1, c_eq)
            };
            let s2 = tp.app2_eq(app_c, s_eqs, canon_src_eq);
            let c_s2 = lift_bcons(&mut tp, 0x13, s2)?;
            let s012 = tp.trans_chain(&[s0, s1, c_s2]);
            let eqc_lit = mk_bytes_lit(tp.arena_mut(), &canon_eqc_bs);
            let eqc_src = mk_append(tp.arena_mut(), byte, eqc_lit, cl_src_lit);
            let src_src = mk_append(tp.arena_mut(), byte, cl_src_lit, cl_src_lit);
            let ac_in = append_cons_step(&mut tp, nl, byte, tag3, eqc_src, cl_src_lit);
            let aa_i = tp.inst_term(
                aa_b,
                vec![(0, bytes, eqc_lit), (1, bytes, cl_src_lit), (2, bytes, cl_src_lit)],
            );
            let c_aa = tp.app2_eq(cons_c, r_t3, aa_i);
            let s_in = tp.trans(ac_in, c_aa);
            let s_out = tp.app2_eq(cons_c, r_t3, s_in);
            let t1_lit = mk_cons(tp.arena_mut(), byte, tag3, eqc_lit);
            let ac_b1_raw = append_cons_step(&mut tp, nl, byte, tag3, eqc_lit, src_src);
            let ac_b1 = tp.sym(ac_b1_raw);
            let ac_b2_raw = append_cons_step(&mut tp, nl, byte, tag3, t1_lit, src_src);
            let ac_b2 = tp.sym(ac_b2_raw);
            let c_b1 = tp.app2_eq(cons_c, r_t3, ac_b1);
            let s_fold = tp.trans(c_b1, ac_b2);
            tp.trans_chain(&[s012, s_out, s_fold])
        };

        let ep_r = ref_core(core, &mut tp, enc_pkg_unf)?;
        let ep_u = tp.inst_term(ep_r, vec![(0, sig, sig0), (1, lhtm, ctx1), (2, htm, cl_dst)]);

        let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
        let p_tycs_eq = {
            let l_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tyc_e]);
            let a_l = tp.app_eq(l_c, fst_sig0);
            let ln_t = tp.inst_type(ln_r, vec![(0, tyc_e)]);
            let l0 = tp.trans(a_l, ln_t);
            let a_e = tp.app_eq(enc32_c, l0);
            let e0 = tp.trans(a_e, le32_0);
            let etyc_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_ENC_TYC_ENTRY);
            let fm_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![tyc_e, byte]);
            let r_ec = tp.refl(etyc_c);
            let a_fm = tp.app2_eq(fm_c, r_ec, fst_sig0);
            let fm_ty = tp.inst_type(fm_nil_r, vec![(0, tyc_e), (1, byte)]);
            let tyc_b = tp.arena_mut().ty_fun(tyc_e, bytes);
            let fmn = tp.inst_term(fm_ty, vec![(0, tyc_b, etyc_c)]);
            let fm0 = tp.trans(a_fm, fmn);
            let z4 = mk_bytes_lit(tp.arena_mut(), &[0, 0, 0, 0]);
            let aeq = tp.app2_eq(app_c, e0, fm0);
            let anr_i = tp.inst_term(anr_b, vec![(0, bytes, z4)]);
            tp.trans(aeq, anr_i)
        };
        let p_consts_eq = {
            let l_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![const_e]);
            let a_l = tp.app_eq(l_c, snd_sig0);
            let ln_k = tp.inst_type(ln_r, vec![(0, const_e)]);
            let l0 = tp.trans(a_l, ln_k);
            let a_e = tp.app_eq(enc32_c, l0);
            let e0 = tp.trans(a_e, le32_0);
            let ec_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY);
            let fm_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![const_e, byte]);
            let r_ec = tp.refl(ec_c);
            let a_fm = tp.app2_eq(fm_c, r_ec, snd_sig0);
            let fm_ty = tp.inst_type(fm_nil_r, vec![(0, const_e), (1, byte)]);
            let ce_b = tp.arena_mut().ty_fun(const_e, bytes);
            let fmn = tp.inst_term(fm_ty, vec![(0, ce_b, ec_c)]);
            let fm0 = tp.trans(a_fm, fmn);
            let z4 = mk_bytes_lit(tp.arena_mut(), &[0, 0, 0, 0]);
            let aeq = tp.app2_eq(app_c, e0, fm0);
            let anr_i = tp.inst_term(anr_b, vec![(0, bytes, z4)]);
            tp.trans(aeq, anr_i)
        };
        let p_ctx_eq = {
            let lc_ty = tp.inst_type(lc_r, vec![(0, htm)]);
            let lc_t = tp.inst_term(lc_ty, vec![(0, htm, cl_src), (1, lhtm, nil_tm)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let ln_t = tp.inst_type(ln_r, vec![(0, htm)]);
            let sln = tp.app_eq(suc_c, ln_t);
            let l1 = tp.trans(lc_t, sln);
            let a_e = tp.app_eq(enc32_c, l1);
            let e1 = tp.trans(a_e, le32_1);
            let ctm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
            let fmc_ty = tp.inst_type(fm_cons_r, vec![(0, htm), (1, byte)]);
            let htm_b = tp.arena_mut().ty_fun(htm, bytes);
            let fmc = tp.inst_term(fmc_ty, vec![(0, htm_b, ctm_c), (1, htm, cl_src), (2, lhtm, nil_tm)]);
            let fmn_ty = tp.inst_type(fm_nil_r, vec![(0, htm), (1, byte)]);
            let fmn = tp.inst_term(fmn_ty, vec![(0, htm_b, ctm_c)]);
            let aeq_f = tp.app2_eq(app_c, canon_src_eq, fmn);
            let anr_i = tp.inst_term(anr_b, vec![(0, bytes, cl_src_lit)]);
            let fm1 = tp.trans_chain(&[fmc, aeq_f, anr_i]);
            let aeq = tp.app2_eq(app_c, e1, fm1);
            let p = prove_append_bytes_lit(&mut tp, nl, &[1, 0, 0, 0], cl_src_lit);
            tp.trans(aeq, p)
        };

        let src_src = mk_append(tp.arena_mut(), byte, cl_src_lit, cl_src_lit);
        let r_ss = tp.refl(src_src);
        let ctx_bs: Vec<u8> = [1u8, 0, 0, 0]
            .into_iter()
            .chain(canon_cl_src.iter().copied())
            .collect();
        let ctx_lit = mk_bytes_lit(tp.arena_mut(), &ctx_bs);
        let z4_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0, 0, 0]);
        let r3_eq = {
            let s1 = tp.app2_eq(app_c, p_ctx_eq, canon_dst_eq);
            let aa1_raw = tp.inst_term(
                aa_b,
                vec![(0, bytes, ctx_lit), (1, bytes, eq_pref_lit), (2, bytes, src_src)],
            );
            let aa1 = tp.sym(aa1_raw);
            let s2 = prove_append_bytes_lit(&mut tp, nl, &ctx_bs, eq_pref_lit);
            let a_s2 = tp.app2_eq(app_c, s2, r_ss);
            tp.trans_chain(&[s1, aa1, a_s2])
        };
        let tail60_bs: Vec<u8> = ctx_bs.iter().copied().chain(eq_pref_bs).collect();
        let tail60_lit = mk_bytes_lit(tp.arena_mut(), &tail60_bs);
        let r2_eq = {
            let s1 = tp.app2_eq(app_c, p_consts_eq, r3_eq);
            let aa2_raw = tp.inst_term(
                aa_b,
                vec![(0, bytes, z4_lit), (1, bytes, tail60_lit), (2, bytes, src_src)],
            );
            let aa2 = tp.sym(aa2_raw);
            let s2 = prove_append_bytes_lit(&mut tp, nl, &[0, 0, 0, 0], tail60_lit);
            let a_s2 = tp.app2_eq(app_c, s2, r_ss);
            tp.trans_chain(&[s1, aa2, a_s2])
        };
        let tail64_bs: Vec<u8> = [0u8, 0, 0, 0].into_iter().chain(tail60_bs).collect();
        let tail64_lit = mk_bytes_lit(tp.arena_mut(), &tail64_bs);
        let r1_eq = {
            let s1 = tp.app2_eq(app_c, p_tycs_eq, r2_eq);
            let aa3_raw = tp.inst_term(
                aa_b,
                vec![(0, bytes, z4_lit), (1, bytes, tail64_lit), (2, bytes, src_src)],
            );
            let aa3 = tp.sym(aa3_raw);
            let s2 = prove_append_bytes_lit(&mut tp, nl, &[0, 0, 0, 0], tail64_lit);
            let a_s2 = tp.app2_eq(app_c, s2, r_ss);
            tp.trans_chain(&[s1, aa3, a_s2])
        };
        let prefix68_lit = mk_bytes_lit(tp.arena_mut(), &expected_pkg[..68]);
        let expected_rhs = mk_append(tp.arena_mut(), byte, prefix68_lit, src_src);
        let full_eq = tp.trans(ep_u, r1_eq);
        let (_, _, actual_rhs) = dest_eq_res(&tp, full_eq.concl, "full_eq")?;
        if actual_rhs != expected_rhs {
            return Err("encode_pkg evaluation mismatch vs prefix68 ++ (cl_src ++ cl_src)".into());
        }
        full_eq
    };

    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let rw_p = tp.app_eq(prov_c, enc_eq_target);
    let _ = tp.eq_mp(rw_p, prov_enc);
    admit_tp(core, &tp, "e2e_prov_holw_ctx0_refl_pkg")
}

// ============================================================================
// Part 2: Pure `0x07` Soundness Proof of `K_ctx0_loop` via `CheckerForge`
// ============================================================================

#[derive(Clone)]
enum SymVal {
    Const(u64, Step),
    Sym(TermId, Step),
    MemLoad { addr: u64, width: u8, eq: Step },
    CmpEq {
        lhs_kind: Box<SymVal>,
        rhs_kind: Box<SymVal>,
        eq: Step,
    },
    CmpLt { eq: Step },
}

impl SymVal {
    fn eq_step(&self) -> Step {
        match self {
            Self::Const(_, s)
            | Self::Sym(_, s)
            | Self::MemLoad { eq: s, .. }
            | Self::CmpEq { eq: s, .. }
            | Self::CmpLt { eq: s } => *s,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn update_other_regs(
    tp: &mut TheoryProof<'_>,
    prov: &archive_theories::prov_holw_v2::ProvHolwV2Theorems,
    num: &checker_forge::CfNumTheorems,
    rsne_th: Step,
    old_regs: TermId,
    written_reg: u8,
    val_bv: TermId,
    r_vals: &mut [Option<Step>; 16],
) -> Result<(), String> {
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let rep_c = tp
        .arena_mut()
        .mk_const0(archive_theories::chkvm::C_REP_BV64);
    let w_tm = mk_cf_num(tp.arena_mut(), u64::from(written_reg));
    for (r_idx, slot) in r_vals.iter_mut().enumerate() {
        if r_idx == usize::from(written_reg) {
            continue;
        }
        let Some(prev) = *slot else {
            continue;
        };
        let r_tm = mk_cf_num(tp.arena_mut(), r_idx as u64);
        let neq = prove_cf_neq(tp, prov, num, r_idx as u64, u64::from(written_reg))?;
        let rs_i = tp.inst_term(
            rsne_th,
            vec![(0, regs_ty, old_regs), (1, nat, w_tm), (2, bv, val_bv), (3, nat, r_tm)],
        );
        let rs_ne = tp.mp(l, rs_i, neq);
        let lift = tp.app_eq(rep_c, rs_ne);
        *slot = Some(tp.trans(lift, prev));
    }
    Ok(())
}

fn synthesize_ctx0_loop_soundness(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    compiled: &CompiledChecker,
    expected_pkg: &[u8],
    canon_cl_src: &[u8],
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    // Pre-admit all small helper theorems once (leaving `core` cleanly read-only below!)
    let prov_exp_h = admit_prov_holw_ctx0_refl_pkg(core, bundle, expected_pkg, canon_cl_src)?;
    let lt_suc_or_eq_h = admit_nat_lt_suc_or_eq(core, bundle)?;
    let le_add_h = admit_nat_le_add_l(core, bundle)?;
    let add_sub_h = admit_nat_add_sub_of_le(core, bundle)?;
    let lt_sub_h = admit_nat_sub_lt_of_lt_add(core, bundle, add_sub_h, le_add_h)?;
    let lt64_h = admit_mem_load64_lt_p64(core, bundle, add_sub_h)?;

    let compiled_loop = compiled
        .loops
        .first()
        .ok_or_else(|| "missing compiled While loop".to_string())?;
    let loop_hdr_pc = usize::from(compiled_loop.header_pc);
    let loop_exit_pc = usize::from(compiled_loop.exit_pc);
    let pc_reject = usize::from(
        compiled
            .pc_reject
            .ok_or_else(|| "missing pc_reject sink".to_string())?,
    );
    let pc_fallback = usize::from(
        compiled
            .pc_fallback
            .ok_or_else(|| "missing pc_fallback sink".to_string())?,
    );
    let r_cur = compiled.reg_of(VarId(0)).ok_or("missing r_cur")?;
    let r_pkg_end = compiled.reg_of(VarId(1)).ok_or("missing r_pkg_end")?;
    let r_ctx = compiled.reg_of(VarId(5)).ok_or("missing r_ctx")?;
    let r_lhs = compiled.reg_of(VarId(6)).ok_or("missing r_lhs")?;
    let r_rhs = compiled.reg_of(VarId(7)).ok_or("missing r_rhs")?;
    let r_rem = compiled.reg_of(VarId(8)).ok_or("missing r_rem")?;

    // Helper: construct the shared loop invariant predicate `InvLoop(h, p, c)` in any arena.
    let build_inv_loop_tm = |a: &mut HolArena,
                             vp: TermId,
                             mem0_tm: TermId,
                             prefix68_lit: TermId|
     -> TermId {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let bv = ty_bv64(a);
        let byte = ty_byte(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vregs = a.mk_fvar(10, regs_ty);
        let vmem = a.mk_fvar(11, mem_ty);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let n40 = mk_cf_num(a, 40);
        let n68 = mk_cf_num(a, 68);
        let n136 = mk_cf_num(a, 136);
        let n148 = mk_cf_num(a, 148);
        let n188 = mk_cf_num(a, 188);
        let n204 = mk_cf_num(a, 204);
        let n244 = mk_cf_num(a, 244);
        let n284 = mk_cf_num(a, 284);
        let rn_ctx = mk_cf_num(a, u64::from(r_ctx));
        let rn_lhs = mk_cf_num(a, u64::from(r_lhs));
        let rn_rhs = mk_cf_num(a, u64::from(r_rhs));
        let rn_rem = mk_cf_num(a, u64::from(r_rem));
        let r_ctx_bv = a.mk_app(vregs, rn_ctx);
        let r_lhs_bv = a.mk_app(vregs, rn_lhs);
        let r_rhs_bv = a.mk_app(vregs, rn_rhs);
        let r_rem_bv = a.mk_app(vregs, rn_rem);
        let r_ctx_n = mk_nat_of_bv64(a, r_ctx_bv);
        let r_lhs_n = mk_nat_of_bv64(a, r_lhs_bv);
        let r_rhs_n = mk_nat_of_bv64(a, r_rhs_bv);
        let r_rem_n = mk_nat_of_bv64(a, r_rem_bv);
        let vk = a.mk_fvar(40, nat);
        let vi = a.mk_fvar(41, nat);

        let c1 = a.mk_eq_typed(mem_ty, vmem, mem0_tm);
        let blp = a.mk_app(bl_c, vp);
        let c2 = a.mk_eq_typed(nat, blp, n148);
        let c3 = {
            let lt = mk_nat_lt(a, vk, n68);
            let a136 = mk_nat_add(a, n136, vk);
            let m_at = a.mk_app(vmem, a136);
            let n_p = mk_list_nth(a, byte, prefix68_lit, vk);
            let p_at = mk_snd(a, b, byte, n_p);
            let eq = a.mk_eq_typed(byte, m_at, p_at);
            let imp = mk_c_imp(a, lt, eq);
            mk_c_forall(a, 40, nat, imp)
        };
        let c4 = mk_nat_le(a, r_rem_n, n40);
        let s5 = mk_nat_add(a, r_ctx_n, r_rem_n);
        let c5 = a.mk_eq_typed(nat, s5, n188);
        let s6 = mk_nat_add(a, r_lhs_n, r_rem_n);
        let c6 = a.mk_eq_typed(nat, s6, n244);
        let s7 = mk_nat_add(a, r_rhs_n, r_rem_n);
        let c7 = a.mk_eq_typed(nat, s7, n284);
        let c8 = {
            let done_cnt = mk_nat_sub(a, n40, r_rem_n);
            let lt = mk_nat_lt(a, vi, done_cnt);
            let a148 = mk_nat_add(a, n148, vi);
            let a204 = mk_nat_add(a, n204, vi);
            let a244 = mk_nat_add(a, n244, vi);
            let m_ctx = a.mk_app(vmem, a148);
            let m_lhs = a.mk_app(vmem, a204);
            let m_rhs = a.mk_app(vmem, a244);
            let eq1 = a.mk_eq_typed(byte, m_lhs, m_ctx);
            let eq2 = a.mk_eq_typed(byte, m_rhs, m_ctx);
            let cj = mk_c_and(a, eq1, eq2);
            let imp = mk_c_imp(a, lt, cj);
            mk_c_forall(a, 41, nat, imp)
        };
        let t78 = mk_c_and(a, c7, c8);
        let t68 = mk_c_and(a, c6, t78);
        let t58 = mk_c_and(a, c5, t68);
        let t48 = mk_c_and(a, c4, t58);
        let t38 = mk_c_and(a, c3, t48);
        let t28 = mk_c_and(a, c2, t38);
        let body = mk_c_and(a, c1, t28);
        mk_lam_many(a, &[(10, regs_ty), (11, mem_ty), (12, nat)], body)
    };

    // ------------------------------------------------------------------------
    // Compositional Lemma A.1: admit `C_CF_SAFE P (num loop_hdr_pc) InvLoop (C_PROV_HOLW p)`
    // in its own `.holb` so every proof stays well under the 262k ops/terms cap!
    // ------------------------------------------------------------------------
    let safe_loop_h = {
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let prog_ty = ty_prog(&mut a);
    let res_ty = archive_theories::chkvm::ty_vmres(&mut a);
    let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
    let inv_ty = ty_cf_inv(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
    let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);

    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
    let prog_tm = prog.term();

    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vregs = a.mk_fvar(10, regs_ty);
    let vmem = a.mk_fvar(11, mem_ty);
    let vro = a.mk_fvar(12, nat);
    let vf = a.mk_fvar(13, nat);

    let bl_c = a.mk_const0(C_BYTES_LEN);
    let n128 = a.mk_const0(C_N128);
    let max_env = a.mk_const0(C_MAX_CHK_ENV);
    let init_c = a.mk_const0(C_VM_INIT_STATE);
    let acc_c = a.mk_const0(C_VM_ACCEPT);
    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let st0_tm = a.mk_app(init_c, env_tm);
    let mem0_tm = {
        let s1 = mk_snd(&mut a, regs_ty, pc_rest_ty, st0_tm);
        let s2 = mk_snd(&mut a, nat, mem_ro_ty, s1);
        mk_fst(&mut a, mem_ty, nat, s2)
    };
    let ro0_tm = a.mk_app(bl_c, env_tm);

    let prefix68_lit = mk_bytes_lit(&mut a, &expected_pkg[..68]);
    let cl_src_lit = mk_bytes_lit(&mut a, canon_cl_src);
    let src_src_tm = mk_append(&mut a, byte, cl_src_lit, cl_src_lit);
    let exp_pkg_tm = mk_append(&mut a, byte, prefix68_lit, src_src_tm);
    let prov_p = mk_prov_holw_v2(&mut a, vp);

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache: HashMap<TermId, Step> = HashMap::new();
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let bv_c = tp
        .arena_mut()
        .mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
    let rep_c = tp
        .arena_mut()
        .mk_const0(archive_theories::chkvm::C_REP_BV64);
    let snd_b = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
    let nth_b = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
    let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);

    // Pre-fetch core lemmas
    let scd_th = ref_core(core, &mut tp, hoare.exec_step_cont_direct)?;
    let jzg_th = ref_core(core, &mut tp, hoare.exec_step_jz_guard_nonaccept)?;
    let jzs_th = ref_core(core, &mut tp, hoare.exec_step_jz_split)?;
    let plt_th = ref_core(core, &mut tp, hoare.exec_accept_pred_lt)?;
    let c01_th = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
    let sub1_th = ref_core(core, &mut tp, hoare.bv64_sub1_suc)?;
    let rseq_th = ref_core(core, &mut tp, vm.reg_set_eq)?;
    let rsne_th = ref_core(core, &mut tp, vm.reg_set_neq)?;
    let rej_ne = ref_core(core, &mut tp, bundle.chkvm.vm_reject_neq_accept)?;
    let p_exp_th = ref_core(core, &mut tp, prov_exp_h)?;
    let vmmem_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
    let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
    let rep_lt_th = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
    let lt_le_th = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
    let lt_tr_th = ref_core(core, &mut tp, vm.nat_lt_trans)?;
    let aa_th = ref_core(core, &mut tp, prov.nat_add_assoc)?;
    let ac_th = ref_core(core, &mut tp, prov.nat_add_comm)?;
    let acl_th = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
    let azr_th = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
    let as_th = ref_core(core, &mut tp, prov.nat_add_suc)?;
    let asr_th = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
    let sz_th = ref_core(core, &mut tp, prov.nat_sub_zero)?;
    let sat_u = ref_core(core, &mut tp, vm.safe_at_unf)?;
    let slt_u = ref_core(core, &mut tp, vm.safe_lt_unf)?;
    let nc_th = ref_core(core, &mut tp, vm.nat_cases)?;
    let lsi_th = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
    let lta_r = ref_core(core, &mut tp, hoare.nat_lt_add_r)?;
    let ltu_unf = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
    let add_sub = ref_core(core, &mut tp, add_sub_h)?;
    let lt_sub = ref_core(core, &mut tp, lt_sub_h)?;
    let lt_suc_or_eq = ref_core(core, &mut tp, lt_suc_or_eq_h)?;
    let lt_imp_le = ref_core(core, &mut tp, vm.nat_lt_imp_le)?;
    let sac_th = ref_core(core, &mut tp, prov.nat_sub_add_cancel)?;
    let le_refl_th = ref_core(core, &mut tp, prov.nat_le_refl)?;
    let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
    let prove_le_add_self = |tp: &mut TheoryProof<'_>, x_tm: TermId, y_tm: TermId| -> Step {
        let lr = tp.inst_term(le_refl_th, vec![(0, nat, x_tm)]);
        let imp = tp.inst_term(le_add_r, vec![(0, nat, x_tm), (1, nat, x_tm), (2, nat, y_tm)]);
        tp.mp(l, imp, lr)
    };

    let prove_num_lt_p64 = |tp: &mut TheoryProof<'_>, x: u64| -> Result<Step, String> {
        let p63 = 1u64 << 63;
        let p63_tm = mk_cf_num(tp.arena_mut(), p63);
        let b0_unf = ref_core(core, tp, num.bit0_unf)?;
        let b0_i = tp.inst_term(b0_unf, vec![(0, nat, p63_tm)]);
        let p64_sum = tp.trans(p64_eq, b0_i);
        let x_tm = mk_cf_num(tp.arena_mut(), x);
        let lt1 = prove_cf_lt(tp, prov, num, x, p63)?;
        let p63_le = prove_le_add_self(tp, p63_tm, p63_tm);
        let p63_2 = mk_nat_add(tp.arena_mut(), p63_tm, p63_tm);
        let ltl_i = tp.inst_term(lt_le_th, vec![(0, nat, x_tm), (1, nat, p63_tm), (2, nat, p63_2)]);
        let lt_sum = tp.mp_many(l, ltl_i, &[lt1, p63_le]);
        let rx = tp.refl(x_tm);
        let rw = tp.app2_eq(lt_c, rx, p64_sum);
        Ok(tp.eq_mp_rev(rw, lt_sum))
    };

    let len_pref68 = prove_bytes_lit_len(core, &mut tp, prov, num, &expected_pkg[..68])?;
    let len_cl40 = prove_bytes_lit_len(core, &mut tp, prov, num, canon_cl_src)?;
    let len_exp_pkg = {
        let lla_raw = ref_core(core, &mut tp, vm.list_len_append)?;
        let lla = tp.inst_type(lla_raw, vec![(0, byte)]);
        let l80 = {
            let s1 = tp.inst_term(lla, vec![(0, bytes, cl_src_lit), (1, bytes, cl_src_lit)]);
            let s2 = tp.app2_eq(add_c, len_cl40, len_cl40);
            let s3 = checker_forge::prove_cf_add(&mut tp, prov, num, 40, 40);
            tp.trans_chain(&[s1, s2, s3])
        };
        let s1 = tp.inst_term(lla, vec![(0, bytes, prefix68_lit), (1, bytes, src_src_tm)]);
        let s2 = tp.app2_eq(add_c, len_pref68, l80);
        let s3 = checker_forge::prove_cf_add(&mut tp, prov, num, 68, 80);
        tp.trans_chain(&[s1, s2, s3])
    };

    let pref68_ctx_eq_cl = {
        let vi = tp.arena_mut().mk_fvar(90, nat);
        let n12 = mk_cf_num(tp.arena_mut(), 12);
        let pred = {
            let idx = mk_nat_add(tp.arena_mut(), n12, vi);
            let n_p = mk_list_nth(tp.arena_mut(), byte, prefix68_lit, idx);
            let s1 = mk_snd(tp.arena_mut(), b, byte, n_p);
            let n_c = mk_list_nth(tp.arena_mut(), byte, cl_src_lit, vi);
            let s2 = mk_snd(tp.arena_mut(), b, byte, n_c);
            let eq = tp.arena_mut().mk_eq_typed(byte, s1, s2);
            mk_lam(tp.arena_mut(), 90, nat, eq)
        };
        let mut cases = Vec::with_capacity(40);
        for i in 0..40usize {
            let add_eq = checker_forge::prove_cf_add(&mut tp, prov, num, 12, i as u64);
            let p_nth =
                prove_bytes_lit_nth_snd(core, &mut tp, prov, num, &expected_pkg[..68], 12 + i)?;
            let c_nth = prove_bytes_lit_nth_snd(core, &mut tp, prov, num, canon_cl_src, i)?;
            let rp = tp.refl(prefix68_lit);
            let n_rw = tp.app2_eq(nth_b, rp, add_eq);
            let s_rw = tp.app_eq(snd_b, n_rw);
            let c_s = tp.sym(c_nth);
            let eq_i = tp.trans_chain(&[s_rw, p_nth, c_s]);
            let i_tm = mk_cf_num(tp.arena_mut(), i as u64);
            let bi = tp.beta(pred, i_tm);
            cases.push(tp.eq_mp_rev(bi, eq_i));
        }
        let all_raw = prove_forall_lt_from_cases(core, &mut tp, bundle, lt_suc_or_eq_h, pred, &cases)?;
        let n40 = mk_cf_num(tp.arena_mut(), 40);
        let lt_i = mk_nat_lt(tp.arena_mut(), vi, n40);
        let a_lt = tp.assume(lt_i);
        let fe = tp.forall_elim(l, all_raw, vi);
        let pi = tp.mp(l, fe, a_lt);
        let bvi = tp.beta(pred, vi);
        let eq_i = tp.eq_mp(bvi, pi);
        let d = tp.disch(l, lt_i, eq_i);
        tp.forall_intro(l, 90, nat, d)
    };

    let len_h_eq = {
        let lh = tp.arena_mut().mk_app(bl_c, vh);
        tp.arena_mut().mk_eq_typed(nat, lh, n128)
    };
    let len_env_le = mk_nat_le(tp.arena_mut(), ro0_tm, max_env);
    let a_lenh = tp.assume(len_h_eq);
    let _a_lenle = tp.assume(len_env_le);

    let n12 = mk_cf_num(tp.arena_mut(), 12);
    let n40 = mk_cf_num(tp.arena_mut(), 40);
    let n68 = mk_cf_num(tp.arena_mut(), 68);
    let n108 = mk_cf_num(tp.arena_mut(), 108);
    let n136 = mk_cf_num(tp.arena_mut(), 136);
    let n148 = mk_cf_num(tp.arena_mut(), 148);
    let n204 = mk_cf_num(tp.arena_mut(), 204);
    let n244 = mk_cf_num(tp.arena_mut(), 244);
    let nz = mk_nat_zero(tp.arena_mut());

    let inv_loop_tm = build_inv_loop_tm(tp.arena_mut(), vp, mem0_tm, prefix68_lit);
    let loop_hdr_tm = mk_cf_num(tp.arena_mut(), loop_hdr_pc as u64);
    let loop_exit_tm = mk_cf_num(tp.arena_mut(), loop_exit_pc as u64);

    // ------------------------------------------------------------------------
    // Step A.1: Prove `C_CF_SAFE P (num loop_hdr_pc) InvLoop (C_PROV_HOLW p)`
    // via `prove_safe_while_ind` (`vm.safe_from_ind`)!
    // ------------------------------------------------------------------------
    let safe_loop = {
        let slt_h = mk_cf_safe_lt(tp.arena_mut(), prog_tm, vf, loop_hdr_tm, inv_loop_tm, prov_p);
        let a_ih = tp.assume(slt_h);
        let inv_app = mk_app3(tp.arena_mut(), inv_loop_tm, vregs, vmem, vro);
        let a_inv_app = tp.assume(inv_app);
        let b_inv = tp.beta_n(inv_loop_tm, &[vregs, vmem, vro]);
        let a_inv = tp.eq_mp(b_inv, a_inv_app);
        let st_hdr = mk_vm_state(tp.arena_mut(), vregs, loop_hdr_tm, vmem, vro);
        let ex_hdr = archive_theories::chkvm::mk_vm_exec_n(tp.arena_mut(), prog_tm, vf, st_hdr);
        let acc_hdr_tm = tp.arena_mut().mk_eq_typed(res_ty, ex_hdr, acc_c);
        let a_acc = tp.assume(acc_hdr_tm);

        let c1_mem = tp.conj_l(l, a_inv);
        let r1 = tp.conj_r(l, a_inv);
        let c2_lenp = tp.conj_l(l, r1);
        let r2 = tp.conj_r(l, r1);
        let c3_pref = tp.conj_l(l, r2);
        let r3 = tp.conj_r(l, r2);
        let c4_remle = tp.conj_l(l, r3);
        let r4 = tp.conj_r(l, r3);
        let c5_ctx = tp.conj_l(l, r4);
        let r5 = tp.conj_r(l, r4);
        let c6_lhs = tp.conj_l(l, r5);
        let r6 = tp.conj_r(l, r5);
        let c7_rhs = tp.conj_l(l, r6);
        let c8_done = tp.conj_r(l, r6);

        let r_rem_num = mk_cf_num(tp.arena_mut(), u64::from(r_rem));
        let r_rem_bv = tp.arena_mut().mk_app(vregs, r_rem_num);
        let r_rem_n = mk_nat_of_bv64(tp.arena_mut(), r_rem_bv);
        let cond_rem0 = tp.arena_mut().mk_eq_typed(nat, r_rem_n, nz);
        let ncond_rem0 = mk_c_not(tp.arena_mut(), cond_rem0);

        let step_hdr = prove_vm_step_at_pc_norm(
            core,
            &mut tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            &prog,
            &mut len_cache,
            loop_hdr_pc,
            vregs,
            vmem,
            vro,
            &[],
        )?;

        // --- Branch 1: Taken (`rem == 0`) -> conclude `p = exp_pkg` -> `C_PROV_HOLW p`! ---
        let pf = mk_nat_pred(tp.arena_mut(), vf);
        let st_exit = mk_vm_state(tp.arena_mut(), vregs, loop_exit_tm, vmem, vro);
        let ex_exit = archive_theories::chkvm::mk_vm_exec_n(tp.arena_mut(), prog_tm, pf, st_exit);
        let acc_exit_tm = tp.arena_mut().mk_eq_typed(res_ty, ex_exit, acc_c);
        let br_exit = {
            let a_r0 = tp.assume(cond_rem0);
            let _a_acc_ex = tp.assume(acc_exit_tm);

            let done40 = {
                let r40 = tp.refl(n40);
                let s1 = tp.app2_eq(sub_c, r40, a_r0);
                let s2 = tp.inst_term(sz_th, vec![(0, nat, n40)]);
                tp.trans(s1, s2)
            };
            let bl_def = {
                let (dh, dc, _) = lookup_const_def_thm(core, C_BYTES_LEN, tp.arena_mut())?;
                tp.ref_thm_concl(dh, dc)
            };
            let r_vp = tp.refl(vp);
            let bl_p_eq_ll = tp.mk_comb(bl_def, r_vp);
            let bl_p_s = tp.sym(bl_p_eq_ll);
            let len_p_eq_148 = tp.trans(bl_p_s, c2_lenp);
            let len_exp_s = tp.sym(len_exp_pkg);
            let len_p_eq_exp = tp.trans(len_p_eq_148, len_exp_s);

            let vj = tp.arena_mut().mk_fvar(45, nat);
            let lp_tm = mk_list_len(tp.arena_mut(), byte, vp);
            let j_lt_lp = mk_nat_lt(tp.arena_mut(), vj, lp_tm);
            let a_jlt = tp.assume(j_lt_lp);
            let rj = tp.refl(vj);
            let rw_148 = tp.app2_eq(lt_c, rj, len_p_eq_148);
            let j_lt_148 = tp.eq_mp(rw_148, a_jlt);

            let p_byte_j = {
                let pb_th = ref_core(core, &mut tp, vm.pack_env_pkg_byte)?;
                let rw_bl = tp.app2_eq(lt_c, rj, bl_p_s);
                let j_lt_bl = tp.eq_mp(rw_bl, a_jlt);
                let pb_i = tp.inst_term(
                    pb_th,
                    vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, vj)],
                );
                let m0_eq = tp.mp_many(l, pb_i, &[a_lenh, j_lt_bl]);
                let a136_j = mk_nat_add(tp.arena_mut(), n136, vj);
                let ra136 = tp.refl(a136_j);
                let m_eq_m0 = tp.mk_comb(c1_mem, ra136);
                tp.trans(m_eq_m0, m0_eq)
            };
            let p_byte_j_s = tp.sym(p_byte_j);

            let lna_l_raw = ref_core(core, &mut tp, vm.list_nth_append_l)?;
            let lna_l = tp.inst_type(lna_l_raw, vec![(0, byte)]);
            let lna_r_raw = ref_core(core, &mut tp, vm.list_nth_append_r)?;
            let lna_r = tp.inst_type(lna_r_raw, vec![(0, byte)]);
            let nlt_le = ref_core(core, &mut tp, prov.nat_not_lt_imp_le)?;
            let j_lt_68 = mk_nat_lt(tp.arena_mut(), vj, n68);
            let nj_lt_68 = mk_c_not(tp.arena_mut(), j_lt_68);

            let exp_j_eq_mem = {
                let b_lt68 = {
                    let aj = tp.assume(j_lt_68);
                    let fe = tp.forall_elim(l, c3_pref, vj);
                    let m_eq_p68 = tp.mp(l, fe, aj);
                    let rw_l68 = tp.app2_eq(lt_c, rj, len_pref68);
                    let j_lt_lp68 = tp.eq_mp_rev(rw_l68, aj);
                    let lna_i = tp.inst_term(
                        lna_l,
                        vec![(0, bytes, prefix68_lit), (1, bytes, src_src_tm), (2, nat, vj)],
                    );
                    let nth_l = tp.mp(l, lna_i, j_lt_lp68);
                    let e_eq = tp.app_eq(snd_b, nth_l);
                    let e_eq_s = tp.sym(e_eq);
                    let done = tp.trans_chain(&[p_byte_j_s, m_eq_p68, e_eq_s]);
                    tp.disch(l, j_lt_68, done)
                };
                let b_ge68 = {
                    let anj = tp.assume(nj_lt_68);
                    let nl_i = tp.inst_term(nlt_le, vec![(0, nat, vj), (1, nat, n68)]);
                    let ge68 = tp.mp(l, nl_i, anj);
                    let j_lt_108 = mk_nat_lt(tp.arena_mut(), vj, n108);
                    let nj_lt_108 = mk_c_not(tp.arena_mut(), j_lt_108);
                    let r_exp = tp.refl(exp_pkg_tm);
                    let r136 = tp.refl(n136);
                    let lp68_s = tp.sym(len_pref68);

                    let b_mid = {
                        let aj108 = tp.assume(j_lt_108);
                        let i_tm = mk_nat_sub(tp.arena_mut(), vj, n68);
                        let ri = tp.refl(i_tm);
                        let sum68_40 = checker_forge::prove_cf_add(&mut tp, prov, num, 68, 40);
                        let rw_s = tp.app2_eq(lt_c, rj, sum68_40);
                        let j_lt_s = tp.eq_mp_rev(rw_s, aj108);
                        let lts_i = tp.inst_term(lt_sub, vec![(0, nat, vj), (1, nat, n68), (2, nat, n40)]);
                        let i_lt_40 = tp.mp_many(l, lts_i, &[j_lt_s, ge68]);
                        let as_i = tp.inst_term(add_sub, vec![(0, nat, n68), (1, nat, vj)]);
                        let j_eq = tp.mp(l, as_i, ge68);
                        let j_eq_s = tp.sym(j_eq);
                        let addr_eq = {
                            let s1 = tp.app2_eq(add_c, r136, j_eq_s);
                            let aa_i = tp.inst_term(aa_th, vec![(0, nat, n136), (1, nat, n68), (2, nat, i_tm)]);
                            let s2 = tp.sym(aa_i);
                            let a136_68 = checker_forge::prove_cf_add(&mut tp, prov, num, 136, 68);
                            let s3 = tp.app2_eq(add_c, a136_68, ri);
                            tp.trans_chain(&[s1, s2, s3])
                        };
                        let rw_d = tp.app2_eq(lt_c, ri, done40);
                        let i_lt_done = tp.eq_mp_rev(rw_d, i_lt_40);
                        let fe8 = tp.forall_elim(l, c8_done, i_tm);
                        let d_i = tp.mp(l, fe8, i_lt_done);
                        let m204_eq_m148 = tp.conj_l(l, d_i);
                        let n12_i = mk_nat_add(tp.arena_mut(), n12, i_tm);
                        let addr148_eq = {
                            let a136_12 = checker_forge::prove_cf_add(&mut tp, prov, num, 136, 12);
                            let a136_12_s = tp.sym(a136_12);
                            let s1 = tp.app2_eq(add_c, a136_12_s, ri);
                            let s2 = tp.inst_term(aa_th, vec![(0, nat, n136), (1, nat, n12), (2, nat, i_tm)]);
                            tp.trans(s1, s2)
                        };
                        let n12_i_lt68 = {
                            let lta_i = tp.inst_term(lta_r, vec![(0, nat, i_tm), (1, nat, n40), (2, nat, n12)]);
                            let s1 = tp.mp(l, lta_i, i_lt_40);
                            let c1 = tp.inst_term(ac_th, vec![(0, nat, i_tm), (1, nat, n12)]);
                            let ac40 = tp.inst_term(ac_th, vec![(0, nat, n40), (1, nat, n12)]);
                            let a12_40 = checker_forge::prove_cf_add(&mut tp, prov, num, 12, 40);
                            let c2 = tp.trans(ac40, a12_40);
                            let rw52 = tp.app2_eq(lt_c, c1, c2);
                            let lt52 = tp.eq_mp(rw52, s1);
                            let le52_68 = prove_cf_le(&mut tp, prov, num, 52, 68)?;
                            let n52 = mk_cf_num(tp.arena_mut(), 52);
                            let ltl_i = tp.inst_term(lt_le_th, vec![(0, nat, n12_i), (1, nat, n52), (2, nat, n68)]);
                            tp.mp_many(l, ltl_i, &[lt52, le52_68])
                        };
                        let m148_rw = tp.app_eq(vmem, addr148_eq);
                        let fe3 = tp.forall_elim(l, c3_pref, n12_i);
                        let m136_eq = tp.mp(l, fe3, n12_i_lt68);
                        let m148_eq_p68 = tp.trans(m148_rw, m136_eq);
                        let fep = tp.forall_elim(l, pref68_ctx_eq_cl, i_tm);
                        let p68_eq_cl = tp.mp(l, fep, i_lt_40);
                        let nth_exp = {
                            let lp_i = tp.app2_eq(add_c, lp68_s, ri);
                            let j_eq_lp = tp.trans(j_eq_s, lp_i);
                            let n1 = tp.app2_eq(nth_b, r_exp, j_eq_lp);
                            let n2 = tp.inst_term(
                                lna_r,
                                vec![(0, bytes, prefix68_lit), (1, bytes, src_src_tm), (2, nat, i_tm)],
                            );
                            let rw40 = tp.app2_eq(lt_c, ri, len_cl40);
                            let i_lt_l40 = tp.eq_mp_rev(rw40, i_lt_40);
                            let lna_i = tp.inst_term(
                                lna_l,
                                vec![(0, bytes, cl_src_lit), (1, bytes, cl_src_lit), (2, nat, i_tm)],
                            );
                            let n3 = tp.mp(l, lna_i, i_lt_l40);
                            let ch = tp.trans_chain(&[n1, n2, n3]);
                            tp.app_eq(snd_b, ch)
                        };
                        let m_addr = tp.app_eq(vmem, addr_eq);
                        let nth_exp_s = tp.sym(nth_exp);
                        let done = tp.trans_chain(&[
                            p_byte_j_s,
                            m_addr,
                            m204_eq_m148,
                            m148_eq_p68,
                            p68_eq_cl,
                            nth_exp_s,
                        ]);
                        tp.disch(l, j_lt_108, done)
                    };
                    let b_hi = {
                        let anj108 = tp.assume(nj_lt_108);
                        let nl108 = tp.inst_term(nlt_le, vec![(0, nat, vj), (1, nat, n108)]);
                        let ge108 = tp.mp(l, nl108, anj108);
                        let i_tm = mk_nat_sub(tp.arena_mut(), vj, n108);
                        let ri = tp.refl(i_tm);
                        let sum108_40 = checker_forge::prove_cf_add(&mut tp, prov, num, 108, 40);
                        let rw_s = tp.app2_eq(lt_c, rj, sum108_40);
                        let j_lt_s = tp.eq_mp_rev(rw_s, j_lt_148);
                        let lts_i = tp.inst_term(lt_sub, vec![(0, nat, vj), (1, nat, n108), (2, nat, n40)]);
                        let i_lt_40 = tp.mp_many(l, lts_i, &[j_lt_s, ge108]);
                        let as_i = tp.inst_term(add_sub, vec![(0, nat, n108), (1, nat, vj)]);
                        let j_eq = tp.mp(l, as_i, ge108);
                        let j_eq_s = tp.sym(j_eq);
                        let addr_eq = {
                            let s1 = tp.app2_eq(add_c, r136, j_eq_s);
                            let aa_i = tp.inst_term(aa_th, vec![(0, nat, n136), (1, nat, n108), (2, nat, i_tm)]);
                            let s2 = tp.sym(aa_i);
                            let a136_108 = checker_forge::prove_cf_add(&mut tp, prov, num, 136, 108);
                            let s3 = tp.app2_eq(add_c, a136_108, ri);
                            tp.trans_chain(&[s1, s2, s3])
                        };
                        let rw_d = tp.app2_eq(lt_c, ri, done40);
                        let i_lt_done = tp.eq_mp_rev(rw_d, i_lt_40);
                        let fe8 = tp.forall_elim(l, c8_done, i_tm);
                        let d_i = tp.mp(l, fe8, i_lt_done);
                        let m244_eq_m148 = tp.conj_r(l, d_i);
                        let n12_i = mk_nat_add(tp.arena_mut(), n12, i_tm);
                        let addr148_eq = {
                            let a136_12 = checker_forge::prove_cf_add(&mut tp, prov, num, 136, 12);
                            let a136_12_s = tp.sym(a136_12);
                            let s1 = tp.app2_eq(add_c, a136_12_s, ri);
                            let s2 = tp.inst_term(aa_th, vec![(0, nat, n136), (1, nat, n12), (2, nat, i_tm)]);
                            tp.trans(s1, s2)
                        };
                        let n12_i_lt68 = {
                            let lta_i = tp.inst_term(lta_r, vec![(0, nat, i_tm), (1, nat, n40), (2, nat, n12)]);
                            let s1 = tp.mp(l, lta_i, i_lt_40);
                            let c1 = tp.inst_term(ac_th, vec![(0, nat, i_tm), (1, nat, n12)]);
                            let ac40 = tp.inst_term(ac_th, vec![(0, nat, n40), (1, nat, n12)]);
                            let a12_40 = checker_forge::prove_cf_add(&mut tp, prov, num, 12, 40);
                            let c2 = tp.trans(ac40, a12_40);
                            let rw52 = tp.app2_eq(lt_c, c1, c2);
                            let lt52 = tp.eq_mp(rw52, s1);
                            let le52_68 = prove_cf_le(&mut tp, prov, num, 52, 68)?;
                            let n52 = mk_cf_num(tp.arena_mut(), 52);
                            let ltl_i = tp.inst_term(lt_le_th, vec![(0, nat, n12_i), (1, nat, n52), (2, nat, n68)]);
                            tp.mp_many(l, ltl_i, &[lt52, le52_68])
                        };
                        let m148_rw = tp.app_eq(vmem, addr148_eq);
                        let fe3 = tp.forall_elim(l, c3_pref, n12_i);
                        let m136_eq = tp.mp(l, fe3, n12_i_lt68);
                        let m148_eq_p68 = tp.trans(m148_rw, m136_eq);
                        let fep = tp.forall_elim(l, pref68_ctx_eq_cl, i_tm);
                        let p68_eq_cl = tp.mp(l, fep, i_lt_40);
                        let nth_exp = {
                            let s40i = mk_nat_add(tp.arena_mut(), n40, i_tm);
                            let r_40i = tp.refl(s40i);
                            let j_eq_68_40i = {
                                let a68_40 = checker_forge::prove_cf_add(&mut tp, prov, num, 68, 40);
                                let a68_40_s = tp.sym(a68_40);
                                let s1 = tp.app2_eq(add_c, a68_40_s, ri);
                                let s2 = tp.inst_term(aa_th, vec![(0, nat, n68), (1, nat, n40), (2, nat, i_tm)]);
                                let s3 = tp.app2_eq(add_c, lp68_s, r_40i);
                                tp.trans_chain(&[j_eq_s, s1, s2, s3])
                            };
                            let n1 = tp.app2_eq(nth_b, r_exp, j_eq_68_40i);
                            let n2 = tp.inst_term(
                                lna_r,
                                vec![(0, bytes, prefix68_lit), (1, bytes, src_src_tm), (2, nat, s40i)],
                            );
                            let lcl40_s = tp.sym(len_cl40);
                            let s40i_eq = tp.app2_eq(add_c, lcl40_s, ri);
                            let r_ss = tp.refl(src_src_tm);
                            let n3 = tp.app2_eq(nth_b, r_ss, s40i_eq);
                            let n4 = tp.inst_term(
                                lna_r,
                                vec![(0, bytes, cl_src_lit), (1, bytes, cl_src_lit), (2, nat, i_tm)],
                            );
                            let ch = tp.trans_chain(&[n1, n2, n3, n4]);
                            tp.app_eq(snd_b, ch)
                        };
                        let m_addr = tp.app_eq(vmem, addr_eq);
                        let nth_exp_s = tp.sym(nth_exp);
                        let done = tp.trans_chain(&[
                            p_byte_j_s,
                            m_addr,
                            m244_eq_m148,
                            m148_eq_p68,
                            p68_eq_cl,
                            nth_exp_s,
                        ]);
                        tp.disch(l, nj_lt_108, done)
                    };
                    let g = cases_on_prop(&mut tp, l, j_lt_108, b_mid, b_hi);
                    tp.disch(l, nj_lt_68, g)
                };
                cases_on_prop(&mut tp, l, j_lt_68, b_lt68, b_ge68)
            };
            let dj = tp.disch(l, j_lt_lp, exp_j_eq_mem);
            let all_j = tp.forall_intro(l, 45, nat, dj);
            let ext_th = ref_core(core, &mut tp, hoare.bytes_eq_of_snd_nth)?;
            let ext_i = tp.inst_term(ext_th, vec![(0, bytes, vp), (1, bytes, exp_pkg_tm)]);
            let p_eq_exp = tp.mp_many(l, ext_i, &[len_p_eq_exp, all_j]);
            let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
            let rw_p = tp.app_eq(prov_c, p_eq_exp);
            let prov_p_th = tp.eq_mp_rev(rw_p, p_exp_th);
            tp.disch_many(l, &[cond_rem0, acc_exit_tm], prov_p_th)
        };

        // --- Branch 2: Fallthrough (`~(rem == 0)`) -> execute loop body -> call IH! ---
        let body_start_pc = usize::from(compiled_loop.body_start_pc);
        let body_start_tm = mk_cf_num(tp.arena_mut(), body_start_pc as u64);
        let st_body0 = mk_vm_state(tp.arena_mut(), vregs, body_start_tm, vmem, vro);
        let ex_body0 = archive_theories::chkvm::mk_vm_exec_n(tp.arena_mut(), prog_tm, pf, st_body0);
        let acc_body0_tm = tp.arena_mut().mk_eq_typed(res_ty, ex_body0, acc_c);
        let br_body = {
            let a_nr0 = tp.assume(ncond_rem0);
            let a_acc_b0 = tp.assume(acc_body0_tm);

            let vm_loop = tp.arena_mut().mk_fvar(48, nat);
            let br_r0 = {
                let a0 = tp.assume(cond_rem0);
                let fls = tp.not_elim(l, a_nr0, a0);
                let g = tp.false_elim(l, fls, prov_p);
                tp.disch(l, cond_rem0, g)
            };
            let sm_tm = mk_nat_suc(tp.arena_mut(), vm_loop);
            let rem_eq_sm_tm = tp.arena_mut().mk_eq_typed(nat, r_rem_n, sm_tm);
            let br_rsm = {
                let a_rsm = tp.assume(rem_eq_sm_tm);
                let r40 = tp.refl(n40);
                let rw_le = tp.app2_eq(le_c, a_rsm, r40);
                let sm_le_40 = tp.eq_mp(rw_le, c4_remle);
                let ltu_i = tp.inst_term(ltu_unf, vec![(0, nat, vm_loop), (1, nat, n40)]);
                let m_lt_40 = tp.eq_mp_rev(ltu_i, sm_le_40);

                let idx_tm = mk_nat_sub(tp.arena_mut(), n40, sm_tm);
                let idx_plus_sm = {
                    let as_i = tp.inst_term(add_sub, vec![(0, nat, sm_tm), (1, nat, n40)]);
                    let s1 = tp.mp(l, as_i, sm_le_40);
                    let ac_i = tp.inst_term(ac_th, vec![(0, nat, idx_tm), (1, nat, sm_tm)]);
                    tp.trans(ac_i, s1)
                };
                let idx_lt_40 = {
                    let s1 = tp.inst_term(asr_th, vec![(0, nat, idx_tm), (1, nat, vm_loop)]);
                    let s1_s = tp.sym(s1);
                    let s2 = tp.trans(s1_s, idx_plus_sm);
                    let s3 = tp.inst_term(as_th, vec![(0, nat, idx_tm), (1, nat, vm_loop)]);
                    let s32 = tp.trans(s3, s2);
                    let si = mk_nat_suc(tp.arena_mut(), idx_tm);
                    let rsi = tp.refl(si);
                    let si_le = prove_le_add_self(&mut tp, si, vm_loop);
                    let rw = tp.app2_eq(le_c, rsi, s32);
                    let si_le_40 = tp.eq_mp(rw, si_le);
                    let ltu_idx = tp.inst_term(ltu_unf, vec![(0, nat, idx_tm), (1, nat, n40)]);
                    tp.eq_mp_rev(ltu_idx, si_le_40)
                };

                let derive_ptr_eq = |tp: &mut TheoryProof<'_>,
                                     ptr_sum_eq: Step,
                                     base_val: u64|
                 -> Result<Step, String> {
                    let base_tm = mk_cf_num(tp.arena_mut(), base_val);
                    let (_, lhs_s, _) = dest_eq_res(tp, ptr_sum_eq.concl, "ptr_sum")?;
                    let (a_p, _) = dest_app_res(tp, lhs_s, "ptr_sum a")?;
                    let (_, ptr_tm) = dest_app_res(tp, a_p, "ptr_sum p")?;
                    let sum_b40 = checker_forge::prove_cf_add(tp, prov, num, base_val, 40);
                    let r_ptr = tp.refl(ptr_tm);
                    let a_rsm_s = tp.sym(a_rsm);
                    let p_sm_1 = tp.app2_eq(add_c, r_ptr, a_rsm_s);
                    let p_sm = tp.trans(p_sm_1, ptr_sum_eq);
                    let rb = tp.refl(base_tm);
                    let sum_b40_s = tp.sym(sum_b40);
                    let idx_sm_s = tp.sym(idx_plus_sm);
                    let a_b_idx = tp.app2_eq(add_c, rb, idx_sm_s);
                    let aa_i = tp.inst_term(aa_th, vec![(0, nat, base_tm), (1, nat, idx_tm), (2, nat, sm_tm)]);
                    let aa_s = tp.sym(aa_i);
                    let r_sm = tp.trans_chain(&[sum_b40_s, a_b_idx, aa_s]);
                    let b_idx = mk_nat_add(tp.arena_mut(), base_tm, idx_tm);
                    let ac1 = tp.inst_term(ac_th, vec![(0, nat, sm_tm), (1, nat, ptr_tm)]);
                    let ac2 = tp.inst_term(ac_th, vec![(0, nat, b_idx), (1, nat, sm_tm)]);
                    let eq_both = tp.trans_chain(&[ac1, p_sm, r_sm, ac2]);
                    let acl_i = tp.inst_term(acl_th, vec![(0, nat, sm_tm), (1, nat, ptr_tm), (2, nat, b_idx)]);
                    Ok(tp.mp(l, acl_i, eq_both))
                };
                let ctx_eq_base = derive_ptr_eq(&mut tp, c5_ctx, 148)?;
                let lhs_eq_base = derive_ptr_eq(&mut tp, c6_lhs, 204)?;
                let rhs_eq_base = derive_ptr_eq(&mut tp, c7_rhs, 244)?;

                let backedge_pc = usize::from(compiled_loop.backedge_pc);
                let mut cur_f = pf;
                let plt_i = tp.inst_term(plt_th, vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, st_ty, st_hdr)]);
                let mut cur_f_lt = tp.mp(l, plt_i, a_acc);
                let mut cur_regs = vregs;
                let mut cur_acc = a_acc_b0;

                let mut r_vals: [Option<Step>; 16] = [None; 16];
                r_vals[usize::from(r_ctx)] = Some(ctx_eq_base);
                r_vals[usize::from(r_lhs)] = Some(lhs_eq_base);
                r_vals[usize::from(r_rhs)] = Some(rhs_eq_base);
                r_vals[usize::from(r_rem)] = Some(a_rsm);

                let mut learned_eq_bytes: Vec<Step> = Vec::new();
                let mut cur_pc = body_start_pc;
                while cur_pc <= backedge_pc {
                    let word = compiled
                        .instr_at(cur_pc)
                        .ok_or_else(|| format!("loop body missing pc {cur_pc}"))?;
                    let [op, dst, fa, fb] = word;
                    let cur_pc_tm = mk_cf_num(tp.arena_mut(), cur_pc as u64);
                    let cur_st = mk_vm_state(tp.arena_mut(), cur_regs, cur_pc_tm, vmem, vro);
                    let step_f_lt = |tp: &mut TheoryProof<'_>,
                                     f_prev: TermId,
                                     f_prev_lt: Step,
                                     acc_prev: Step,
                                     st_prev: TermId|
                     -> (TermId, Step) {
                        let next_f = mk_nat_pred(tp.arena_mut(), f_prev);
                        let p_i = tp.inst_term(
                            plt_th,
                            vec![(0, prog_ty, prog_tm), (1, nat, f_prev), (2, st_ty, st_prev)],
                        );
                        let p_lt = tp.mp(l, p_i, acc_prev);
                        let lt_i = tp.inst_term(lt_tr_th, vec![(0, nat, next_f), (1, nat, f_prev), (2, nat, vf)]);
                        let next_lt = tp.mp_many(l, lt_i, &[p_lt, f_prev_lt]);
                        (next_f, next_lt)
                    };

                    match op {
                        OP_CONST => {
                            let reg = dst & 0x0f;
                            let imm = u64::from(u16::from_le_bytes([fa, fb]));
                            let st_eq = prove_vm_step_at_pc_norm(
                                core,
                                &mut tp,
                                &bundle.chkvm,
                                num,
                                &bundle.steps,
                                &prog,
                                &mut len_cache,
                                cur_pc,
                                cur_regs,
                                vmem,
                                vro,
                                &[],
                            )?;
                            let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "loop const")?;
                            let (_, st2) = dest_app_res(&tp, rhs, "loop const st2")?;
                            let (p1, _) = dest_app_res(&tp, st2, "loop const nr")?;
                            let (_, nr) = dest_app_res(&tp, p1, "loop const nr2")?;
                            let (_, val_bv) = dest_app_res(&tp, nr, "const val_bv")?;
                            let (nf, nflt) = step_f_lt(&mut tp, cur_f, cur_f_lt, cur_acc, cur_st);
                            let scd_i = tp.inst_term(
                                scd_th,
                                vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                            );
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(reg));
                            let val_nat_eq = prove_cf_mul(&mut tp, prov, num, imm, 1);
                            let new_reg_eq = {
                                let rs = tp.inst_term(
                                    rseq_th,
                                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                                );
                                let r1 = tp.app_eq(rep_c, rs);
                                let b_eq = tp.app_eq(bv_c, val_nat_eq);
                                let r2 = tp.app_eq(rep_c, b_eq);
                                let r3 = prove_bv64_of_num_id(core, &mut tp, bundle, imm)?;
                                tp.trans_chain(&[r1, r2, r3])
                            };
                            update_other_regs(&mut tp, prov, num, rsne_th, cur_regs, reg, val_bv, &mut r_vals)?;
                            r_vals[usize::from(reg)] = Some(new_reg_eq);
                            cur_f = nf;
                            cur_f_lt = nflt;
                            cur_regs = nr;
                            cur_acc = nacc;
                            cur_pc += 1;
                        }
                        OP_LOAD8 => {
                            let base_val = if fa == r_ctx {
                                148u64
                            } else if fa == r_lhs {
                                204u64
                            } else {
                                244u64
                            };
                            let base_tm = mk_cf_num(tp.arena_mut(), base_val);
                            let ptr_eq = r_vals[usize::from(fa)].ok_or("missing loop ptr")?;
                            let b_idx = mk_nat_add(tp.arena_mut(), base_tm, idx_tm);
                            let ea_eq = {
                                let rnz = tp.refl(nz);
                                let s1 = tp.app2_eq(add_c, ptr_eq, rnz);
                                let s2 = tp.inst_term(azr_th, vec![(0, nat, b_idx)]);
                                tp.trans(s1, s2)
                            };
                            let inb_th = {
                                let lta_i = tp.inst_term(lta_r, vec![(0, nat, idx_tm), (1, nat, n40), (2, nat, base_tm)]);
                                let lt1 = tp.mp(l, lta_i, idx_lt_40);
                                let c1 = tp.inst_term(ac_th, vec![(0, nat, idx_tm), (1, nat, base_tm)]);
                                let ac40 = tp.inst_term(ac_th, vec![(0, nat, n40), (1, nat, base_tm)]);
                                let ab40 = checker_forge::prove_cf_add(&mut tp, prov, num, base_val, 40);
                                let c2 = tp.trans(ac40, ab40);
                                let rw1 = tp.app2_eq(lt_c, c1, c2);
                                let b_idx_lt = tp.eq_mp(rw1, lt1);
                                let lim_tm = mk_cf_num(tp.arena_mut(), base_val + 40);
                                let n1_num = mk_cf_num(tp.arena_mut(), 1);
                                let lta2 = tp.inst_term(lta_r, vec![(0, nat, b_idx), (1, nat, lim_tm), (2, nat, n1_num)]);
                                let end_lt = tp.mp(l, lta2, b_idx_lt);
                                let b_idx_1 = mk_nat_add(tp.arena_mut(), b_idx, n1_num);
                                let r_b1 = tp.refl(b_idx_1);
                                let a40_1 = checker_forge::prove_cf_add(&mut tp, prov, num, base_val + 40, 1);
                                let rw2 = tp.app2_eq(lt_c, r_b1, a40_1);
                                let end_lt_num = tp.eq_mp(rw2, end_lt);
                                let le_cap = prove_cf_le(&mut tp, prov, num, base_val + 41, VM_MEM_BYTES as u64)?;
                                let lim1_tm = mk_cf_num(tp.arena_mut(), base_val + 41);
                                let cap_n = mk_cf_num(tp.arena_mut(), VM_MEM_BYTES as u64);
                                let ltl_i = tp.inst_term(lt_le_th, vec![(0, nat, b_idx_1), (1, nat, lim1_tm), (2, nat, cap_n)]);
                                let end_lt_cap = tp.mp_many(l, ltl_i, &[end_lt_num, le_cap]);
                                let lil_i = tp.inst_term(lt_imp_le, vec![(0, nat, b_idx_1), (1, nat, cap_n)]);
                                let end_le_cap = tp.mp(l, lil_i, end_lt_cap);
                                let rn1 = tp.refl(n1_num);
                                let ea1_eq = tp.app2_eq(add_c, ea_eq, rn1);
                                let rw3 = tp.app2_eq(le_c, ea1_eq, vmmem_eq);
                                tp.eq_mp_rev(rw3, end_le_cap)
                            };
                            let st_eq = prove_vm_step_at_pc_norm(
                                core,
                                &mut tp,
                                &bundle.chkvm,
                                num,
                                &bundle.steps,
                                &prog,
                                &mut len_cache,
                                cur_pc,
                                cur_regs,
                                vmem,
                                vro,
                                &[inb_th],
                            )?;
                            let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "loop ld8")?;
                            let (_, st2) = dest_app_res(&tp, rhs, "loop ld8 st2")?;
                            let (p1, _) = dest_app_res(&tp, st2, "loop ld8 nr")?;
                            let (_, nr) = dest_app_res(&tp, p1, "loop ld8 nr2")?;
                            let (_, val_bv) = dest_app_res(&tp, nr, "loop ld8 val_bv")?;
                            let (nf, nflt) = step_f_lt(&mut tp, cur_f, cur_f_lt, cur_acc, cur_st);
                            let scd_i = tp.inst_term(
                                scd_th,
                                vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                            );
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let new_reg_eq = {
                                let rs = tp.inst_term(
                                    rseq_th,
                                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                                );
                                let r1 = tp.app_eq(rep_c, rs);
                                let ld8_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD8);
                                let rm = tp.refl(vmem);
                                let l8_rw = tp.app2_eq(ld8_c, rm, ea_eq);
                                let u8 = ref_core(core, &mut tp, vm.mem_load8_unf)?;
                                let u8_i = tp.inst_term(u8, vec![(0, mem_ty, vmem), (1, nat, b_idx)]);
                                let l8_btn = tp.trans(l8_rw, u8_i);
                                let m_at = tp.arena_mut().mk_app(vmem, b_idx);
                                let btn_tm = archive_theories::prov_holw_v2::mk_byte_to_nat(tp.arena_mut(), m_at);
                                let blt = ref_core(core, &mut tp, hoare.byte_to_nat_lt256)?;
                                let lt256 = tp.inst_term(blt, vec![(0, byte, m_at)]);
                                let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
                                let r_btn = tp.refl(btn_tm);
                                let rw256 = tp.app2_eq(lt_c, r_btn, p8_eq);
                                let lt256_n = tp.eq_mp(rw256, lt256);
                                let n256 = mk_cf_num(tp.arena_mut(), 256);
                                let p64_c = tp.arena_mut().mk_const0(C_POW2_64);
                                let n256_lt = prove_num_lt_p64(&mut tp, 256)?;
                                let ltr_i = tp.inst_term(lt_tr_th, vec![(0, nat, btn_tm), (1, nat, n256), (2, nat, p64_c)]);
                                let lt_p64 = tp.mp_many(l, ltr_i, &[lt256_n, n256_lt]);
                                let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, btn_tm)]);
                                let rep_id = tp.mp(l, rep_i, lt_p64);
                                let b_eq = tp.app_eq(bv_c, l8_btn);
                                let r2 = tp.app_eq(rep_c, b_eq);
                                tp.trans_chain(&[r1, r2, rep_id])
                            };
                            update_other_regs(&mut tp, prov, num, rsne_th, cur_regs, dst, val_bv, &mut r_vals)?;
                            r_vals[usize::from(dst)] = Some(new_reg_eq);
                            cur_f = nf;
                            cur_f_lt = nflt;
                            cur_regs = nr;
                            cur_acc = nacc;
                            cur_pc += 1;
                        }
                        OP_EQ => {
                            let ra_eq = r_vals[usize::from(fa)].ok_or("loop eq missing ra")?;
                            let rb_eq = r_vals[usize::from(fb)].ok_or("loop eq missing rb")?;
                            let st_eq = prove_vm_step_at_pc_norm(
                                core,
                                &mut tp,
                                &bundle.chkvm,
                                num,
                                &bundle.steps,
                                &prog,
                                &mut len_cache,
                                cur_pc,
                                cur_regs,
                                vmem,
                                vro,
                                &[],
                            )?;
                            let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "loop eq")?;
                            let (_, st2) = dest_app_res(&tp, rhs, "loop eq st2")?;
                            let (p1, _) = dest_app_res(&tp, st2, "loop eq nr")?;
                            let (_, nr) = dest_app_res(&tp, p1, "loop eq nr2")?;
                            let (_, val_bv) = dest_app_res(&tp, nr, "loop eq val_bv")?;
                            let (nf, nflt) = step_f_lt(&mut tp, cur_f, cur_f_lt, cur_acc, cur_st);
                            let scd_i = tp.inst_term(
                                scd_th,
                                vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                            );
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let new_reg_eq = {
                                let rs = tp.inst_term(
                                    rseq_th,
                                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                                );
                                let r1 = tp.app_eq(rep_c, rs);
                                let cond_c = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![nat]);
                                let n1_u = mk_nat_suc(tp.arena_mut(), nz);
                                let eq_ab = tp.app2_eq(eq_nat_c, ra_eq, rb_eq);
                                let rn1 = tp.refl(n1_u);
                                let rnz = tp.refl(nz);
                                let rw = tp.app_many_eq(cond_c, &[eq_ab, rn1, rnz]);
                                let b_rw = tp.app_eq(bv_c, rw);
                                let r2 = tp.app_eq(rep_c, b_rw);
                                tp.trans(r1, r2)
                            };
                            update_other_regs(&mut tp, prov, num, rsne_th, cur_regs, dst, val_bv, &mut r_vals)?;
                            r_vals[usize::from(dst)] = Some(new_reg_eq);
                            cur_f = nf;
                            cur_f_lt = nflt;
                            cur_regs = nr;
                            cur_acc = nacc;
                            cur_pc += 1;
                        }
                        OP_JZ => {
                            let target = usize::from(u16::from_le_bytes([fa, fb]));
                            if target != pc_reject {
                                return Err(format!("unexpected loop JZ target {target}"));
                            }
                            let st_eq = prove_vm_step_at_pc_norm(
                                core,
                                &mut tp,
                                &bundle.chkvm,
                                num,
                                &bundle.steps,
                                &prog,
                                &mut len_cache,
                                cur_pc,
                                cur_regs,
                                vmem,
                                vro,
                                &[],
                            )?;
                            let sink_eq = prove_vm_step_at_pc_norm(
                                core,
                                &mut tp,
                                &bundle.chkvm,
                                num,
                                &bundle.steps,
                                &prog,
                                &mut len_cache,
                                pc_reject,
                                cur_regs,
                                vmem,
                                vro,
                                &[],
                            )?;
                            let rc_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let rc_bv = tp.arena_mut().mk_app(cur_regs, rc_tm);
                            let rc_n = mk_nat_of_bv64(tp.arena_mut(), rc_bv);
                            let cond_tm = tp.arena_mut().mk_eq_typed(nat, rc_n, nz);
                            let rej_c = tp.arena_mut().mk_const0(C_VM_REJECT);
                            let (nf, nflt) = step_f_lt(&mut tp, cur_f, cur_f_lt, cur_acc, cur_st);
                            let rej_pc_tm = mk_cf_num(tp.arena_mut(), pc_reject as u64);
                            let next_pc_tm = mk_cf_num(tp.arena_mut(), (cur_pc + 1) as u64);
                            let jzg_i = tp.inst_term(
                                jzg_th,
                                vec![
                                    (0, prog_ty, prog_tm),
                                    (1, nat, cur_f),
                                    (2, regs_ty, cur_regs),
                                    (3, nat, cur_pc_tm),
                                    (4, nat, rej_pc_tm),
                                    (5, nat, next_pc_tm),
                                    (6, mem_ty, vmem),
                                    (7, nat, vro),
                                    (8, b, cond_tm),
                                    (9, res_ty, rej_c),
                                ],
                            );
                            let guard_cj = tp.mp_many(l, jzg_i, &[st_eq, sink_eq, rej_ne, cur_acc]);
                            let ncond = tp.conj_l(l, guard_cj);
                            let nacc = tp.conj_r(l, guard_cj);
                            let rc_eq = r_vals[usize::from(dst)].ok_or("loop jz missing rc")?;
                            let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
                            let rnz = tp.refl(nz);
                            let eq_rw = tp.app2_eq(eq_nat_c, rc_eq, rnz);
                            let n_rw = tp.app_eq(not_c, eq_rw);
                            let ncond_rw = tp.eq_mp(n_rw, ncond);
                            let (_, _, cond_rhs) = dest_eq_res(&tp, rc_eq.concl, "loop jz cond_rhs")?;
                            let (_, bv_inner) = dest_app_res(&tp, cond_rhs, "loop jz bv")?;
                            let (_, cond_inner) = dest_app_res(&tp, bv_inner, "loop jz ci")?;
                            let (cp1, _) = dest_app_res(&tp, cond_inner, "loop jz cp1")?;
                            let (cp2, _) = dest_app_res(&tp, cp1, "loop jz cp2")?;
                            let (_, eq_prop) = dest_app_res(&tp, cp2, "loop jz prop")?;
                            let c01_i = tp.inst_term(c01_th, vec![(0, b, eq_prop)]);
                            let eq_btn = tp.mp(l, c01_i, ncond_rw);
                            let (_, btn_a, btn_b) = dest_eq_res(&tp, eq_btn.concl, "btn eq")?;
                            let (_, byte_a) = dest_app_res(&tp, btn_a, "byte_a")?;
                            let (_, byte_b) = dest_app_res(&tp, btn_b, "byte_b")?;
                            let binj = ref_core(core, &mut tp, hoare.byte_to_nat_inj)?;
                            let binj_i = tp.inst_term(binj, vec![(0, byte, byte_a), (1, byte, byte_b)]);
                            let byte_eq = tp.mp(l, binj_i, eq_btn);
                            learned_eq_bytes.push(tp.sym(byte_eq));
                            cur_f = nf;
                            cur_f_lt = nflt;
                            cur_acc = nacc;
                            cur_pc += 1;
                        }
                        OP_ADD => {
                            let base_val = if dst == r_ctx {
                                148u64
                            } else if dst == r_lhs {
                                204u64
                            } else {
                                244u64
                            };
                            let base_tm = mk_cf_num(tp.arena_mut(), base_val);
                            let ra_eq = r_vals[usize::from(fa)].ok_or("loop add ra")?;
                            let rb_eq = r_vals[usize::from(fb)].ok_or("loop add rb")?;
                            let st_eq = prove_vm_step_at_pc_norm(
                                core,
                                &mut tp,
                                &bundle.chkvm,
                                num,
                                &bundle.steps,
                                &prog,
                                &mut len_cache,
                                cur_pc,
                                cur_regs,
                                vmem,
                                vro,
                                &[],
                            )?;
                            let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "loop add")?;
                            let (_, st2) = dest_app_res(&tp, rhs, "loop add st2")?;
                            let (p1, _) = dest_app_res(&tp, st2, "loop add nr")?;
                            let (_, nr) = dest_app_res(&tp, p1, "loop add nr2")?;
                            let (_, val_bv) = dest_app_res(&tp, nr, "loop add val_bv")?;
                            let (nf, nflt) = step_f_lt(&mut tp, cur_f, cur_f_lt, cur_acc, cur_st);
                            let scd_i = tp.inst_term(
                                scd_th,
                                vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                            );
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                            let b_idx = mk_nat_add(tp.arena_mut(), base_tm, idx_tm);
                            let si = mk_nat_suc(tp.arena_mut(), idx_tm);
                            let b_sidx = mk_nat_add(tp.arena_mut(), base_tm, si);
                            let sum_eq = {
                                let u1_raw = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                                let u1 = tp.sym(u1_raw);
                                let rb_u = tp.trans(rb_eq, u1);
                                let s1 = tp.app2_eq(add_c, ra_eq, rb_u);
                                let s2 = tp.inst_term(asr_th, vec![(0, nat, b_idx), (1, nat, nz)]);
                                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                                let azr_i = tp.inst_term(azr_th, vec![(0, nat, b_idx)]);
                                let s3 = tp.app_eq(suc_c, azr_i);
                                let asr_b = tp.inst_term(asr_th, vec![(0, nat, base_tm), (1, nat, idx_tm)]);
                                let s4 = tp.sym(asr_b);
                                tp.trans_chain(&[s1, s2, s3, s4])
                            };
                            let b_sidx_lt_p64 = {
                                let ltu_i = tp.inst_term(ltu_unf, vec![(0, nat, idx_tm), (1, nat, n40)]);
                                let si_le40 = tp.eq_mp(ltu_i, idx_lt_40);
                                let lsi_i = tp.inst_term(lsi_th, vec![(0, nat, si), (1, nat, n40)]);
                                let s_lt41 = tp.eq_mp_rev(lsi_i, si_le40);
                                let rsi = tp.refl(si);
                                let s40 = prove_cf_suc(&mut tp, prov, num, 40);
                                let rw41 = tp.app2_eq(lt_c, rsi, s40);
                                let s_lt41_n = tp.eq_mp(rw41, s_lt41);
                                let n41 = mk_cf_num(tp.arena_mut(), 41);
                                let lta_i = tp.inst_term(lta_r, vec![(0, nat, si), (1, nat, n41), (2, nat, base_tm)]);
                                let lt1 = tp.mp(l, lta_i, s_lt41_n);
                                let c1 = tp.inst_term(ac_th, vec![(0, nat, si), (1, nat, base_tm)]);
                                let ac41 = tp.inst_term(ac_th, vec![(0, nat, n41), (1, nat, base_tm)]);
                                let ab41 = checker_forge::prove_cf_add(&mut tp, prov, num, base_val, 41);
                                let c2 = tp.trans(ac41, ab41);
                                let rw_lim = tp.app2_eq(lt_c, c1, c2);
                                let lt_lim = tp.eq_mp(rw_lim, lt1);
                                let lim = mk_cf_num(tp.arena_mut(), base_val + 41);
                                let p64_c = tp.arena_mut().mk_const0(C_POW2_64);
                                let lim_lt = prove_num_lt_p64(&mut tp, base_val + 41)?;
                                let ltr_i = tp.inst_term(lt_tr_th, vec![(0, nat, b_sidx), (1, nat, lim), (2, nat, p64_c)]);
                                tp.mp_many(l, ltr_i, &[lt_lim, lim_lt])
                            };
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let new_reg_eq = {
                                let rs = tp.inst_term(
                                    rseq_th,
                                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                                );
                                let r1 = tp.app_eq(rep_c, rs);
                                let b_eq = tp.app_eq(bv_c, sum_eq);
                                let r2 = tp.app_eq(rep_c, b_eq);
                                let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, b_sidx)]);
                                let r3 = tp.mp(l, rep_i, b_sidx_lt_p64);
                                tp.trans_chain(&[r1, r2, r3])
                            };
                            update_other_regs(&mut tp, prov, num, rsne_th, cur_regs, dst, val_bv, &mut r_vals)?;
                            r_vals[usize::from(dst)] = Some(new_reg_eq);
                            cur_f = nf;
                            cur_f_lt = nflt;
                            cur_regs = nr;
                            cur_acc = nacc;
                            cur_pc += 1;
                        }
                        OP_SUB => {
                            let ra_eq = r_vals[usize::from(fa)].ok_or("loop sub ra")?;
                            let rb_eq = r_vals[usize::from(fb)].ok_or("loop sub rb")?;
                            let st_eq = prove_vm_step_at_pc_norm(
                                core,
                                &mut tp,
                                &bundle.chkvm,
                                num,
                                &bundle.steps,
                                &prog,
                                &mut len_cache,
                                cur_pc,
                                cur_regs,
                                vmem,
                                vro,
                                &[],
                            )?;
                            let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "loop sub")?;
                            let (_, st2) = dest_app_res(&tp, rhs, "loop sub st2")?;
                            let (p1, _) = dest_app_res(&tp, st2, "loop sub nr")?;
                            let (_, nr) = dest_app_res(&tp, p1, "loop sub nr2")?;
                            let (_, val_bv) = dest_app_res(&tp, nr, "loop sub val_bv")?;
                            let (nf, nflt) = step_f_lt(&mut tp, cur_f, cur_f_lt, cur_acc, cur_st);
                            let scd_i = tp.inst_term(
                                scd_th,
                                vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                            );
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                            let p64_c = tp.arena_mut().mk_const0(C_POW2_64);
                            let n40_lt = prove_num_lt_p64(&mut tp, 40)?;
                            let ltr_i = tp.inst_term(lt_tr_th, vec![(0, nat, vm_loop), (1, nat, n40), (2, nat, p64_c)]);
                            let m_lt_p64 = tp.mp_many(l, ltr_i, &[m_lt_40, n40_lt]);
                            let u1_raw = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                            let u1 = tp.sym(u1_raw);
                            let rb_u = tp.trans(rb_eq, u1);
                            let rp64 = tp.refl(p64_c);
                            let a_eq = tp.app2_eq(add_c, ra_eq, rp64);
                            let arg_eq = tp.app2_eq(sub_c, a_eq, rb_u);
                            let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                            let new_reg_eq = {
                                let rs = tp.inst_term(
                                    rseq_th,
                                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                                );
                                let r1 = tp.app_eq(rep_c, rs);
                                let b_eq = tp.app_eq(bv_c, arg_eq);
                                let r2 = tp.app_eq(rep_c, b_eq);
                                let sub_i = tp.inst_term(sub1_th, vec![(0, nat, vm_loop)]);
                                let r3 = tp.mp(l, sub_i, m_lt_p64);
                                tp.trans_chain(&[r1, r2, r3])
                            };
                            update_other_regs(&mut tp, prov, num, rsne_th, cur_regs, dst, val_bv, &mut r_vals)?;
                            r_vals[usize::from(dst)] = Some(new_reg_eq);
                            cur_f = nf;
                            cur_f_lt = nflt;
                            cur_regs = nr;
                            cur_acc = nacc;
                            cur_pc += 1;
                        }
                        OP_JMP => {
                            let st_eq = prove_vm_step_at_pc_norm(
                                core,
                                &mut tp,
                                &bundle.chkvm,
                                num,
                                &bundle.steps,
                                &prog,
                                &mut len_cache,
                                cur_pc,
                                cur_regs,
                                vmem,
                                vro,
                                &[],
                            )?;
                            let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "loop jmp")?;
                            let (_, st2) = dest_app_res(&tp, rhs, "loop jmp st2")?;
                            let (nf, nflt) = step_f_lt(&mut tp, cur_f, cur_f_lt, cur_acc, cur_st);
                            let scd_i = tp.inst_term(
                                scd_th,
                                vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                            );
                            let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                            cur_f = nf;
                            cur_f_lt = nflt;
                            cur_acc = nacc;
                            break;
                        }
                        _ => return Err(format!("unexpected opcode {op} in loop body pc {cur_pc}")),
                    }
                }

                // Re-establish `InvLoop cur_regs vmem vro`
                let n_rem_eq = r_vals[usize::from(r_rem)].ok_or("post loop rem")?;
                let n_ctx_eq = r_vals[usize::from(r_ctx)].ok_or("post loop ctx")?;
                let n_lhs_eq = r_vals[usize::from(r_lhs)].ok_or("post loop lhs")?;
                let n_rhs_eq = r_vals[usize::from(r_rhs)].ok_or("post loop rhs")?;

                let lil_i = tp.inst_term(lt_imp_le, vec![(0, nat, vm_loop), (1, nat, n40)]);
                let m_le_40 = tp.mp(l, lil_i, m_lt_40);
                let rw_nc4 = tp.app2_eq(le_c, n_rem_eq, r40);
                let nc4 = tp.eq_mp_rev(rw_nc4, m_le_40);

                let prove_ptr_sum = |tp: &mut TheoryProof<'_>, ptr_eq: Step, base_val: u64| -> Step {
                    let base_tm = mk_cf_num(tp.arena_mut(), base_val);
                    let si = mk_nat_suc(tp.arena_mut(), idx_tm);
                    let s1 = tp.app2_eq(add_c, ptr_eq, n_rem_eq);
                    let s2 = tp.inst_term(aa_th, vec![(0, nat, base_tm), (1, nat, si), (2, nat, vm_loop)]);
                    let as_i = tp.inst_term(as_th, vec![(0, nat, idx_tm), (1, nat, vm_loop)]);
                    let asr_i = tp.inst_term(asr_th, vec![(0, nat, idx_tm), (1, nat, vm_loop)]);
                    let asr_s = tp.sym(asr_i);
                    let s3 = tp.trans(as_i, asr_s);
                    let s4 = tp.trans(s3, idx_plus_sm);
                    let rb = tp.refl(base_tm);
                    let s5 = tp.app2_eq(add_c, rb, s4);
                    let s6 = checker_forge::prove_cf_add(tp, prov, num, base_val, 40);
                    tp.trans_chain(&[s1, s2, s5, s6])
                };
                let nc5 = prove_ptr_sum(&mut tp, n_ctx_eq, 148);
                let nc6 = prove_ptr_sum(&mut tp, n_lhs_eq, 204);
                let nc7 = prove_ptr_sum(&mut tp, n_rhs_eq, 244);

                let sub40_m_eq_sidx = {
                    let si = mk_nat_suc(tp.arena_mut(), idx_tm);
                    let as_i = tp.inst_term(as_th, vec![(0, nat, idx_tm), (1, nat, vm_loop)]);
                    let asr_i = tp.inst_term(asr_th, vec![(0, nat, idx_tm), (1, nat, vm_loop)]);
                    let asr_s = tp.sym(asr_i);
                    let s1 = tp.trans(as_i, asr_s);
                    let si_m_eq_40 = tp.trans(s1, idx_plus_sm);
                    let ac_i = tp.inst_term(ac_th, vec![(0, nat, vm_loop), (1, nat, si)]);
                    let m_si_eq_40 = tp.trans(ac_i, si_m_eq_40);
                    let m_si_s = tp.sym(m_si_eq_40);
                    let rm = tp.refl(vm_loop);
                    let d1 = tp.app2_eq(sub_c, m_si_s, rm);
                    let d2 = tp.inst_term(sac_th, vec![(0, nat, vm_loop), (1, nat, si)]);
                    tp.trans(d1, d2)
                };
                let sub_nr = tp.app2_eq(sub_c, r40, n_rem_eq);
                let new_done_eq = tp.trans(sub_nr, sub40_m_eq_sidx);
                let eq_lhs_idx = learned_eq_bytes
                    .first()
                    .copied()
                    .ok_or("missing lhs byte eq in loop")?;
                let eq_rhs_idx = learned_eq_bytes
                    .get(1)
                    .copied()
                    .ok_or("missing rhs byte eq in loop")?;
                let eq_both_idx = tp.conj(l, eq_lhs_idx, eq_rhs_idx);

                let nc8 = {
                    let vi = tp.arena_mut().mk_fvar(41, nat);
                    let n_rem_tm = {
                        let (_, lhs_r, _) = dest_eq_res(&tp, n_rem_eq.concl, "n_rem_tm")?;
                        lhs_r
                    };
                    let new_done_tm = mk_nat_sub(tp.arena_mut(), n40, n_rem_tm);
                    let h_lt = mk_nat_lt(tp.arena_mut(), vi, new_done_tm);
                    let a_lt = tp.assume(h_lt);
                    let rvi = tp.refl(vi);
                    let rw_lt = tp.app2_eq(lt_c, rvi, new_done_eq);
                    let i_lt_sidx = tp.eq_mp(rw_lt, a_lt);
                    let lso_i = tp.inst_term(lt_suc_or_eq, vec![(0, nat, vi), (1, nat, idx_tm)]);
                    let or_th = tp.mp(l, lso_i, i_lt_sidx);
                    let i_lt_idx = mk_nat_lt(tp.arena_mut(), vi, idx_tm);
                    let i_eq_idx = tp.arena_mut().mk_eq_typed(nat, vi, idx_tm);
                    let old_done_eq = tp.app2_eq(sub_c, r40, a_rsm);
                    let br_old = {
                        let al = tp.assume(i_lt_idx);
                        let rw_o = tp.app2_eq(lt_c, rvi, old_done_eq);
                        let i_lt_old = tp.eq_mp_rev(rw_o, al);
                        let fe8 = tp.forall_elim(l, c8_done, vi);
                        let g = tp.mp(l, fe8, i_lt_old);
                        tp.disch(l, i_lt_idx, g)
                    };
                    let br_new = {
                        let ar = tp.assume(i_eq_idx);
                        let pred_i = {
                            let a148 = mk_nat_add(tp.arena_mut(), n148, vi);
                            let a204 = mk_nat_add(tp.arena_mut(), n204, vi);
                            let a244 = mk_nat_add(tp.arena_mut(), n244, vi);
                            let mc = tp.arena_mut().mk_app(vmem, a148);
                            let ml = tp.arena_mut().mk_app(vmem, a204);
                            let mr = tp.arena_mut().mk_app(vmem, a244);
                            let e1 = tp.arena_mut().mk_eq_typed(byte, ml, mc);
                            let e2 = tp.arena_mut().mk_eq_typed(byte, mr, mc);
                            let cj = mk_c_and(tp.arena_mut(), e1, e2);
                            mk_lam(tp.arena_mut(), 41, nat, cj)
                        };
                        let b_idx = tp.beta(pred_i, idx_tm);
                        let p_idx = tp.eq_mp_rev(b_idx, eq_both_idx);
                        let rw_p = tp.app_eq(pred_i, ar);
                        let p_vi = tp.eq_mp_rev(rw_p, p_idx);
                        let b_vi = tp.beta(pred_i, vi);
                        let g = tp.eq_mp(b_vi, p_vi);
                        tp.disch(l, i_eq_idx, g)
                    };
                    let g = tp.or_elim(l, or_th, br_old, br_new);
                    let d = tp.disch(l, h_lt, g);
                    tp.forall_intro(l, 41, nat, d)
                };

                let n_inv_body = {
                    let t78 = tp.conj(l, nc7, nc8);
                    let t68 = tp.conj(l, nc6, t78);
                    let t58 = tp.conj(l, nc5, t68);
                    let t48 = tp.conj(l, nc4, t58);
                    let t38 = tp.conj(l, c3_pref, t48);
                    let t28 = tp.conj(l, c2_lenp, t38);
                    tp.conj(l, c1_mem, t28)
                };
                let b_ninv = tp.beta_n(inv_loop_tm, &[cur_regs, vmem, vro]);
                let n_inv_app = tp.eq_mp_rev(b_ninv, n_inv_body);

                let slt_u_i = tp.inst_term(
                    slt_u,
                    vec![
                        (0, prog_ty, prog_tm),
                        (1, nat, vf),
                        (2, nat, loop_hdr_tm),
                        (3, inv_ty, inv_loop_tm),
                        (4, b, prov_p),
                    ],
                );
                let slt_all = tp.eq_mp(slt_u_i, a_ih);
                let slt_f = tp.forall_elim(l, slt_all, cur_f);
                let sat_cur = tp.mp(l, slt_f, cur_f_lt);
                let sat_u_i = tp.inst_term(
                    sat_u,
                    vec![
                        (0, prog_ty, prog_tm),
                        (1, nat, cur_f),
                        (2, nat, loop_hdr_tm),
                        (3, inv_ty, inv_loop_tm),
                        (4, b, prov_p),
                    ],
                );
                let sat_all = tp.eq_mp(sat_u_i, sat_cur);
                let sat_st = tp.forall_elim_many(l, sat_all, &[cur_regs, vmem, vro]);
                let g = tp.mp_many(l, sat_st, &[n_inv_app, cur_acc]);
                let d = tp.disch(l, rem_eq_sm_tm, g);
                tp.forall_intro(l, 48, nat, d)
            };
            let nc_i = tp.inst_term(nc_th, vec![(0, nat, r_rem_n), (1, b, prov_p)]);
            let g = tp.mp_many(l, nc_i, &[br_r0, br_rsm]);
            tp.disch_many(l, &[ncond_rem0, acc_body0_tm], g)
        };

        let jzs_i = tp.inst_term(
            jzs_th,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, vf),
                (2, regs_ty, vregs),
                (3, nat, loop_hdr_tm),
                (4, nat, loop_exit_tm),
                (5, nat, body_start_tm),
                (6, mem_ty, vmem),
                (7, nat, vro),
                (8, b, cond_rem0),
                (9, b, prov_p),
            ],
        );
        let jz_done = tp.mp_many(l, jzs_i, &[step_hdr, a_acc, br_exit, br_body]);
        let d_st = tp.disch_many(l, &[inv_app, acc_hdr_tm], jz_done);
        let all_st = tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], d_st);
        let sat_u_i = tp.inst_term(
            sat_u,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, vf),
                (2, nat, loop_hdr_tm),
                (3, inv_ty, inv_loop_tm),
                (4, b, prov_p),
            ],
        );
        let sat_vf = tp.eq_mp_rev(sat_u_i, all_st);
        let d_ih = tp.disch(l, slt_h, sat_vf);
        let h_ind = tp.forall_intro(l, 13, nat, d_ih);
        prove_safe_while_ind(core, &mut tp, bundle, prog_tm, loop_hdr_tm, inv_loop_tm, prov_p, h_ind)?
    };
    let _ = tp.disch_many(l, &[len_h_eq, len_env_le], safe_loop);
    admit_tp(core, &tp, "e2e_k_ctx0_loop_safe_loop")?
    };

    // ------------------------------------------------------------------------
    // Step A.2: Compositional Hoare chunking across straight-line prefix `[0 .. loop_hdr_pc)`
    // (`chunk3`: `[pc_cut_b..loop_hdr_pc)`, `chunk2`: `[pc_cut_a..pc_cut_b)`,
    //  `soundness`: `[0..pc_cut_a)` -> `close_checker_soundness`).
    // Every emitted `.holb` stays well under the 262,144 ops/terms kernel cap!
    // ------------------------------------------------------------------------
    let mut cur_add_pcs = Vec::new();
    for pc in 0..loop_hdr_pc {
        if let Some([op, dst, _, _]) = compiled.instr_at(pc) {
            if op == OP_ADD && dst == r_cur {
                cur_add_pcs.push(pc);
            }
        }
    }
    if cur_add_pcs.len() < 3 {
        return Err(format!(
            "expected >=3 cur-advance ADDs in prefix, found {}",
            cur_add_pcs.len()
        ));
    }
    let pc_cut_a = ((cur_add_pcs[1] + 1)..loop_hdr_pc)
        .find(|&p| matches!(compiled.instr_at(p), Some([OP_JZ, _, _, _])))
        .map(|p| p + 1)
        .ok_or("missing n_ctx guard JZ for pc_cut_a")?;
    let pc_cut_b = cur_add_pcs[2] + 1;

    #[derive(Clone, Copy)]
    enum PrefixBoundary {
        Init,
        Mid { pc: usize, k_bytes: usize, cur_val: u64 },
        LoopHdr { pc: usize },
    }

    let build_inv_mid_tm = |a: &mut HolArena,
                            vp: TermId,
                            mem0_tm: TermId,
                            prefix68_lit: TermId,
                            k_bytes: usize,
                            cur_val: u64|
     -> TermId {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let bv = ty_bv64(a);
        let byte = ty_byte(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vregs = a.mk_fvar(10, regs_ty);
        let vmem = a.mk_fvar(11, mem_ty);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let n136 = mk_cf_num(a, 136);
        let n148 = mk_cf_num(a, 148);
        let n284 = mk_cf_num(a, 284);
        let nk = mk_cf_num(a, k_bytes as u64);
        let ncur = mk_cf_num(a, cur_val);
        let rn_cur = mk_cf_num(a, u64::from(r_cur));
        let rn_end = mk_cf_num(a, u64::from(r_pkg_end));
        let r_cur_bv = a.mk_app(vregs, rn_cur);
        let r_end_bv = a.mk_app(vregs, rn_end);
        let r_cur_n = mk_nat_of_bv64(a, r_cur_bv);
        let r_end_n = mk_nat_of_bv64(a, r_end_bv);
        let vk = a.mk_fvar(40, nat);

        let c1 = a.mk_eq_typed(mem_ty, vmem, mem0_tm);
        let blp = a.mk_app(bl_c, vp);
        let c2 = a.mk_eq_typed(nat, blp, n148);
        let c3 = a.mk_eq_typed(nat, r_cur_n, ncur);
        let c4 = a.mk_eq_typed(nat, r_end_n, n284);
        let c5 = {
            let lt = mk_nat_lt(a, vk, nk);
            let a136 = mk_nat_add(a, n136, vk);
            let m_at = a.mk_app(vmem, a136);
            let n_p = mk_list_nth(a, byte, prefix68_lit, vk);
            let p_at = mk_snd(a, b, byte, n_p);
            let eq = a.mk_eq_typed(byte, m_at, p_at);
            let imp = mk_c_imp(a, lt, eq);
            mk_c_forall(a, 40, nat, imp)
        };
        let t45 = mk_c_and(a, c4, c5);
        let t35 = mk_c_and(a, c3, t45);
        let t25 = mk_c_and(a, c2, t35);
        let body = mk_c_and(a, c1, t25);
        mk_lam_many(a, &[(10, regs_ty), (11, mem_ty), (12, nat)], body)
    };

    let prove_prefix_segment = |core: &mut Core,
                                start_b: PrefixBoundary,
                                end_b: PrefixBoundary,
                                next_safe_h: Hash,
                                label: &str|
     -> Result<Hash, String> {
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let prog_ty = ty_prog(&mut a);
    let res_ty = archive_theories::chkvm::ty_vmres(&mut a);
    let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
    let inv_ty = ty_cf_inv(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
    let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);

    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
    let prog_tm = prog.term();

    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vregs = a.mk_fvar(10, regs_ty);
    let vmem = a.mk_fvar(11, mem_ty);
    let vro = a.mk_fvar(12, nat);
    let vf = a.mk_fvar(13, nat);

    let bl_c = a.mk_const0(C_BYTES_LEN);
    let n128 = a.mk_const0(C_N128);
    let max_env = a.mk_const0(C_MAX_CHK_ENV);
    let init_c = a.mk_const0(C_VM_INIT_STATE);
    let acc_c = a.mk_const0(C_VM_ACCEPT);
    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let st0_tm = a.mk_app(init_c, env_tm);
    let regs0_tm = mk_fst(&mut a, regs_ty, pc_rest_ty, st0_tm);
    let mem0_tm = {
        let s1 = mk_snd(&mut a, regs_ty, pc_rest_ty, st0_tm);
        let s2 = mk_snd(&mut a, nat, mem_ro_ty, s1);
        mk_fst(&mut a, mem_ty, nat, s2)
    };
    let ro0_tm = a.mk_app(bl_c, env_tm);

    let init_inv_body = {
        let e1 = a.mk_eq_typed(regs_ty, vregs, regs0_tm);
        let e2 = a.mk_eq_typed(mem_ty, vmem, mem0_tm);
        let e3 = a.mk_eq_typed(nat, vro, ro0_tm);
        let e23 = mk_c_and(&mut a, e2, e3);
        mk_c_and(&mut a, e1, e23)
    };
    let init_inv_hpc = mk_lam_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], init_inv_body);
    let init_inv_tm = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], init_inv_hpc);

    let prefix68_lit = mk_bytes_lit(&mut a, &expected_pkg[..68]);
    let prov_p = mk_prov_holw_v2(&mut a, vp);

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache: HashMap<TermId, Step> = HashMap::new();
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let div_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
    let mod_c = tp
        .arena_mut()
        .mk_const0(archive_theories::prov_holw_v2::C_NAT_MOD);
    let bv_c = tp
        .arena_mut()
        .mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
    let rep_c = tp
        .arena_mut()
        .mk_const0(archive_theories::chkvm::C_REP_BV64);
    let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);

    let scd_th = ref_core(core, &mut tp, hoare.exec_step_cont_direct)?;
    let jzg_th = ref_core(core, &mut tp, hoare.exec_step_jz_guard_nonaccept)?;
    let c01_th = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
    let rseq_th = ref_core(core, &mut tp, vm.reg_set_eq)?;
    let rsne_th = ref_core(core, &mut tp, vm.reg_set_neq)?;
    let rej_ne = ref_core(core, &mut tp, bundle.chkvm.vm_reject_neq_accept)?;
    let fb_ne = ref_core(core, &mut tp, bundle.chkvm.vm_fallback_neq_accept)?;
    let vmmem_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
    let maxenv_eq = ref_core(core, &mut tp, num.max_chk_env_eq_num)?;
    let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
    let rep_lt_th = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
    let lt_le_th = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
    let le_tr_th = ref_core(core, &mut tp, prov.nat_le_trans)?;
    let lt_tr_th = ref_core(core, &mut tp, vm.nat_lt_trans)?;
    let aa_th = ref_core(core, &mut tp, prov.nat_add_assoc)?;
    let ac_th = ref_core(core, &mut tp, prov.nat_add_comm)?;
    let acl_th = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
    let s_u = ref_core(core, &mut tp, vm.safe_unf)?;
    let sat_u = ref_core(core, &mut tp, vm.safe_at_unf)?;
    let lsi_th = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
    let ltu_unf = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
    let lt64_th = ref_core(core, &mut tp, lt64_h)?;
    let nlt0_th = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
    let lt_suc_or_eq = ref_core(core, &mut tp, lt_suc_or_eq_h)?;
    let le_refl_th = ref_core(core, &mut tp, prov.nat_le_refl)?;
    let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
    let prove_le_add_self = |tp: &mut TheoryProof<'_>, x_tm: TermId, y_tm: TermId| -> Step {
        let lr = tp.inst_term(le_refl_th, vec![(0, nat, x_tm)]);
        let imp = tp.inst_term(le_add_r, vec![(0, nat, x_tm), (1, nat, x_tm), (2, nat, y_tm)]);
        tp.mp(l, imp, lr)
    };
    let prove_num_lt_p64 = |tp: &mut TheoryProof<'_>, x: u64| -> Result<Step, String> {
        let p63 = 1u64 << 63;
        let p63_tm = mk_cf_num(tp.arena_mut(), p63);
        let b0_unf = ref_core(core, tp, num.bit0_unf)?;
        let b0_i = tp.inst_term(b0_unf, vec![(0, nat, p63_tm)]);
        let p64_sum = tp.trans(p64_eq, b0_i);
        let x_tm = mk_cf_num(tp.arena_mut(), x);
        let lt1 = prove_cf_lt(tp, prov, num, x, p63)?;
        let p63_le = prove_le_add_self(tp, p63_tm, p63_tm);
        let p63_2 = mk_nat_add(tp.arena_mut(), p63_tm, p63_tm);
        let ltl_i = tp.inst_term(lt_le_th, vec![(0, nat, x_tm), (1, nat, p63_tm), (2, nat, p63_2)]);
        let lt_sum = tp.mp_many(l, ltl_i, &[lt1, p63_le]);
        let rx = tp.refl(x_tm);
        let rw = tp.app2_eq(lt_c, rx, p64_sum);
        Ok(tp.eq_mp_rev(rw, lt_sum))
    };

    let len_h_eq = {
        let lh = tp.arena_mut().mk_app(bl_c, vh);
        tp.arena_mut().mk_eq_typed(nat, lh, n128)
    };
    let len_env_le = mk_nat_le(tp.arena_mut(), ro0_tm, max_env);
    let a_lenh = tp.assume(len_h_eq);
    let a_lenle = tp.assume(len_env_le);
    let next_safe_imp = ref_core(core, &mut tp, next_safe_h)?;
    let next_safe = tp.mp_many(l, next_safe_imp, &[a_lenh, a_lenle]);

    let n40 = mk_cf_num(tp.arena_mut(), 40);
    let n136 = mk_cf_num(tp.arena_mut(), 136);
    let n148 = mk_cf_num(tp.arena_mut(), 148);
    let n204 = mk_cf_num(tp.arena_mut(), 204);
    let n244 = mk_cf_num(tp.arena_mut(), 244);
    let nz = mk_nat_zero(tp.arena_mut());

    let (start_pc, start_k, start_inv_tm) = match start_b {
        PrefixBoundary::Init => (0usize, 0usize, init_inv_hpc),
        PrefixBoundary::Mid {
            pc,
            k_bytes,
            cur_val,
        } => (
            pc,
            k_bytes,
            build_inv_mid_tm(tp.arena_mut(), vp, mem0_tm, prefix68_lit, k_bytes, cur_val),
        ),
        PrefixBoundary::LoopHdr { .. } => return Err("LoopHdr cannot be segment start".into()),
    };
    let (end_pc, end_k, end_inv_tm) = match end_b {
        PrefixBoundary::Init => return Err("Init cannot be segment end".into()),
        PrefixBoundary::Mid {
            pc,
            k_bytes,
            cur_val,
        } => (
            pc,
            k_bytes,
            build_inv_mid_tm(tp.arena_mut(), vp, mem0_tm, prefix68_lit, k_bytes, cur_val),
        ),
        PrefixBoundary::LoopHdr { pc } => (
            pc,
            68usize,
            build_inv_loop_tm(tp.arena_mut(), vp, mem0_tm, prefix68_lit),
        ),
    };
    let start_pc_tm = mk_cf_num(tp.arena_mut(), start_pc as u64);
    let end_pc_tm = mk_cf_num(tp.arena_mut(), end_pc as u64);

    let start_inv_app = mk_app3(tp.arena_mut(), start_inv_tm, vregs, vmem, vro);
    let st_start = mk_vm_state(tp.arena_mut(), vregs, start_pc_tm, vmem, vro);
    let ex_start = archive_theories::chkvm::mk_vm_exec_n(tp.arena_mut(), prog_tm, vf, st_start);
    let acc_start_tm = tp.arena_mut().mk_eq_typed(res_ty, ex_start, acc_c);
    let a_start_inv = tp.assume(start_inv_app);
    let a_acc0 = tp.assume(acc_start_tm);

    let mut sym_regs: [Option<SymVal>; 16] = Default::default();
    let mut learned_len_p: Option<Step> = None;
    let (eq_m0, prev_pref_opt) = match start_b {
        PrefixBoundary::Init => {
            let b_st = tp.beta_n(init_inv_hpc, &[vregs, vmem, vro]);
            let unp = tp.eq_mp(b_st, a_start_inv);
            let r23 = tp.conj_r(l, unp);
            (tp.conj_l(l, r23), None)
        }
        PrefixBoundary::Mid { cur_val, .. } => {
            let b_st = tp.beta_n(start_inv_tm, &[vregs, vmem, vro]);
            let unp = tp.eq_mp(b_st, a_start_inv);
            let c1 = tp.conj_l(l, unp);
            let r25 = tp.conj_r(l, unp);
            let c2 = tp.conj_l(l, r25);
            let r35 = tp.conj_r(l, r25);
            let c3 = tp.conj_l(l, r35);
            let r45 = tp.conj_r(l, r35);
            let c4 = tp.conj_l(l, r45);
            let c5 = tp.conj_r(l, r45);
            learned_len_p = Some(c2);
            sym_regs[usize::from(r_cur)] = Some(SymVal::Const(cur_val, c3));
            sym_regs[usize::from(r_pkg_end)] = Some(SymVal::Const(284, c4));
            (c1, Some(c5))
        }
        PrefixBoundary::LoopHdr { .. } => unreachable!(),
    };

    let bl_p = tp.arena_mut().mk_app(bl_c, vp);
    let bl_c_tm = tp.arena_mut().mk_app(bl_c, vc);
    let len_env_eq = {
        let pel = ref_core(core, &mut tp, vm.pack_env_len)?;
        let pel_i = tp.inst_term(pel, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        let raw = tp.mp(l, pel_i, a_lenh);
        let aa_env = tp.inst_term(aa_th, vec![(0, nat, n136), (1, nat, bl_p), (2, nat, bl_c_tm)]);
        tp.trans(raw, aa_env)
    };
    let sum_le_max = {
        let rw = tp.app2_eq(le_c, len_env_eq, maxenv_eq);
        tp.eq_mp(rw, a_lenle)
    };
    let hdr_load_claim_len = {
        let h_th = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
        let h_i = tp.inst_term(h_th, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        let m0_eq = tp.mp_many(l, h_i, &[a_lenh, a_lenle]);
        let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let n128_num = mk_cf_num(tp.arena_mut(), 128);
        let r128 = tp.refl(n128_num);
        let l_rw = tp.app2_eq(l32_c, eq_m0, r128);
        tp.trans(l_rw, m0_eq)
    };
    let hdr_load_cert_len = {
        let h_th = ref_core(core, &mut tp, vm.pack_env_load32_cert_len)?;
        let h_i = tp.inst_term(h_th, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        let m0_eq = tp.mp_many(l, h_i, &[a_lenh, a_lenle]);
        let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let n132_num = mk_cf_num(tp.arena_mut(), 132);
        let r132 = tp.refl(n132_num);
        let l_rw = tp.app2_eq(l32_c, eq_m0, r132);
        tp.trans(l_rw, m0_eq)
    };
    let max_n = mk_cf_num(tp.arena_mut(), MAX_CHK_ENV as u64);
    let p64_c = tp.arena_mut().mk_const0(C_POW2_64);
    let max_lt_p64 = prove_num_lt_p64(&mut tp, MAX_CHK_ENV as u64)?;
    let sm_max_le_p64 = {
        let ltu_i = tp.inst_term(ltu_unf, vec![(0, nat, max_n), (1, nat, p64_c)]);
        tp.eq_mp(ltu_i, max_lt_p64)
    };
    let sm_max_tm = mk_nat_suc(tp.arena_mut(), max_n);
    let le_max_imp_lt_p64 = |tp: &mut TheoryProof<'_>, x_tm: TermId, x_le: Step| -> Step {
        let lsi_i = tp.inst_term(lsi_th, vec![(0, nat, x_tm), (1, nat, max_n)]);
        let x_lt_sm = tp.eq_mp_rev(lsi_i, x_le);
        let ltl_i = tp.inst_term(lt_le_th, vec![(0, nat, x_tm), (1, nat, sm_max_tm), (2, nat, p64_c)]);
        tp.mp_many(l, ltl_i, &[x_lt_sm, sm_max_le_p64])
    };

    let bl_p_plus_136 = mk_nat_add(tp.arena_mut(), bl_p, n136);
    let pc_sum = mk_nat_add(tp.arena_mut(), bl_p, bl_c_tm);
    let env_sum_tm = mk_nat_add(tp.arena_mut(), n136, pc_sum);
    let bl_p_136_le_max = {
        let s1 = tp.inst_term(ac_th, vec![(0, nat, bl_p), (1, nat, n136)]);
        let s1_s = tp.sym(s1);
        let n136_p = mk_nat_add(tp.arena_mut(), n136, bl_p);
        let s2 = prove_le_add_self(&mut tp, n136_p, bl_c_tm);
        let s3 = tp.inst_term(aa_th, vec![(0, nat, n136), (1, nat, bl_p), (2, nat, bl_c_tm)]);
        let rw = tp.app2_eq(le_c, s1_s, s3);
        let lhs_le = tp.eq_mp(rw, s2);
        let le_i = tp.inst_term(le_tr_th, vec![(0, nat, bl_p_plus_136), (1, nat, env_sum_tm), (2, nat, max_n)]);
        tp.mp_many(l, le_i, &[lhs_le, sum_le_max])
    };
    let bl_p_le_max = {
        let p_le = prove_le_add_self(&mut tp, bl_p, n136);
        let le_i = tp.inst_term(le_tr_th, vec![(0, nat, bl_p), (1, nat, bl_p_plus_136), (2, nat, max_n)]);
        tp.mp_many(l, le_i, &[p_le, bl_p_136_le_max])
    };
    let bl_c_le_max = {
        let rc = tp.refl(bl_c_tm);
        let ac_cp = tp.inst_term(ac_th, vec![(0, nat, bl_c_tm), (1, nat, bl_p)]);
        let c_le_cp = prove_le_add_self(&mut tp, bl_c_tm, bl_p);
        let rw1 = tp.app2_eq(le_c, rc, ac_cp);
        let c_le_pc = tp.eq_mp(rw1, c_le_cp);
        let rpc = tp.refl(pc_sum);
        let ac_pc = tp.inst_term(ac_th, vec![(0, nat, pc_sum), (1, nat, n136)]);
        let pc_le_136 = prove_le_add_self(&mut tp, pc_sum, n136);
        let rw2 = tp.app2_eq(le_c, rpc, ac_pc);
        let pc_le_env = tp.eq_mp(rw2, pc_le_136);
        let le1 = tp.inst_term(le_tr_th, vec![(0, nat, bl_c_tm), (1, nat, pc_sum), (2, nat, env_sum_tm)]);
        let c_le_env = tp.mp_many(l, le1, &[c_le_pc, pc_le_env]);
        let le2 = tp.inst_term(le_tr_th, vec![(0, nat, bl_c_tm), (1, nat, env_sum_tm), (2, nat, max_n)]);
        tp.mp_many(l, le2, &[c_le_env, sum_le_max])
    };
    let bl_p_136_c = mk_nat_add(tp.arena_mut(), bl_p_plus_136, bl_c_tm);
    let bl_p_136_c_le_max = {
        let ac_p136 = tp.inst_term(ac_th, vec![(0, nat, bl_p), (1, nat, n136)]);
        let rc = tp.refl(bl_c_tm);
        let s1 = tp.app2_eq(add_c, ac_p136, rc);
        let s2 = tp.inst_term(aa_th, vec![(0, nat, n136), (1, nat, bl_p), (2, nat, bl_c_tm)]);
        let eq_env = tp.trans(s1, s2);
        let rmax = tp.refl(max_n);
        let rw = tp.app2_eq(le_c, eq_env, rmax);
        tp.eq_mp_rev(rw, sum_le_max)
    };

    let bv_of_rep_th = ref_core(core, &mut tp, vm.bv64_of_nat_rep)?;
    let simplify_step_val_bv =
        |tp: &mut TheoryProof<'_>, st_eq: Step, b_eq: Step| -> Result<(Step, TermId, TermId, TermId), String> {
            let (_, _, rhs) = dest_eq_res(tp, st_eq.concl, "simp rhs")?;
            let (sc_c, st2) = dest_app_res(tp, rhs, "simp st2")?;
            let (p_nr, rest_tm) = dest_app_res(tp, st2, "simp pair")?;
            let (pair_c, nr) = dest_app_res(tp, p_nr, "simp nr")?;
            let (rset_app, _) = dest_app_res(tp, nr, "simp rset")?;
            let nr_eq = tp.app_eq(rset_app, b_eq);
            let r_rest = tp.refl(rest_tm);
            let st2_eq = tp.app2_eq(pair_c, nr_eq, r_rest);
            let sc_eq = tp.app_eq(sc_c, st2_eq);
            let st_eq_s = tp.trans(st_eq, sc_eq);
            let (_, _, nr_s) = dest_eq_res(tp, nr_eq.concl, "simp nr_s")?;
            let (_, _, st2_s) = dest_eq_res(tp, st2_eq.concl, "simp st2_s")?;
            let (_, _, bv_s) = dest_eq_res(tp, b_eq.concl, "simp bv_s")?;
            Ok((st_eq_s, nr_s, st2_s, bv_s))
        };

    let mut cur_f = vf;
    let mut cur_regs = vregs;
    let mut cur_acc = a_acc0;
    let mut learned_bytes: BTreeMap<u64, Step> = BTreeMap::new();

    for pc in start_pc..end_pc {
        let word = compiled
            .instr_at(pc)
            .ok_or_else(|| format!("prefix missing pc {pc}"))?;
        let [op, dst, fa, fb] = word;
        let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
        let cur_st = mk_vm_state(tp.arena_mut(), cur_regs, pc_tm, vmem, vro);

        let update_sym_others = |tp: &mut TheoryProof<'_>,
                                 old_regs: TermId,
                                 written_reg: u8,
                                 val_bv: TermId,
                                 regs_arr: &mut [Option<SymVal>; 16]|
         -> Result<(), String> {
            let w_tm = mk_cf_num(tp.arena_mut(), u64::from(written_reg));
            for (r_idx, slot) in regs_arr.iter_mut().enumerate() {
                if r_idx == usize::from(written_reg) {
                    continue;
                }
                let Some(sv) = slot.as_mut() else {
                    continue;
                };
                let r_tm = mk_cf_num(tp.arena_mut(), r_idx as u64);
                let neq = prove_cf_neq(tp, prov, num, r_idx as u64, u64::from(written_reg))?;
                let rs_i = tp.inst_term(
                    rsne_th,
                    vec![(0, regs_ty, old_regs), (1, nat, w_tm), (2, bv, val_bv), (3, nat, r_tm)],
                );
                let rs_ne = tp.mp(l, rs_i, neq);
                let lift = tp.app_eq(rep_c, rs_ne);
                let new_eq = tp.trans(lift, sv.eq_step());
                match sv {
                    SymVal::Const(_, e)
                    | SymVal::Sym(_, e)
                    | SymVal::MemLoad { eq: e, .. }
                    | SymVal::CmpEq { eq: e, .. }
                    | SymVal::CmpLt { eq: e } => *e = new_eq,
                }
            }
            Ok(())
        };

        match op {
            OP_CONST => {
                let reg = dst & 0x0f;
                let lane = usize::from((dst >> 4) & 0x03);
                let keep = ((dst >> 6) & 1) != 0;
                let imm = u64::from(u16::from_le_bytes([fa, fb]));
                let st_eq = prove_vm_step_at_pc_norm(
                    core,
                    &mut tp,
                    &bundle.chkvm,
                    num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    pc,
                    cur_regs,
                    vmem,
                    vro,
                    &[],
                )?;
                let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "pref const")?;
                let (_, st2) = dest_app_res(&tp, rhs, "pref const st2")?;
                let (p1, _) = dest_app_res(&tp, st2, "pref const nr")?;
                let (_, nr) = dest_app_res(&tp, p1, "pref const nr2")?;
                let (_, _val_bv) = dest_app_res(&tp, nr, "pref const val_bv")?;
                let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(reg));
                let shift_pow = 1u64 << (16 * lane);
                let (new_val, val_nat_eq) = if !keep {
                    let nv = imm << (16 * lane);
                    let me = prove_cf_mul(&mut tp, prov, num, imm, shift_pow);
                    (nv, me)
                } else {
                    let Some(SymVal::Const(old_val, old_eq)) = sym_regs[usize::from(reg)].clone()
                    else {
                        return Err(format!("pc {pc}: MOVK on non-const reg {reg}"));
                    };
                    let shifted = imm << (16 * lane);
                    let shifted_eq = prove_cf_mul(&mut tp, prov, num, imm, shift_pow);
                    let (hi_part_val, hi_part_eq) = if lane < 3 {
                        let hi_pow = 1u64 << (16 * (lane + 1));
                        let sp_hi_eq = match lane {
                            0 => ref_core(core, &mut tp, num.pow2_16_eq_num)?,
                            1 => ref_core(core, &mut tp, num.pow2_32_eq_num)?,
                            _ => ref_core(core, &mut tp, num.pow2_48_eq_num)?,
                        };
                        let (q_eq, _) = prove_cf_div_mod(&mut tp, prov, num, old_val, hi_pow)?;
                        let d1 = tp.app2_eq(div_c, old_eq, sp_hi_eq);
                        let q_s = tp.trans(d1, q_eq);
                        let m1 = tp.app2_eq(mul_c, q_s, sp_hi_eq);
                        let m2 = prove_cf_mul(&mut tp, prov, num, old_val / hi_pow, hi_pow);
                        ((old_val / hi_pow) * hi_pow, tp.trans(m1, m2))
                    } else {
                        let old_lt_p64 = prove_num_lt_p64(&mut tp, old_val)?;
                        let d_z = ref_core(core, &mut tp, vm.nat_div_eq_zero_of_lt)?;
                        let old_tm = mk_cf_num(tp.arena_mut(), old_val);
                        let dz_i = tp.inst_term(d_z, vec![(0, nat, old_tm), (1, nat, p64_c)]);
                        let q0 = tp.mp(l, dz_i, old_lt_p64);
                        let rp64 = tp.refl(p64_c);
                        let d1 = tp.app2_eq(div_c, old_eq, rp64);
                        let q_s = tp.trans(d1, q0);
                        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
                        let m1 = tp.app2_eq(mul_c, q_s, rp64);
                        let mz_i = tp.inst_term(mz, vec![(0, nat, p64_c)]);
                        (0u64, tp.trans(m1, mz_i))
                    };
                    let (_, lo_m_eq) = prove_cf_div_mod(&mut tp, prov, num, old_val, shift_pow)?;
                    let lo_val = old_val % shift_pow;
                    let sp_tm = mk_cf_num(tp.arena_mut(), shift_pow);
                    let rsp = tp.refl(sp_tm);
                    let m_rw = tp.app2_eq(mod_c, old_eq, rsp);
                    let lo_eq = tp.trans(m_rw, lo_m_eq);
                    let mid_val = hi_part_val + shifted;
                    let mid1 = tp.app2_eq(add_c, hi_part_eq, shifted_eq);
                    let mid2 = checker_forge::prove_cf_add(&mut tp, prov, num, hi_part_val, shifted);
                    let mid_eq = tp.trans(mid1, mid2);
                    let full_val = mid_val + lo_val;
                    let f1 = tp.app2_eq(add_c, mid_eq, lo_eq);
                    let f2 = checker_forge::prove_cf_add(&mut tp, prov, num, mid_val, lo_val);
                    (full_val, tp.trans(f1, f2))
                };
                let b_eq = tp.app_eq(bv_c, val_nat_eq);
                let (st_eq, nr, st2, val_bv) = simplify_step_val_bv(&mut tp, st_eq, b_eq)?;
                let scd_i = tp.inst_term(
                    scd_th,
                    vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                );
                let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                let rs = tp.inst_term(
                    rseq_th,
                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                );
                let r1 = tp.app_eq(rep_c, rs);
                let r3 = prove_bv64_of_num_id(core, &mut tp, bundle, new_val)?;
                let new_eq = tp.trans(r1, r3);
                update_sym_others(&mut tp, cur_regs, reg, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(reg)] = Some(SymVal::Const(new_val, new_eq));
                cur_f = mk_nat_pred(tp.arena_mut(), cur_f);
                cur_regs = nr;
                cur_acc = nacc;
            }
            OP_MOV => {
                let st_eq = prove_vm_step_at_pc_norm(
                    core,
                    &mut tp,
                    &bundle.chkvm,
                    num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    pc,
                    cur_regs,
                    vmem,
                    vro,
                    &[],
                )?;
                let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "pref mov")?;
                let (_, st2) = dest_app_res(&tp, rhs, "pref mov st2")?;
                let (p1, _) = dest_app_res(&tp, st2, "pref mov nr")?;
                let (_, nr) = dest_app_res(&tp, p1, "pref mov nr2")?;
                let (_, raw_bv) = dest_app_res(&tp, nr, "pref mov val_bv")?;
                let src_sv = sym_regs[usize::from(fa)]
                    .clone()
                    .ok_or_else(|| format!("pc {pc}: MOV missing src reg {fa}"))?;
                let b0_raw = tp.inst_term(bv_of_rep_th, vec![(0, bv, raw_bv)]);
                let b0 = tp.sym(b0_raw);
                let b1 = tp.app_eq(bv_c, src_sv.eq_step());
                let b_eq = tp.trans(b0, b1);
                let (st_eq, nr, st2, val_bv) = simplify_step_val_bv(&mut tp, st_eq, b_eq)?;
                let scd_i = tp.inst_term(
                    scd_th,
                    vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                );
                let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let rs = tp.inst_term(
                    rseq_th,
                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                );
                let r1 = tp.app_eq(rep_c, rs);
                let rb_s = tp.sym(b_eq);
                let r2 = tp.app_eq(rep_c, rb_s);
                let new_eq = tp.trans_chain(&[r1, r2, src_sv.eq_step()]);
                let new_sv = match src_sv {
                    SymVal::Const(v, _) => SymVal::Const(v, new_eq),
                    SymVal::Sym(t, _) => SymVal::Sym(t, new_eq),
                    SymVal::MemLoad { addr, width, .. } => SymVal::MemLoad {
                        addr,
                        width,
                        eq: new_eq,
                    },
                    SymVal::CmpEq {
                        lhs_kind, rhs_kind, ..
                    } => SymVal::CmpEq {
                        lhs_kind,
                        rhs_kind,
                        eq: new_eq,
                    },
                    SymVal::CmpLt { .. } => SymVal::CmpLt { eq: new_eq },
                };
                update_sym_others(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(new_sv);
                cur_f = mk_nat_pred(tp.arena_mut(), cur_f);
                cur_regs = nr;
                cur_acc = nacc;
            }
            OP_LOAD32 | OP_LOAD64 => {
                let width: u8 = if op == OP_LOAD32 { 4 } else { 8 };
                let Some(SymVal::Const(base_val, base_eq)) = sym_regs[usize::from(fa)].clone()
                else {
                    return Err(format!("pc {pc}: LOAD on non-const base reg {fa}"));
                };
                let addr = base_val + u64::from(fb);
                let fb_tm = mk_cf_num(tp.arena_mut(), u64::from(fb));
                let rfb = tp.refl(fb_tm);
                let ea1 = tp.app2_eq(add_c, base_eq, rfb);
                let ea2 = checker_forge::prove_cf_add(&mut tp, prov, num, base_val, u64::from(fb));
                let ea_eq = tp.trans(ea1, ea2);
                let w_tm = mk_cf_num(tp.arena_mut(), u64::from(width));
                let rw_w = tp.refl(w_tm);
                let end1 = tp.app2_eq(add_c, ea_eq, rw_w);
                let end2 = checker_forge::prove_cf_add(&mut tp, prov, num, addr, u64::from(width));
                let end_eq = tp.trans(end1, end2);
                let inb_n = prove_cf_le(&mut tp, prov, num, addr + u64::from(width), VM_MEM_BYTES as u64)?;
                let rw_inb = tp.app2_eq(le_c, end_eq, vmmem_eq);
                let inb_th = tp.eq_mp_rev(rw_inb, inb_n);
                let st_eq = prove_vm_step_at_pc_norm(
                    core,
                    &mut tp,
                    &bundle.chkvm,
                    num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    pc,
                    cur_regs,
                    vmem,
                    vro,
                    &[inb_th],
                )?;
                let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let load_c = tp.arena_mut().mk_const0(if width == 4 {
                    archive_theories::chkvm::C_MEM_LOAD32
                } else {
                    archive_theories::chkvm::C_MEM_LOAD64
                });
                let rm = tp.refl(vmem);
                let ld_rw = tp.app2_eq(load_c, rm, ea_eq);
                let addr_tm = mk_cf_num(tp.arena_mut(), addr);
                let ld_tm = if width == 4 {
                    mk_mem_load32(tp.arena_mut(), vmem, addr_tm)
                } else {
                    mk_mem_load64(tp.arena_mut(), vmem, addr_tm)
                };
                let (b_eq, r3, kind_tag) = if width == 4 && addr == 128 {
                    let s2 = tp.trans(ld_rw, hdr_load_claim_len);
                    let lt_p64 = le_max_imp_lt_p64(&mut tp, bl_p, bl_p_le_max);
                    let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, bl_p)]);
                    let r3 = tp.mp(l, rep_i, lt_p64);
                    (tp.app_eq(bv_c, s2), r3, 0u8)
                } else if width == 4 && addr == 132 {
                    let s2 = tp.trans(ld_rw, hdr_load_cert_len);
                    let lt_p64 = le_max_imp_lt_p64(&mut tp, bl_c_tm, bl_c_le_max);
                    let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, bl_c_tm)]);
                    let r3 = tp.mp(l, rep_i, lt_p64);
                    (tp.app_eq(bv_c, s2), r3, 1u8)
                } else {
                    let ld_lt_p64 = if width == 4 {
                        let lt32 = ref_core(core, &mut tp, hoare.mem_load32_lt_p32)?;
                        let l32_lt = tp.inst_term(lt32, vec![(0, mem_ty, vmem), (1, nat, addr_tm)]);
                        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
                        let rld = tp.refl(ld_tm);
                        let rw32 = tp.app2_eq(lt_c, rld, p32_eq);
                        let l32_lt_n = tp.eq_mp(rw32, l32_lt);
                        let p32_n = mk_cf_num(tp.arena_mut(), 1u64 << 32);
                        let p32_lt = prove_num_lt_p64(&mut tp, 1u64 << 32)?;
                        let ltr_i = tp.inst_term(lt_tr_th, vec![(0, nat, ld_tm), (1, nat, p32_n), (2, nat, p64_c)]);
                        tp.mp_many(l, ltr_i, &[l32_lt_n, p32_lt])
                    } else {
                        tp.inst_term(lt64_th, vec![(0, mem_ty, vmem), (1, nat, addr_tm)])
                    };
                    let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, ld_tm)]);
                    let r3 = tp.mp(l, rep_i, ld_lt_p64);
                    (tp.app_eq(bv_c, ld_rw), r3, 2u8)
                };
                let (st_eq, nr, st2, val_bv) = simplify_step_val_bv(&mut tp, st_eq, b_eq)?;
                let scd_i = tp.inst_term(
                    scd_th,
                    vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                );
                let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                let rs = tp.inst_term(
                    rseq_th,
                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                );
                let r1 = tp.app_eq(rep_c, rs);
                let new_eq = tp.trans(r1, r3);
                let new_sv = match kind_tag {
                    0 => SymVal::Sym(bl_p, new_eq),
                    1 => SymVal::Sym(bl_c_tm, new_eq),
                    _ => SymVal::MemLoad {
                        addr,
                        width,
                        eq: new_eq,
                    },
                };
                update_sym_others(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(new_sv);
                cur_f = mk_nat_pred(tp.arena_mut(), cur_f);
                cur_regs = nr;
                cur_acc = nacc;
            }
            OP_ADD => {
                let sa = sym_regs[usize::from(fa)]
                    .clone()
                    .ok_or_else(|| format!("pc {pc}: ADD missing fa {fa}"))?;
                let sb = sym_regs[usize::from(fb)]
                    .clone()
                    .ok_or_else(|| format!("pc {pc}: ADD missing fb {fb}"))?;
                let st_eq = prove_vm_step_at_pc_norm(
                    core,
                    &mut tp,
                    &bundle.chkvm,
                    num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    pc,
                    cur_regs,
                    vmem,
                    vro,
                    &[],
                )?;
                let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                enum AddKind {
                    Const(u64),
                    Sym(TermId),
                }
                let (b_eq, r3, add_kind) = match (sa, sb) {
                    (SymVal::Const(va, ea), SymVal::Const(vb, eb)) => {
                        let sum_v = va + vb;
                        let s1 = tp.app2_eq(add_c, ea, eb);
                        let s2 = checker_forge::prove_cf_add(&mut tp, prov, num, va, vb);
                        let s_eq = tp.trans(s1, s2);
                        let r3 = prove_bv64_of_num_id(core, &mut tp, bundle, sum_v)?;
                        (tp.app_eq(bv_c, s_eq), r3, AddKind::Const(sum_v))
                    }
                    (SymVal::Sym(ta, ea), SymVal::Const(136, eb)) if ta == bl_p => {
                        let s_eq = tp.app2_eq(add_c, ea, eb);
                        let lt_p64 = le_max_imp_lt_p64(&mut tp, bl_p_plus_136, bl_p_136_le_max);
                        let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, bl_p_plus_136)]);
                        let r3 = tp.mp(l, rep_i, lt_p64);
                        (tp.app_eq(bv_c, s_eq), r3, AddKind::Sym(bl_p_plus_136))
                    }
                    (SymVal::Sym(ta, ea), SymVal::Sym(tb, eb))
                        if ta == bl_p_plus_136 && tb == bl_c_tm =>
                    {
                        let s_eq = tp.app2_eq(add_c, ea, eb);
                        let lt_p64 = le_max_imp_lt_p64(&mut tp, bl_p_136_c, bl_p_136_c_le_max);
                        let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, bl_p_136_c)]);
                        let r3 = tp.mp(l, rep_i, lt_p64);
                        (tp.app_eq(bv_c, s_eq), r3, AddKind::Sym(bl_p_136_c))
                    }
                    (a_sv, b_sv) => {
                        return Err(format!(
                            "pc {pc}: unsupported ADD operands ({:?}, {:?})",
                            a_sv.eq_step().concl,
                            b_sv.eq_step().concl
                        ));
                    }
                };
                let (st_eq, nr, st2, val_bv) = simplify_step_val_bv(&mut tp, st_eq, b_eq)?;
                let scd_i = tp.inst_term(
                    scd_th,
                    vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                );
                let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                let rs = tp.inst_term(
                    rseq_th,
                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                );
                let r1 = tp.app_eq(rep_c, rs);
                let new_eq = tp.trans(r1, r3);
                let new_sv = match add_kind {
                    AddKind::Const(v) => SymVal::Const(v, new_eq),
                    AddKind::Sym(t) => SymVal::Sym(t, new_eq),
                };
                update_sym_others(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(new_sv);
                cur_f = mk_nat_pred(tp.arena_mut(), cur_f);
                cur_regs = nr;
                cur_acc = nacc;
            }
            OP_EQ | OP_LTU => {
                let sa = sym_regs[usize::from(fa)]
                    .clone()
                    .ok_or_else(|| format!("pc {pc}: CMP missing fa {fa}"))?;
                let sb = sym_regs[usize::from(fb)]
                    .clone()
                    .ok_or_else(|| format!("pc {pc}: CMP missing fb {fb}"))?;
                let st_eq = prove_vm_step_at_pc_norm(
                    core,
                    &mut tp,
                    &bundle.chkvm,
                    num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    pc,
                    cur_regs,
                    vmem,
                    vro,
                    &[],
                )?;
                let reg_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let cond_c = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![nat]);
                let n1_u = mk_nat_suc(tp.arena_mut(), nz);
                let cmp_c = if op == OP_EQ { eq_nat_c } else { lt_c };
                let cmp_rw = tp.app2_eq(cmp_c, sa.eq_step(), sb.eq_step());
                let rn1 = tp.refl(n1_u);
                let rnz = tp.refl(nz);
                let rw = tp.app_many_eq(cond_c, &[cmp_rw, rn1, rnz]);
                let b_rw = tp.app_eq(bv_c, rw);
                let (st_eq, nr, st2, val_bv) = simplify_step_val_bv(&mut tp, st_eq, b_rw)?;
                let scd_i = tp.inst_term(
                    scd_th,
                    vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)],
                );
                let nacc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                let rs = tp.inst_term(
                    rseq_th,
                    vec![(0, regs_ty, cur_regs), (1, nat, reg_tm), (2, bv, val_bv)],
                );
                let new_eq = tp.app_eq(rep_c, rs);
                let new_sv = if op == OP_EQ {
                    SymVal::CmpEq {
                        lhs_kind: Box::new(sa),
                        rhs_kind: Box::new(sb),
                        eq: new_eq,
                    }
                } else {
                    SymVal::CmpLt { eq: new_eq }
                };
                update_sym_others(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(new_sv);
                cur_f = mk_nat_pred(tp.arena_mut(), cur_f);
                cur_regs = nr;
                cur_acc = nacc;
            }
            OP_JZ => {
                let target = usize::from(u16::from_le_bytes([fa, fb]));
                let (sink_res_c, sink_ne) = if target == pc_reject {
                    (tp.arena_mut().mk_const0(C_VM_REJECT), rej_ne)
                } else if target == pc_fallback {
                    (tp.arena_mut().mk_const0(C_VM_FALLBACK), fb_ne)
                } else {
                    return Err(format!("pc {pc}: unexpected prefix JZ target {target}"));
                };
                let st_eq = prove_vm_step_at_pc_norm(
                    core,
                    &mut tp,
                    &bundle.chkvm,
                    num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    pc,
                    cur_regs,
                    vmem,
                    vro,
                    &[],
                )?;
                let sink_eq = prove_vm_step_at_pc_norm(
                    core,
                    &mut tp,
                    &bundle.chkvm,
                    num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    target,
                    cur_regs,
                    vmem,
                    vro,
                    &[],
                )?;
                let rc_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let rc_bv = tp.arena_mut().mk_app(cur_regs, rc_tm);
                let rc_n = mk_nat_of_bv64(tp.arena_mut(), rc_bv);
                let cond_tm = tp.arena_mut().mk_eq_typed(nat, rc_n, nz);
                let target_tm = mk_cf_num(tp.arena_mut(), target as u64);
                let next_pc_tm = mk_cf_num(tp.arena_mut(), (pc + 1) as u64);
                let jzg_i = tp.inst_term(
                    jzg_th,
                    vec![
                        (0, prog_ty, prog_tm),
                        (1, nat, cur_f),
                        (2, regs_ty, cur_regs),
                        (3, nat, pc_tm),
                        (4, nat, target_tm),
                        (5, nat, next_pc_tm),
                        (6, mem_ty, vmem),
                        (7, nat, vro),
                        (8, b, cond_tm),
                        (9, res_ty, sink_res_c),
                    ],
                );
                let guard_cj = tp.mp_many(l, jzg_i, &[st_eq, sink_eq, sink_ne, cur_acc]);
                let ncond = tp.conj_l(l, guard_cj);
                let nacc = tp.conj_r(l, guard_cj);

                if let Some(SymVal::CmpEq {
                    lhs_kind,
                    rhs_kind,
                    eq: rc_eq,
                }) = sym_regs[usize::from(dst)].clone()
                {
                    let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
                    let rnz = tp.refl(nz);
                    let eq_rw = tp.app2_eq(eq_nat_c, rc_eq, rnz);
                    let n_rw = tp.app_eq(not_c, eq_rw);
                    let ncond_rw = tp.eq_mp(n_rw, ncond);
                    let (_, _, cond_rhs) = dest_eq_res(&tp, rc_eq.concl, "pref jz cond_rhs")?;
                    let (_, bv_inner) = dest_app_res(&tp, cond_rhs, "pref jz bv")?;
                    let (_, cond_inner) = dest_app_res(&tp, bv_inner, "pref jz ci")?;
                    let (cp1, _) = dest_app_res(&tp, cond_inner, "pref jz cp1")?;
                    let (cp2, _) = dest_app_res(&tp, cp1, "pref jz cp2")?;
                    let (_, eq_prop) = dest_app_res(&tp, cp2, "pref jz prop")?;
                    let c01_i = tp.inst_term(c01_th, vec![(0, b, eq_prop)]);
                    let eq_fact = tp.mp(l, c01_i, ncond_rw);

                    match (*lhs_kind, *rhs_kind) {
                        (SymVal::Sym(t, _), SymVal::Const(284, _)) if t == bl_p_plus_136 => {
                            let ac_i = tp.inst_term(ac_th, vec![(0, nat, n136), (1, nat, bl_p)]);
                            let s1 = tp.trans(ac_i, eq_fact);
                            let a136_148 = checker_forge::prove_cf_add(&mut tp, prov, num, 136, 148);
                            let a136_148_s = tp.sym(a136_148);
                            let s2 = tp.trans(s1, a136_148_s);
                            let acl_i = tp.inst_term(acl_th, vec![(0, nat, n136), (1, nat, bl_p), (2, nat, n148)]);
                            let len_p_148 = tp.mp(l, acl_i, s2);
                            learned_len_p = Some(len_p_148);
                            for slot in &mut sym_regs {
                                if let Some(SymVal::Sym(st, se)) = slot.clone() {
                                    if st == bl_p_plus_136 {
                                        let up = tp.trans(se, eq_fact);
                                        *slot = Some(SymVal::Const(284, up));
                                    }
                                }
                            }
                        }
                        (SymVal::MemLoad { addr, width: 4, .. }, SymVal::Const(val, _)) => {
                            let bs = prove_mem_load32_eq_lits(
                                core,
                                &mut tp,
                                bundle,
                                vmem,
                                addr,
                                val as u32,
                                eq_fact,
                            )?;
                            for (k, st_b) in bs.into_iter().enumerate() {
                                learned_bytes.insert(addr + k as u64, st_b);
                            }
                        }
                        (SymVal::MemLoad { addr, width: 8, .. }, SymVal::Const(val, _)) => {
                            let bs = prove_mem_load64_eq_lits(
                                core,
                                &mut tp,
                                bundle,
                                vmem,
                                addr,
                                val,
                                eq_fact,
                            )?;
                            for (k, st_b) in bs.into_iter().enumerate() {
                                learned_bytes.insert(addr + k as u64, st_b);
                            }
                        }
                        _ => {}
                    }
                }
                cur_f = mk_nat_pred(tp.arena_mut(), cur_f);
                cur_acc = nacc;
            }
            _ => return Err(format!("unexpected opcode {op} in prefix pc {pc}")),
        }
    }

    // ------------------------------------------------------------------------
    // Step A.3: Establish `end_inv_tm cur_regs vmem vro` at `end_pc` and apply `next_safe`!
    // ------------------------------------------------------------------------
    let c2_lenp_end = learned_len_p.ok_or("missing learned C_BYTES_LEN p = 148")?;
    let pref_all_end = {
        let vk = tp.arena_mut().mk_fvar(40, nat);
        let a136_k = mk_nat_add(tp.arena_mut(), n136, vk);
        let m_at_k = tp.arena_mut().mk_app(vmem, a136_k);
        let n_p_k = mk_list_nth(tp.arena_mut(), byte, prefix68_lit, vk);
        let p_at_k = mk_snd(tp.arena_mut(), b, byte, n_p_k);
        let body_k = tp.arena_mut().mk_eq_typed(byte, m_at_k, p_at_k);
        let pred = mk_lam(tp.arena_mut(), 40, nat, body_k);

        let mut cur_all = if let Some(prev_all) = prev_pref_opt {
            prev_all
        } else {
            let h0 = mk_nat_lt(tp.arena_mut(), vk, nz);
            let a0 = tp.assume(h0);
            let nlt_i = tp.inst_term(nlt0_th, vec![(0, nat, vk)]);
            let fls = tp.not_elim(l, nlt_i, a0);
            let g = tp.false_elim(l, fls, body_k);
            let d = tp.disch(l, h0, g);
            tp.forall_intro(l, 40, nat, d)
        };
        for m in start_k..end_k {
            let addr = 136u64 + m as u64;
            let m_eq = learned_bytes
                .get(&addr)
                .copied()
                .ok_or_else(|| format!("missing learned byte at addr {addr}"))?;
            let add_eq = checker_forge::prove_cf_add(&mut tp, prov, num, 136, m as u64);
            let nth_eq = prove_bytes_lit_nth_snd(core, &mut tp, prov, num, &expected_pkg[..68], m)?;
            let m_rw = tp.app_eq(vmem, add_eq);
            let nth_s = tp.sym(nth_eq);
            let eq_m = tp.trans_chain(&[m_rw, m_eq, nth_s]);
            let m_tm = mk_cf_num(tp.arena_mut(), m as u64);
            let m1_tm = mk_cf_num(tp.arena_mut(), (m + 1) as u64);
            let bm = tp.beta(pred, m_tm);
            let case_m = tp.eq_mp_rev(bm, eq_m);

            let suc_eq = prove_cf_suc(&mut tp, prov, num, m as u64);
            let h_lt = mk_nat_lt(tp.arena_mut(), vk, m1_tm);
            let a_lt = tp.assume(h_lt);
            let rk = tp.refl(vk);
            let rw = tp.app2_eq(lt_c, rk, suc_eq);
            let k_lt_sm = tp.eq_mp_rev(rw, a_lt);
            let lso_i = tp.inst_term(lt_suc_or_eq, vec![(0, nat, vk), (1, nat, m_tm)]);
            let or_th = tp.mp(l, lso_i, k_lt_sm);
            let k_lt_m = mk_nat_lt(tp.arena_mut(), vk, m_tm);
            let k_eq_m = tp.arena_mut().mk_eq_typed(nat, vk, m_tm);
            let br_l = {
                let al = tp.assume(k_lt_m);
                let fe = tp.forall_elim(l, cur_all, vk);
                let pm = tp.mp(l, fe, al);
                tp.disch(l, k_lt_m, pm)
            };
            let br_r = {
                let ar = tp.assume(k_eq_m);
                let rw_p = tp.app_eq(pred, ar);
                let pk_app = tp.eq_mp_rev(rw_p, case_m);
                let bvk = tp.beta(pred, vk);
                let pk = tp.eq_mp(bvk, pk_app);
                tp.disch(l, k_eq_m, pk)
            };
            let pk = tp.or_elim(l, or_th, br_l, br_r);
            let d = tp.disch(l, h_lt, pk);
            cur_all = tp.forall_intro(l, 40, nat, d);
        }
        cur_all
    };

    let get_const_eq = |r: u8, want: u64| -> Result<Step, String> {
        match sym_regs[usize::from(r)] {
            Some(SymVal::Const(v, eq)) if v == want => Ok(eq),
            _ => Err(format!("expected reg {r} == Const({want}) at segment end")),
        }
    };

    let end_inv_body = match end_b {
        PrefixBoundary::Mid { cur_val, .. } => {
            let eq_cur = get_const_eq(r_cur, cur_val)?;
            let eq_end = get_const_eq(r_pkg_end, 284)?;
            let t45 = tp.conj(l, eq_end, pref_all_end);
            let t35 = tp.conj(l, eq_cur, t45);
            let t25 = tp.conj(l, c2_lenp_end, t35);
            tp.conj(l, eq_m0, t25)
        }
        PrefixBoundary::LoopHdr { .. } => {
            let eq_ctx_148 = get_const_eq(r_ctx, 148)?;
            let eq_lhs_204 = get_const_eq(r_lhs, 204)?;
            let eq_rhs_244 = get_const_eq(r_rhs, 244)?;
            let eq_rem_40 = get_const_eq(r_rem, 40)?;
            let r40 = tp.refl(n40);
            let le40 = prove_cf_le(&mut tp, prov, num, 40, 40)?;
            let rw_c4 = tp.app2_eq(le_c, eq_rem_40, r40);
            let c4_init = tp.eq_mp_rev(rw_c4, le40);
            let c5_init = {
                let s1 = tp.app2_eq(add_c, eq_ctx_148, eq_rem_40);
                let s2 = checker_forge::prove_cf_add(&mut tp, prov, num, 148, 40);
                tp.trans(s1, s2)
            };
            let c6_init = {
                let s1 = tp.app2_eq(add_c, eq_lhs_204, eq_rem_40);
                let s2 = checker_forge::prove_cf_add(&mut tp, prov, num, 204, 40);
                tp.trans(s1, s2)
            };
            let c7_init = {
                let s1 = tp.app2_eq(add_c, eq_rhs_244, eq_rem_40);
                let s2 = checker_forge::prove_cf_add(&mut tp, prov, num, 244, 40);
                tp.trans(s1, s2)
            };
            let c8_init = {
                let vi = tp.arena_mut().mk_fvar(41, nat);
                let r_rem_n = {
                    let (_, lhs_r, _) = dest_eq_res(&tp, eq_rem_40.concl, "rem0")?;
                    lhs_r
                };
                let done_tm = mk_nat_sub(tp.arena_mut(), n40, r_rem_n);
                let h_lt = mk_nat_lt(tp.arena_mut(), vi, done_tm);
                let a_lt = tp.assume(h_lt);
                let s1 = tp.app2_eq(sub_c, r40, eq_rem_40);
                let s2 = prove_cf_sub(&mut tp, prov, num, 40, 40)?;
                let sub0 = tp.trans(s1, s2);
                let rvi = tp.refl(vi);
                let rw = tp.app2_eq(lt_c, rvi, sub0);
                let i_lt_0 = tp.eq_mp(rw, a_lt);
                let nlt_i = tp.inst_term(nlt0_th, vec![(0, nat, vi)]);
                let fls = tp.not_elim(l, nlt_i, i_lt_0);
                let a148 = mk_nat_add(tp.arena_mut(), n148, vi);
                let a204 = mk_nat_add(tp.arena_mut(), n204, vi);
                let a244 = mk_nat_add(tp.arena_mut(), n244, vi);
                let mc = tp.arena_mut().mk_app(vmem, a148);
                let ml = tp.arena_mut().mk_app(vmem, a204);
                let mr = tp.arena_mut().mk_app(vmem, a244);
                let e1 = tp.arena_mut().mk_eq_typed(byte, ml, mc);
                let e2 = tp.arena_mut().mk_eq_typed(byte, mr, mc);
                let g_conj = mk_c_and(tp.arena_mut(), e1, e2);
                let g = tp.false_elim(l, fls, g_conj);
                let d = tp.disch(l, h_lt, g);
                tp.forall_intro(l, 41, nat, d)
            };
            let t78 = tp.conj(l, c7_init, c8_init);
            let t68 = tp.conj(l, c6_init, t78);
            let t58 = tp.conj(l, c5_init, t68);
            let t48 = tp.conj(l, c4_init, t58);
            let t38 = tp.conj(l, pref_all_end, t48);
            let t28 = tp.conj(l, c2_lenp_end, t38);
            tp.conj(l, eq_m0, t28)
        }
        PrefixBoundary::Init => unreachable!(),
    };
    let b_end = tp.beta_n(end_inv_tm, &[cur_regs, vmem, vro]);
    let end_inv_app = tp.eq_mp_rev(b_end, end_inv_body);

    let s_u_end = tp.inst_term(
        s_u,
        vec![
            (0, prog_ty, prog_tm),
            (1, nat, end_pc_tm),
            (2, inv_ty, end_inv_tm),
            (3, b, prov_p),
        ],
    );
    let next_safe_all = tp.eq_mp(s_u_end, next_safe);
    let sat_end_f = tp.forall_elim(l, next_safe_all, cur_f);
    let sat_u_end = tp.inst_term(
        sat_u,
        vec![
            (0, prog_ty, prog_tm),
            (1, nat, cur_f),
            (2, nat, end_pc_tm),
            (3, inv_ty, end_inv_tm),
            (4, b, prov_p),
        ],
    );
    let sat_end_all = tp.eq_mp(sat_u_end, sat_end_f);
    let sat_end_st = tp.forall_elim_many(l, sat_end_all, &[cur_regs, vmem, vro]);
    let prov_p_done = tp.mp_many(l, sat_end_st, &[end_inv_app, cur_acc]);

    let sat_start = {
        let d_st = tp.disch_many(l, &[start_inv_app, acc_start_tm], prov_p_done);
        let all_st = tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], d_st);
        let sat_u_s = tp.inst_term(
            sat_u,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, vf),
                (2, nat, start_pc_tm),
                (3, inv_ty, start_inv_tm),
                (4, b, prov_p),
            ],
        );
        tp.eq_mp_rev(sat_u_s, all_st)
    };
    let safe_start_raw = {
        let all_f = tp.forall_intro(l, 13, nat, sat_start);
        let s_u_s = tp.inst_term(
            s_u,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, start_pc_tm),
                (2, inv_ty, start_inv_tm),
                (3, b, prov_p),
            ],
        );
        tp.eq_mp_rev(s_u_s, all_f)
    };

    if matches!(start_b, PrefixBoundary::Init) {
        let b_init_hpc = tp.beta_n(init_inv_tm, &[vh, vp, vc]);
        let safe_c = tp.arena_mut().mk_const0(checker_forge::C_CF_SAFE);
        let r_prog = tp.refl(prog_tm);
        let r_nz = tp.refl(nz);
        let r_pp = tp.refl(prov_p);
        let rw_safe = tp.app_many_eq(safe_c, &[r_prog, r_nz, b_init_hpc, r_pp]);
        let safe_0 = tp.eq_mp_rev(rw_safe, safe_start_raw);
        let d_safe = tp.disch_many(l, &[len_h_eq, len_env_le], safe_0);
        let h_safe = tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_safe);

        let h_init = {
            let e1 = tp.refl(regs0_tm);
            let e2 = tp.refl(mem0_tm);
            let e3 = tp.refl(ro0_tm);
            let c23 = tp.conj(l, e2, e3);
            let body_th = tp.conj(l, e1, c23);
            let b_i0 = tp.beta_n(init_inv_hpc, &[regs0_tm, mem0_tm, ro0_tm]);
            let app_hpc = tp.eq_mp_rev(b_i0, body_th);
            let c1 = tp.mk_comb(b_init_hpc, e1);
            let c2 = tp.mk_comb(c1, e2);
            let rw = tp.mk_comb(c2, e3);
            let app_tm = tp.eq_mp_rev(rw, app_hpc);
            let d_i = tp.disch_many(l, &[len_h_eq, len_env_le], app_tm);
            tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_i)
        };

        close_checker_soundness(
            core,
            &mut tp,
            bundle,
            &compiled.code,
            prog_tm,
            init_inv_tm,
            h_safe,
            h_init,
            label,
        )
    } else {
        let _ = tp.disch_many(l, &[len_h_eq, len_env_le], safe_start_raw);
        admit_tp(core, &tp, label)
    }
    };

    let b_cut_a = PrefixBoundary::Mid {
        pc: pc_cut_a,
        k_bytes: 12,
        cur_val: 148,
    };
    let b_cut_b = PrefixBoundary::Mid {
        pc: pc_cut_b,
        k_bytes: 52,
        cur_val: 188,
    };
    let b_loop = PrefixBoundary::LoopHdr { pc: loop_hdr_pc };

    let chunk3_h = prove_prefix_segment(
        core,
        b_cut_b,
        b_loop,
        safe_loop_h,
        "e2e_k_ctx0_loop_chunk3",
    )?;
    let chunk2_h = prove_prefix_segment(
        core,
        b_cut_a,
        b_cut_b,
        chunk3_h,
        "e2e_k_ctx0_loop_chunk2",
    )?;
    prove_prefix_segment(
        core,
        PrefixBoundary::Init,
        b_cut_a,
        chunk2_h,
        "e2e_k_ctx0_loop_soundness",
    )
}

// ============================================================================
// Part 3: Live `SeedCore` (`kernel/c99/build/holw-seed`) E2E Test!
// ============================================================================

#[test]
fn pr49_checker_forge_e2e_live_seed_registration_chk_and_replay() {
    let legacy_cas = make_temp_dir("legacy_cas");
    let v2_cas = make_temp_dir("v2_cas");

    // 1. Build demo HOL-W terms & exact Lock 1 §3.2 canonical `encode_pkg` bytes
    let (term_arena, cl_src, cl_dst, cl_other, cl_bad) = build_demo_terms();
    let canon_cl_src = canon_term_from_legacy(&term_arena, cl_src).expect("canon cl_src");
    let canon_cl_dst = canon_term_from_legacy(&term_arena, cl_dst).expect("canon cl_dst");
    assert_eq!(canon_cl_src.len(), 40);
    assert_eq!(canon_cl_dst.len(), 96);
    let eq_bool_prefix = &canon_cl_dst[..16];
    assert_eq!(&canon_cl_dst[16..56], canon_cl_src.as_slice());
    assert_eq!(&canon_cl_dst[56..96], canon_cl_src.as_slice());

    let expected_pkg = encode_pkg_from_arena(&term_arena, &[cl_src], cl_dst).expect("encode_pkg");
    assert_eq!(expected_pkg.len(), 148);
    let sig0_bytes = &expected_pkg[..8];
    assert_eq!(sig0_bytes, &[0u8; 8]);

    // 2. Compile `K_ctx0_loop` from `CheckIR` -> 23-opcode `ChkISA`
    let compiled = build_ctx0_loop_checker(sig0_bytes, &canon_cl_src, eq_bool_prefix);
    assert_eq!(compiled.loops.len(), 1, "expected 1 lowered While loop");
    assert!(compiled.pc_reject.is_some());
    assert!(compiled.pc_fallback.is_some());
    assert_eq!(compiled.accept_pcs.len(), 1);
    println!(
        "K_ctx0_loop compiled: {} instrs ({} bytes), hash={}...",
        compiled.n_instrs,
        compiled.code.len(),
        &compiled.checker_hash.to_hex()[..16]
    );

    // Reference `ChkISA` VM sanity check before proof synthesis
    {
        let claim_hash = hash_v2_thm_from_legacy(&term_arena, cl_dst).expect("hash cl_dst");
        let env_ok = pack_chk_env_bytes(&claim_hash, &expected_pkg, &[]).expect("pack env ok");
        let out_ok = exec_chkisa_ref(&compiled.code, &env_ok, 10_000).expect("exec ok");
        assert_eq!(out_ok.status, VmStatus::Accept, "ref VM must Accept valid pkg");

        let pkg_no_ctx = encode_pkg_from_arena(&term_arena, &[], cl_dst).expect("pkg no ctx");
        let env_no_ctx = pack_chk_env_bytes(&claim_hash, &pkg_no_ctx, &[]).expect("pack no ctx");
        let out_no_ctx = exec_chkisa_ref(&compiled.code, &env_no_ctx, 10_000).expect("exec no ctx");
        assert_eq!(
            out_no_ctx.status,
            VmStatus::Reject,
            "ref VM must Reject missing ctx[0]"
        );

        let pkg_bad_ctx =
            encode_pkg_from_arena(&term_arena, &[cl_other], cl_dst).expect("pkg bad ctx");
        let env_bad_ctx = pack_chk_env_bytes(&claim_hash, &pkg_bad_ctx, &[]).expect("pack bad ctx");
        let out_bad_ctx =
            exec_chkisa_ref(&compiled.code, &env_bad_ctx, 10_000).expect("exec bad ctx");
        assert_eq!(
            out_bad_ctx.status,
            VmStatus::Reject,
            "ref VM must Reject tampered ctx[0]"
        );

        let env_fb = pack_chk_env_bytes(&claim_hash, &expected_pkg, b"x").expect("pack fb");
        let out_fb = exec_chkisa_ref(&compiled.code, &env_fb, 10_000).expect("exec fb");
        assert_eq!(
            out_fb.status,
            VmStatus::Fallback,
            "ref VM must Fallback on non-empty cert"
        );
    }

    // 3. Admit PR-47 reflection theories (`prov_holw_v2` + `chkvm`), `CheckerForgeBundle`,
    //    and synthesize the unconditional `0x07` soundness proof!
    let mut core = Core::open(&legacy_cas).expect("open legacy CAS core");
    let chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let pin_digest_rust =
        compute_pin_reflect_defgraph(&core).expect("compute PIN_REFLECT_DEFGRAPH");
    let n_pr47_entries = core.entries().len();

    let bundle =
        CheckerForgeBundle::from_chkvm(&mut core, chkvm).expect("admit CheckerForgeBundle");
    let sound_thm_legacy = synthesize_ctx0_loop_soundness(
        &mut core,
        &bundle,
        &compiled,
        &expected_pkg,
        &canon_cl_src,
    )
    .expect("synthesize_ctx0_loop_soundness");

    verify_soundness_template_exact(&core, sound_thm_legacy, &compiled.code)
        .expect("verify_soundness_template_exact");
    let sound_thm_obj = core
        .kernel()
        .get_thm(&sound_thm_legacy)
        .expect("soundness thm in kernel");
    assert!(sound_thm_obj.hyps.is_empty());
    assert_eq!(sound_thm_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2, 0);
    println!(
        "Synthesized soundness theorem: used_axioms=0x{:02x}, hyps=0, conditional_bridges=0, total_legacy_entries={}",
        sound_thm_obj.used_axioms.0,
        core.entries().len()
    );

    // 4. LIVE `SeedCore` (`kernel/c99/build/holw-seed`) TEST!
    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(sync.max_axioms & !ALLOWED_AXIOMS_V2, 0);
    assert!(n_pr47_entries > 0);

    let seed_dg = seed.defgraph().expect("SeedCore defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore defgraph() must match PIN_REFLECT_DEFGRAPH exactly"
    );
    println!(
        "Live SeedCore defgraph == PIN_REFLECT_DEFGRAPH ({}...)",
        &hex128(&seed_dg)[..32]
    );

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&sound_thm_legacy)
        .expect("sound_thm v2 digest");
    assert!(
        seed.has_thm(&sound_thm_v2.0).expect("has_thm sound"),
        "SeedCore must hold synthesized soundness theorem"
    );

    let mut all_records = sync.records;
    let holb_src = build_refl_fvar_holb_v2(0);
    let (d_cl_src, rec_src) = seed.admit_holb(&holb_src).expect("admit cl_src");
    all_records.push((rec_src, holb_src));

    let holb_other = build_refl_fvar_holb_v2(1);
    let (d_cl_other, rec_other) = seed.admit_holb(&holb_other).expect("admit cl_other");
    all_records.push((rec_other, holb_other));

    let d_cl_dst_expected =
        hash_v2_thm_from_legacy(&term_arena, cl_dst).expect("hash_v2_thm cl_dst");
    assert!(
        !seed.has_thm(&d_cl_dst_expected.0).expect("has_thm before"),
        "cl_dst must not exist before SeedCore::admit_chk"
    );

    // Negative test 1: 1-byte bytecode mutation MUST BE REJECTED by `SeedCore::register_checker`!
    {
        let mut mutated_code = compiled.code.clone();
        mutated_code[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &mutated_code,
            sound_thm_v2,
            10_000,
            &[Digest128(d_cl_src)],
            &term_arena,
            cl_dst,
            &[],
        )
        .expect("build bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("1-byte mutated bytecode MUST be rejected");
        assert!(
            matches!(err, SeedError::Kernel(_)),
            "expected SeedError::Kernel for 1-byte bytecode mutation, got {err:?}"
        );
        println!("Negative test PASS (1-byte bytecode mutation rejected): {err}");
    }

    // Positive registration via `SeedCore::register_checker`!
    let reg_blob = build_v2_reg_blob(
        &compiled.code,
        sound_thm_v2,
        10_000,
        &[Digest128(d_cl_src)],
        &term_arena,
        cl_dst,
        &[],
    )
    .expect("build_v2_reg_blob");
    let (reg_hash, reg_rec) = seed
        .register_checker(&reg_blob)
        .expect("SeedCore::register_checker MUST accept forged checker");
    assert_eq!(reg_hash, compiled.checker_hash.0);
    let vm_reg = seed.last_vm().expect("last_vm after register");
    assert_eq!(vm_reg.status, 1, "witness run status must be VM_ACCEPT (1)");
    all_records.push((reg_rec, reg_blob));
    println!(
        "Live SeedCore::register_checker ACCEPTED: checker_hash={}..., witness fuel_used={}",
        &hex128(&reg_hash)[..16],
        vm_reg.fuel_used
    );

    // Negative test 2 (Rule 5.4): missing `ctx[0]` (`used = []`) MUST BE REJECTED!
    {
        let chk_missing_ctx = build_v2_chk_blob(
            compiled.checker_hash,
            10_000,
            &[],
            &term_arena,
            cl_dst,
            &[],
        )
        .expect("build chk missing ctx");
        let err = seed
            .admit_chk(&chk_missing_ctx)
            .expect_err("missing ctx[0] MUST be rejected");
        assert!(matches!(err, SeedError::Kernel(_)));
        let vm_out = seed.last_vm().expect("last_vm missing ctx");
        assert_eq!(vm_out.status, 0, "missing ctx[0] must halt with VM_REJECT (0)");
        println!(
            "Negative test PASS (missing ctx[0] Rule 5.4 rejected): {err}, vm_status={}",
            vm_out.status
        );
    }

    // Negative test 3 (Rule 5.4): tampered `ctx[0]` (`used = [d_cl_other]`) MUST BE REJECTED!
    {
        let chk_tampered_ctx = build_v2_chk_blob(
            compiled.checker_hash,
            10_000,
            &[Digest128(d_cl_other)],
            &term_arena,
            cl_dst,
            &[],
        )
        .expect("build chk tampered ctx");
        let err = seed
            .admit_chk(&chk_tampered_ctx)
            .expect_err("tampered ctx[0] MUST be rejected");
        assert!(matches!(err, SeedError::Kernel(_)));
        let vm_out = seed.last_vm().expect("last_vm tampered ctx");
        assert_eq!(
            vm_out.status, 0,
            "tampered ctx[0] must halt with VM_REJECT (0)"
        );
        println!(
            "Negative test PASS (tampered ctx[0] Rule 5.4 rejected): {err}, vm_status={}",
            vm_out.status
        );
    }

    // Negative test 4 (`While` loop): tampered claim `(x0 = x0) = (x1 = x1)` MUST BE REJECTED!
    {
        let chk_bad_claim = build_v2_chk_blob(
            compiled.checker_hash,
            10_000,
            &[Digest128(d_cl_src)],
            &term_arena,
            cl_bad,
            &[],
        )
        .expect("build chk bad claim");
        let err = seed
            .admit_chk(&chk_bad_claim)
            .expect_err("tampered claim MUST be rejected by While loop");
        assert!(matches!(err, SeedError::Kernel(_)));
        let vm_out = seed.last_vm().expect("last_vm bad claim");
        assert_eq!(
            vm_out.status, 0,
            "tampered claim must halt with VM_REJECT (0)"
        );
        println!(
            "Negative test PASS (tampered claim rejected by While loop): {err}, vm_status={}",
            vm_out.status
        );
    }

    // Negative test 5 (`Fallback` sink): non-empty cert halts with `VM_FALLBACK (2)`!
    {
        let chk_fb = build_v2_chk_blob(
            compiled.checker_hash,
            10_000,
            &[Digest128(d_cl_src)],
            &term_arena,
            cl_dst,
            b"nonempty",
        )
        .expect("build chk fallback");
        let err = seed
            .admit_chk(&chk_fb)
            .expect_err("Fallback cert MUST be rejected by kernel");
        assert!(matches!(err, SeedError::Kernel(_)));
        let vm_out = seed.last_vm().expect("last_vm fallback");
        assert_eq!(
            vm_out.status, 2,
            "non-empty cert must halt with VM_FALLBACK (2)"
        );
        println!(
            "Negative test PASS (Fallback HALT 2 rejected): {err}, vm_status={}",
            vm_out.status
        );
    }

    // Positive live `.chk` admission via `SeedCore::admit_chk`!
    let chk_blob = build_v2_chk_blob(
        compiled.checker_hash,
        10_000,
        &[Digest128(d_cl_src)],
        &term_arena,
        cl_dst,
        &[],
    )
    .expect("build_v2_chk_blob");
    let (d_admitted, chk_rec) = seed
        .admit_chk(&chk_blob)
        .expect("SeedCore::admit_chk MUST admit valid claim");
    assert_eq!(d_admitted, d_cl_dst_expected.0);
    assert!(
        seed.has_thm(&d_admitted).expect("has_thm after admit_chk"),
        "admitted theorem must now be in SeedCore"
    );
    let vm_chk = seed.last_vm().expect("last_vm after admit_chk");
    assert_eq!(vm_chk.status, 1, "admit_chk status must be VM_ACCEPT (1)");
    all_records.push((chk_rec, chk_blob));
    let (live_tip, live_entries) = seed.tip().expect("live tip");
    assert_eq!(live_entries as usize, all_records.len());
    println!(
        "Live SeedCore::admit_chk ACCEPTED: thm={}..., fuel_used={}, entries={}",
        &hex128(&d_admitted)[..16],
        vm_chk.fuel_used,
        live_entries
    );
    seed.close().expect("close live SeedCore");

    // 5. Write entire v2 CAS ledger & replay cleanly from genesis via external `holw-seed replay`!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../kernel/c99/build/holw-seed");
    assert!(
        seed_bin.is_file(),
        "expected compiled holw-seed binary at {}",
        seed_bin.display()
    );

    let replay_out = Command::new(&seed_bin)
        .arg("replay")
        .arg("--cas")
        .arg(&v2_cas)
        .output()
        .expect("run holw-seed replay");
    assert!(
        replay_out.status.success(),
        "holw-seed replay failed: stderr={}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout)
        .trim()
        .to_string();
    let expected_replay_line = format!("tip {} entries {}", hex128(&live_tip), live_entries);
    assert_eq!(
        replay_stdout, expected_replay_line,
        "genesis replay tip/entries must match live SeedCore exactly"
    );
    println!("Live `holw-seed replay --cas` PASS: {replay_stdout}");

    let has_thm_out = Command::new(&seed_bin)
        .arg("has-thm")
        .arg("--cas")
        .arg(&v2_cas)
        .arg(hex128(&d_admitted))
        .output()
        .expect("run holw-seed has-thm");
    assert!(
        has_thm_out.status.success(),
        "holw-seed has-thm failed after genesis replay"
    );
    println!("Live `holw-seed has-thm --cas` PASS for admitted .chk theorem!");

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}
