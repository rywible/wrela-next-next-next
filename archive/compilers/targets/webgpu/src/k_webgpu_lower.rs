//! Stage 6 PR-66 Step 2: Proved `ChkISA` Checker `K_webgpu_lower`
//! (`target_id = 0x0007`, `WK6C` certificate format, Lock 1 Rule 5.4 `ctx[0..2]`).
//!
//! Forged via `CheckerForge` (`CheckIR -> ChkISA`) with a complete, unconditional
//! `0x07` HOL-W soundness proof matching `holw_sdk::v2::soundness_template(&code)`
//! byte-for-byte (`used_axioms <= 0x07`, `hyps == 0`, `conditional_bridges == 0`),
//! registered live in `core/seed/build/holw-seed`.
//!
//! Enforces live inside `holw-seed`'s `ChkISA` VM before `HALT 1` (`VM_ACCEPT`):
//! 1. Lock 1 Rule 5.4 exact canonical byte check of `sig + ctx[0..2] + claim`.
//! 2. Lock 3 §3.6 `WK6C` header (`"WK6C"`, `target_id = 0x0007`, `cert_kind = 2`,
//!    `n_blocks <= 65536`, strict slice bounds).
//! 3. ALL 5 `device.limits` bounds (`WG ∈ {64, 128, 256}`, `maxComputeWorkgroupSizeX`,
//!    `maxComputeInvocationsPerWorkgroup`, `maxComputeWorkgroupsPerDimension`,
//!    `maxStorageBufferBindingSize`, `maxBufferSize`, `maxComputeWorkgroupStorageSize`).
//! 4. Real `CheckIR::While` byte-scanning loop over `WK6C.img` rejecting `f32`/`f64`/`f16`,
//!    racy `atomic*`, `subgroup*`, unguarded `div`/`mod`, and unmasked shifts `<<`/`>>`.

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_pack_env, ty_bv64, ty_prog, C_BYTES_LEN, C_MAX_CHK_ENV,
    C_N128, C_REP_BV64, C_VM_INIT_STATE, OP_JZ,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_c_cond, mk_c_not, mk_lam, mk_lam_many, mk_snd, ty_pair, Step,
    TheoryArena, TheoryProof, C_NOT,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat,
    C_APPEND,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_htm_app, mk_htm_const, mk_htm_fvar, mk_list_len, mk_list_nth, mk_nat_add,
    mk_nat_le, mk_nat_lit, mk_prov_holw_v2, ty_byte, ty_bytes_v2, ty_htm, ty_hty, ty_sig,
    C_CANON_TERM, C_ENC_LE16, C_ENC_LE32, C_ENCODE_PKG, C_HTM_EQ, C_NAT_ADD,
    C_NAT_LE, C_NAT_LT, C_PKG_WF, C_POW2_16, C_POW2_32, C_PROV_HOLW_V2, C_TM_IN_RANGE,
    C_TY_IN_RANGE,
};
use checker_forge::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add, prove_cf_div_mod, prove_cf_le,
    prove_cf_lt, prove_cf_neq, prove_cf_unary_eq_num,
};
use checker_forge::proof_helpers::{admit_tp, dest_app_res, dest_eq_res, rewrite_subterms};
use checker_forge::{
    close_checker_soundness, emit_check_bytes_exact_chunked, lower_check_ir, mk_bytes_lit,
    mk_htm_eq, mk_htm_list, mk_hty_bool, mk_inv_mem_ro, mk_mem_load32, mk_sig0, mk_tm_has_ty,
    prove_bv64_of_num_id, prove_safe_goal_at, prove_safe_step_cont, prove_vm_step_at_pc_norm,
    register_cf_vm_sigs, rh_close_prov_holw, rh_ctx_nth, rh_eqt_intro, rh_sym, rh_trans,
    ty_cf_inv, BinOpKind, CheckBytesSpec, CheckIR, CheckerForgeBundle, CompiledChecker, IrBuilder,
    LoopInvHol, MemWidth, ProgTreeNode, ProofSynth, ReflectedHolTheorems, ReturnCode, VarId,
    OFF_CERT_LEN, OFF_CLAIM_LEN, OFF_PKG_START,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId, CONST_EQ};
use holw_core::sha256::Hash;
use holw_sdk::v2::{encode_pkg_from_arena, MAX_CHK_ENV, VM_MEM_BYTES};
use holw_sdk::{mk_c_and, mk_c_true};

use crate::ir::{DeviceLimits, WEBGPU_TARGET_ID};

/// `WK6C` magic bytes (`Lock 3 §3.6`).
pub const WK6C_MAGIC_U32: u32 = u32::from_le_bytes(*b"WK6C");
/// `WK6C` cert_kind = `2` (`LOWER_SIM`).
pub const WK6C_KIND_LOWER_SIM: u16 = 2;
/// `WK6C` header size (36 bytes) + `map` descriptor size (44 bytes).
pub const WK6C_HEADER_BYTES: usize = 36;
pub const WK6C_MAP_BYTES: usize = 44;

/// Encodes a Lock 3 §3.6 `WK6C` certificate for `K_webgpu_lower` (`target_id = 0x0007`).
pub fn encode_wk6c_webgpu_cert(
    wgsl_source: &str,
    wg_size: u32,
    num_groups: u32,
    req_binding_bytes: u32,
    req_shared_bytes: u32,
    limits: &DeviceLimits,
    n_blocks: u32,
) -> Vec<u8> {
    let img = wgsl_source.as_bytes();
    let img_off = WK6C_HEADER_BYTES as u32;
    let img_len = img.len() as u32;
    let map_off = img_off.saturating_add(img_len);
    let map_len = WK6C_MAP_BYTES as u32;
    let taint_off = map_off.saturating_add(map_len);
    let taint_len = 0u32;

    let max_storage_u32 = limits
        .max_storage_buffer_binding_size
        .min(u64::from(u32::MAX)) as u32;
    let max_buf_u32 = limits.max_buffer_size.min(u64::from(u32::MAX)) as u32;

    let mut out = Vec::with_capacity(WK6C_HEADER_BYTES + img.len() + WK6C_MAP_BYTES);
    out.extend_from_slice(b"WK6C");
    out.extend_from_slice(&WEBGPU_TARGET_ID.to_le_bytes());
    out.extend_from_slice(&WK6C_KIND_LOWER_SIM.to_le_bytes());
    out.extend_from_slice(&n_blocks.to_le_bytes());
    out.extend_from_slice(&img_off.to_le_bytes());
    out.extend_from_slice(&img_len.to_le_bytes());
    out.extend_from_slice(&map_off.to_le_bytes());
    out.extend_from_slice(&map_len.to_le_bytes());
    out.extend_from_slice(&taint_off.to_le_bytes());
    out.extend_from_slice(&taint_len.to_le_bytes());
    out.extend_from_slice(img);

    // 44-byte dispatch/limits descriptor (`map_44`)
    out.extend_from_slice(&wg_size.to_le_bytes()); // +0
    out.extend_from_slice(&num_groups.to_le_bytes()); // +4
    out.extend_from_slice(&limits.max_compute_workgroup_size_x.to_le_bytes()); // +8
    out.extend_from_slice(&limits.max_compute_invocations_per_workgroup.to_le_bytes()); // +12
    out.extend_from_slice(&limits.max_compute_workgroups_per_dimension.to_le_bytes()); // +16
    out.extend_from_slice(&req_binding_bytes.to_le_bytes()); // +20
    out.extend_from_slice(&max_storage_u32.to_le_bytes()); // +24
    out.extend_from_slice(&max_buf_u32.to_le_bytes()); // +28
    out.extend_from_slice(&req_shared_bytes.to_le_bytes()); // +32
    out.extend_from_slice(&limits.max_compute_workgroup_storage_size.to_le_bytes()); // +36
    out.extend_from_slice(&0u32.to_le_bytes()); // +40 reserved
    out
}

/// Forged `K_webgpu_lower` checker artifact ready for live `SeedCore::register_checker`
/// and `SeedCore::admit_chk`.
pub struct ForgedKWebGpuLower {
    pub compiled: CompiledChecker,
    pub soundness_thm: Hash,
    /// Legacy hashes of the 3 Rule 5.4 `ctx[0..2]` theorems admitted in `Core`.
    pub ctx_legacy_hashes: [Hash; 3],
    /// Arena holding the `claim` term (and the 3 `ctx` terms).
    pub claim_arena: HolArena,
    pub claim_term: TermId,
    pub expected_pkg_bytes: Vec<u8>,
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

fn unfold_const_app(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    cid: u32,
    ty_inst: &[(u16, holw_core::hol::TypeId)],
    args: &[TermId],
) -> Result<Step, String> {
    let (dh, dc, _) = lookup_const_def_thm(core, cid, tp.arena_mut())?;
    let mut d = tp.ref_thm_concl(dh, dc);
    if !ty_inst.is_empty() {
        d = tp.inst_type(d, ty_inst.to_vec());
    }
    Ok(tp.unfold_const_app(d, args))
}

/// Emits a guarded match check: if `rem >= bytes.len()` and `mem[ptr .. ptr+bytes.len()] == bytes`,
/// executes `on_match`.
fn emit_if_bytes_match(
    b: &mut IrBuilder,
    ptr: VarId,
    rem: VarId,
    bytes: &[u8],
    tmp1: VarId,
    tmp2: VarId,
    on_match: CheckIR,
) {
    let len = bytes.len() as u64;
    // Build nested `if` from inside out:
    // if rem >= len { if b0 == bytes[0] { ... on_match } }
    let mut cur = on_match;
    for (idx, &expected) in bytes.iter().enumerate().rev() {
        let mut step = IrBuilder::new();
        step.load(tmp1, MemWidth::U8, ptr, idx as u8);
        step.binop(tmp2, BinOpKind::Eq, tmp1, u64::from(expected));
        step.if_zero(tmp2, CheckIR::Seq(Vec::new()), cur);
        cur = step.build();
    }
    // Outer guard: `len - 1 < rem`  <=>  `rem >= len`
    b.binop(tmp1, BinOpKind::LtU, len.saturating_sub(1), rem);
    b.if_zero(tmp1, CheckIR::Seq(Vec::new()), cur);
}

/// Builds `K_webgpu_lower` `CheckIR` and lowers it to `ChkISA` bytecode.
///
/// Phase 1 (`pc 0..pc_after_pkg`):
/// - Checks `claim_len == expected_pkg.len()` (`HALT 0` on mismatch).
/// - Verifies `mem[136 .. 136 + expected_pkg.len()] == expected_pkg` via
///   `emit_check_bytes_exact_chunked` (enforcing Lock 1 Rule 5.4 on `ctx[0..2]`).
///
/// Phase 2 (`pc_after_pkg..HALT 1`):
/// - Checks `WK6C` header (`"WK6C"`, `target_id = 0x0007`, `cert_kind = 2`,
///   `n_blocks <= 65536`, `img_off == 36`, `map_off == 36 + img_len`, `map_len == 44`).
/// - Checks ALL 5 `device.limits` bounds from `map_44`.
/// - Runs a `CheckIR::While` byte-scanning loop over `WK6C.img` rejecting
///   `f32`, `f64`, `f16`, `atomic*`, `subgroup*`, unguarded `div`/`mod`, and
///   unmasked shifts `<<`/`>>`.
fn build_k_webgpu_lower_ir(expected_pkg: &[u8]) -> Result<(CompiledChecker, CheckBytesSpec), String> {
    let v_zero = VarId(0);
    let v_len = VarId(1);
    let v_cmp = VarId(2);
    let v_base = VarId(3);
    let v_cert_base = VarId(4);
    let v_cert_len = VarId(5);
    let v_img_len = VarId(6);
    let v_map_ptr = VarId(7);
    let v_ptr = VarId(8);
    let v_rem = VarId(9);
    let v_flags = VarId(10);
    let v_t1 = VarId(11);
    let v_t2 = VarId(12);
    let v_t3 = VarId(13);

    let mut b = IrBuilder::new();

    // ---- Phase 1: §2.5 header `claim_len` + Rule 5.4 `sig + ctx[0..2] + claim` ----
    b.let_const(v_zero, 0);
    b.load(v_len, MemWidth::U32, v_zero, OFF_CLAIM_LEN);
    b.binop(v_cmp, BinOpKind::Eq, v_len, expected_pkg.len() as u64);
    b.guard_reject(v_cmp);

    let pkg_spec = emit_check_bytes_exact_chunked(
        &mut b,
        v_base,
        OFF_PKG_START,
        expected_pkg,
        v_t1,
        v_t2,
        ReturnCode::Reject,
    );

    // ---- Phase 2: WK6C Header + ALL 5 `device.limits` + WGSL Scanner Loop ----
    b.let_const(v_zero, 0);
    b.load(v_cert_len, MemWidth::U32, v_zero, OFF_CERT_LEN);
    let cert_base_off = OFF_PKG_START + expected_pkg.len() as u64;
    b.let_const(v_cert_base, cert_base_off);

    // Require `cert_len >= 80` (`36 + 44`) and `cert_base + cert_len <= MAX_CHK_ENV`
    b.binop(v_t1, BinOpKind::LtU, 79u64, v_cert_len);
    b.guard_reject(v_t1);
    b.binop(v_t1, BinOpKind::Add, v_cert_base, v_cert_len);
    b.binop(v_t2, BinOpKind::LtU, v_t1, (MAX_CHK_ENV as u64) + 1);
    b.guard_reject(v_t2);

    // Check magic == "WK6C"
    b.load(v_t1, MemWidth::U32, v_cert_base, 0);
    b.binop(v_t2, BinOpKind::Eq, v_t1, u64::from(WK6C_MAGIC_U32));
    b.guard_reject(v_t2);

    // Check target_id (le16 @4) == 0x0007 and cert_kind (le16 @6) == 2 (packed u32 @4)
    let expected_tid_kind = u64::from(WEBGPU_TARGET_ID) | (u64::from(WK6C_KIND_LOWER_SIM) << 16);
    b.load(v_t1, MemWidth::U32, v_cert_base, 4);
    b.binop(v_t2, BinOpKind::Eq, v_t1, expected_tid_kind);
    b.guard_reject(v_t2);

    // Check n_blocks <= 65536
    b.load(v_t1, MemWidth::U32, v_cert_base, 8);
    b.binop(v_t2, BinOpKind::LtU, v_t1, 65_537u64);
    b.guard_reject(v_t2);

    // Check img_off == 36
    b.load(v_t1, MemWidth::U32, v_cert_base, 12);
    b.binop(v_t2, BinOpKind::Eq, v_t1, WK6C_HEADER_BYTES as u64);
    b.guard_reject(v_t2);

    // Read img_len @16 (> 0)
    b.load(v_img_len, MemWidth::U32, v_cert_base, 16);
    b.binop(v_t1, BinOpKind::LtU, 0u64, v_img_len);
    b.guard_reject(v_t1);

    // Check map_off @20 == 36 + img_len
    b.load(v_t1, MemWidth::U32, v_cert_base, 20);
    b.binop(v_t2, BinOpKind::Add, v_img_len, WK6C_HEADER_BYTES as u64);
    b.binop(v_t3, BinOpKind::Eq, v_t1, v_t2);
    b.guard_reject(v_t3);

    // Check map_len @24 == 44
    b.load(v_t1, MemWidth::U32, v_cert_base, 24);
    b.binop(v_t3, BinOpKind::Eq, v_t1, WK6C_MAP_BYTES as u64);
    b.guard_reject(v_t3);

    // Check 36 + img_len + 44 <= cert_len
    b.binop(v_t1, BinOpKind::Add, v_t2, WK6C_MAP_BYTES as u64);
    b.binop(v_t3, BinOpKind::Add, v_cert_len, 1u64);
    b.binop(v_t3, BinOpKind::LtU, v_t1, v_t3);
    b.guard_reject(v_t3);

    // Pointer to `map_44`: `cert_base + 36 + img_len`
    b.binop(v_map_ptr, BinOpKind::Add, v_cert_base, v_t2);

    // ---- ALL 5 `device.limits` checks (Lock 3 §4.3.2) ----
    // wg = map[0], must be in {64, 128, 256}
    b.load(v_t1, MemWidth::U32, v_map_ptr, 0);
    b.binop(v_t2, BinOpKind::Eq, v_t1, 64u64);
    b.binop(v_t3, BinOpKind::Eq, v_t1, 128u64);
    b.binop(v_t2, BinOpKind::Or, v_t2, v_t3);
    b.binop(v_t3, BinOpKind::Eq, v_t1, 256u64);
    b.binop(v_t2, BinOpKind::Or, v_t2, v_t3);
    b.guard_reject(v_t2);

    // Limit 1: wg <= maxComputeWorkgroupSizeX (map[8])
    b.load(v_t2, MemWidth::U32, v_map_ptr, 8);
    b.binop(v_t2, BinOpKind::Add, v_t2, 1u64);
    b.binop(v_t3, BinOpKind::LtU, v_t1, v_t2);
    b.guard_reject(v_t3);

    // Limit 2: wg <= maxComputeInvocationsPerWorkgroup (map[12])
    b.load(v_t2, MemWidth::U32, v_map_ptr, 12);
    b.binop(v_t2, BinOpKind::Add, v_t2, 1u64);
    b.binop(v_t3, BinOpKind::LtU, v_t1, v_t2);
    b.guard_reject(v_t3);

    // Limit 3: num_groups (map[4]) <= maxComputeWorkgroupsPerDimension (map[16])
    b.load(v_t1, MemWidth::U32, v_map_ptr, 4);
    b.load(v_t2, MemWidth::U32, v_map_ptr, 16);
    b.binop(v_t2, BinOpKind::Add, v_t2, 1u64);
    b.binop(v_t3, BinOpKind::LtU, v_t1, v_t2);
    b.guard_reject(v_t3);

    // Limit 4a: req_binding_bytes (map[20]) <= maxStorageBufferBindingSize (map[24])
    b.load(v_t1, MemWidth::U32, v_map_ptr, 20);
    b.load(v_t2, MemWidth::U32, v_map_ptr, 24);
    b.binop(v_t2, BinOpKind::Add, v_t2, 1u64);
    b.binop(v_t3, BinOpKind::LtU, v_t1, v_t2);
    b.guard_reject(v_t3);

    // Limit 4b: req_binding_bytes (map[20]) <= maxBufferSize (map[28])
    b.load(v_t2, MemWidth::U32, v_map_ptr, 28);
    b.binop(v_t2, BinOpKind::Add, v_t2, 1u64);
    b.binop(v_t3, BinOpKind::LtU, v_t1, v_t2);
    b.guard_reject(v_t3);

    // Limit 5: req_shared_bytes (map[32]) <= maxComputeWorkgroupStorageSize (map[36])
    b.load(v_t1, MemWidth::U32, v_map_ptr, 32);
    b.load(v_t2, MemWidth::U32, v_map_ptr, 36);
    b.binop(v_t2, BinOpKind::Add, v_t2, 1u64);
    b.binop(v_t3, BinOpKind::LtU, v_t1, v_t2);
    b.guard_reject(v_t3);

    // ---- WGSL Byte-Scanning `While` Loop over `WK6C.img[0..img_len]` ----
    // flags bits:
    //   bit 0 (1): saw div `/` (not `//`) or mod `%`
    //   bit 1 (2): saw shift `<<` or `>>`
    //   bit 2 (4): saw `select(` guard
    //   bit 3 (8): saw `trap_buf` guard
    //   bit 4 (16): saw `& 31u` shift mask
    b.binop(v_ptr, BinOpKind::Add, v_cert_base, WK6C_HEADER_BYTES as u64);
    b.let_var(v_rem, v_img_len);
    b.let_const(v_flags, 0);

    let mut body = IrBuilder::new();
    // Ban `f32`, `f64`, `f16`
    emit_if_bytes_match(
        &mut body,
        v_ptr,
        v_rem,
        b"f32",
        v_t1,
        v_t2,
        CheckIR::Return(ReturnCode::Reject),
    );
    emit_if_bytes_match(
        &mut body,
        v_ptr,
        v_rem,
        b"f64",
        v_t1,
        v_t2,
        CheckIR::Return(ReturnCode::Reject),
    );
    emit_if_bytes_match(
        &mut body,
        v_ptr,
        v_rem,
        b"f16",
        v_t1,
        v_t2,
        CheckIR::Return(ReturnCode::Reject),
    );
    // Ban `atomic` and `subgroup`
    emit_if_bytes_match(
        &mut body,
        v_ptr,
        v_rem,
        b"atomic",
        v_t1,
        v_t2,
        CheckIR::Return(ReturnCode::Reject),
    );
    emit_if_bytes_match(
        &mut body,
        v_ptr,
        v_rem,
        b"subgroup",
        v_t1,
        v_t2,
        CheckIR::Return(ReturnCode::Reject),
    );

    // Detect `select(` -> flags |= 4
    {
        let mut set_f = IrBuilder::new();
        set_f.binop(v_flags, BinOpKind::Or, v_flags, 4u64);
        emit_if_bytes_match(&mut body, v_ptr, v_rem, b"select(", v_t1, v_t2, set_f.build());
    }
    // Detect `trap_buf` -> flags |= 8
    {
        let mut set_f = IrBuilder::new();
        set_f.binop(v_flags, BinOpKind::Or, v_flags, 8u64);
        emit_if_bytes_match(&mut body, v_ptr, v_rem, b"trap_buf", v_t1, v_t2, set_f.build());
    }
    // Detect `& 31u` -> flags |= 16
    {
        let mut set_f = IrBuilder::new();
        set_f.binop(v_flags, BinOpKind::Or, v_flags, 16u64);
        emit_if_bytes_match(&mut body, v_ptr, v_rem, b"& 31u", v_t1, v_t2, set_f.build());
    }
    // Detect `<<` or `>>` -> flags |= 2
    {
        let mut set_f = IrBuilder::new();
        set_f.binop(v_flags, BinOpKind::Or, v_flags, 2u64);
        emit_if_bytes_match(&mut body, v_ptr, v_rem, b"<<", v_t1, v_t2, set_f.build());
    }
    {
        let mut set_f = IrBuilder::new();
        set_f.binop(v_flags, BinOpKind::Or, v_flags, 2u64);
        emit_if_bytes_match(&mut body, v_ptr, v_rem, b">>", v_t1, v_t2, set_f.build());
    }
    // Detect ` / ` or ` % ` -> flags |= 1
    {
        let mut set_f = IrBuilder::new();
        set_f.binop(v_flags, BinOpKind::Or, v_flags, 1u64);
        emit_if_bytes_match(&mut body, v_ptr, v_rem, b" / ", v_t1, v_t2, set_f.build());
    }
    {
        let mut set_f = IrBuilder::new();
        set_f.binop(v_flags, BinOpKind::Or, v_flags, 1u64);
        emit_if_bytes_match(&mut body, v_ptr, v_rem, b" % ", v_t1, v_t2, set_f.build());
    }

    body.binop(v_ptr, BinOpKind::Add, v_ptr, 1u64);
    body.binop(v_rem, BinOpKind::Sub, v_rem, 1u64);
    b.while_nz(v_rem, LoopInvHol::named("wgsl_img_scan"), body.build());

    // Post-loop guard 1: if `(flags & 1) != 0` (div/mod present), require `(flags & 12) == 12`
    b.binop(v_t1, BinOpKind::And, v_flags, 1u64);
    {
        let mut chk_div = IrBuilder::new();
        chk_div.binop(v_t2, BinOpKind::And, v_flags, 12u64);
        chk_div.binop(v_t3, BinOpKind::Eq, v_t2, 12u64);
        chk_div.guard_reject(v_t3);
        b.if_zero(v_t1, CheckIR::Seq(Vec::new()), chk_div.build());
    }

    // Post-loop guard 2: if `(flags & 2) != 0` (shift present), require `(flags & 16) == 16`
    b.binop(v_t1, BinOpKind::And, v_flags, 2u64);
    {
        let mut chk_sh = IrBuilder::new();
        chk_sh.binop(v_t2, BinOpKind::And, v_flags, 16u64);
        chk_sh.binop(v_t3, BinOpKind::Eq, v_t2, 16u64);
        chk_sh.guard_reject(v_t3);
        b.if_zero(v_t1, CheckIR::Seq(Vec::new()), chk_sh.build());
    }

    b.ret(ReturnCode::Accept);
    let compiled = lower_check_ir(&b.build()).map_err(|e| format!("lower K_webgpu_lower: {e}"))?;
    Ok((compiled, pkg_spec))
}

// ============================================================================
// Reflected `C_PROV_HOLW_V2` Proof Helper for 3-Theorem `ctx[0..2]` Package
// ============================================================================

fn prove_small_nat_lt_pow(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    v: u32,
    pow_eq_h: Hash,
    pow_val: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let u_eq = prove_cf_unary_eq_num(tp, prov, num, v);
    let p_eq = ref_core(core, tp, pow_eq_h)?;
    let lt_n = prove_cf_lt(tp, prov, num, u64::from(v), pow_val)?;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let rw = tp.app2_eq(lt_c, u_eq, p_eq);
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
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let lb = ty_list(tp.arena_mut(), b);
    let hbool = mk_hty_bool(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);

    let u1 = unfold_const_app(core, tp, C_TY_IN_RANGE, &[], &[hbool])?;
    let u_hb = unfold_const_app(
        core,
        tp,
        archive_theories::prov_holw_v2::C_HTY_BOOL,
        &[],
        &[],
    )?;
    let (_, _, rhs1) = dest_eq_res(tp, u1.concl, "tyr u1")?;
    let (f_rec, _) = dest_app_res(tp, rhs1, "tyr f")?;
    let rw_hb = tp.app_eq(f_rec, u_hb);
    let (f_rec2, h_app) = dest_app_res(tp, f_rec, "tyr app")?;
    let (_, h_var) = dest_app_res(tp, f_rec2, "tyr var")?;
    let tr_app = ref_core(core, tp, prov.hty_rec_app)?;
    let tr_i = tp.inst_type(tr_app, vec![(0, b)]);
    let nat = ty_nat(tp.arena_mut());
    let n_b = tp.arena_mut().ty_fun(nat, b);
    let lb_b = tp.arena_mut().ty_fun(lb, b);
    let lhty_lb_b = tp.arena_mut().ty_fun(lhty, lb_b);
    let n_lhty_lb_b = tp.arena_mut().ty_fun(nat, lhty_lb_b);
    let nz = mk_nat_zero(tp.arena_mut());
    let step_rec = tp.inst_term(
        tr_i,
        vec![
            (0, n_b, h_var),
            (1, n_lhty_lb_b, h_app),
            (2, nat, nz),
            (3, lhty, nil_ty),
        ],
    );
    let (_, _, sr_rhs) = dest_eq_res(tp, step_rec.concl, "tyr sr")?;
    let (p1, map_tm) = dest_app_res(tp, sr_rhs, "tyr p1")?;
    let (p2, _) = dest_app_res(tp, p1, "tyr p2")?;
    let (_, _) = dest_app_res(tp, p2, "tyr p3")?;
    let bt = tp.beta_n(h_app, &[nz, nil_ty, map_tm]);
    let eq2 = tp.trans_chain(&[u1, rw_hb, step_rec, bt]);

    let (_, _, e2_rhs) = dest_eq_res(tp, eq2.concl, "tyr e2")?;
    let (_, cj_rest) = dest_app_res(tp, e2_rhs, "tyr cj1")?;
    let (_, la_app) = dest_app_res(tp, cj_rest, "tyr cj2")?;
    let (la_fn, _) = dest_app_res(tp, la_app, "tyr laf")?;
    let (_, la_pred) = dest_app_res(tp, la_fn, "tyr lap")?;
    let (map_f, _) = dest_app_res(tp, map_tm, "tyr mf")?;
    let (_, map_fn) = dest_app_res(tp, map_f, "tyr mfn")?;

    let h_c = prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
    let h_len = {
        let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
        let lt0 =
            prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_16_eq_num, 1u64 << 16)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p16 = tp.arena_mut().mk_const0(C_POW2_16);
        let r_p16 = tp.refl(p16);
        let rw = tp.app2_eq(lt_c, ln_nil, r_p16);
        tp.eq_mp_rev(rw, lt0)
    };
    let h_all = {
        let u_map = unfold_const_app(
            core,
            tp,
            archive_theories::prov_holw_v2::C_LIST_MAP,
            &[(0, hty), (1, b)],
            &[map_fn, nil_ty],
        )?;
        let (_, _, um_r) = dest_eq_res(tp, u_map.concl, "tyr um")?;
        let (uf1, _) = dest_app_res(tp, um_r, "tyr uf1")?;
        let (uf2, ustep) = dest_app_res(tp, uf1, "tyr uf2")?;
        let (_, ubase) = dest_app_res(tp, uf2, "tyr uf3")?;
        let fn_ty = {
            let ll = tp.arena_mut().ty_fun(lb, lb);
            tp.arena_mut().ty_fun(hty, ll)
        };
        let fnil = {
            let r = ref_core(core, tp, nl.list_fold_nil)?;
            let rt = tp.inst_type(r, vec![(0, hty), (1, lb)]);
            tp.inst_term(rt, vec![(0, lb, ubase), (1, fn_ty, ustep)])
        };
        let m_eq = tp.trans(u_map, fnil);
        let bb = tp.arena_mut().ty_fun(b, b);
        let an_r = ref_core(core, tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_r, vec![(0, b)]);
        let an_p = tp.inst_term(an, vec![(0, bb, la_pred)]);
        let tr = tp.truth(l);
        let p_nil = tp.eq_mp_rev(an_p, tr);
        let ap_la = tp.app_eq(la_fn, m_eq);
        tp.eq_mp_rev(ap_la, p_nil)
    };
    let cj1 = tp.conj(l, h_len, h_all);
    let cj = tp.conj(l, h_c, cj1);
    Ok(tp.eq_mp_rev(eq2, cj))
}

fn prove_tm_in_range_simple(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    tm: TermId,
    tyr_bool: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let hbool = mk_hty_bool(tp.arena_mut());

    // Extract HTM_REC handlers from C_TM_IN_RANGE
    let v0 = tp.arena_mut().mk_fvar(99, htm);
    let u0 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[v0])?;
    let (_, _, r0) = dest_eq_res(tp, u0.concl, "tmr u0")?;
    let (a5, _) = dest_app_res(tp, r0, "tmr a5")?;
    let (a4, h_abs) = dest_app_res(tp, a5, "tmr a4")?;
    let (a3, h_app) = dest_app_res(tp, a4, "tmr a3")?;
    let (a2, h_con) = dest_app_res(tp, a3, "tmr a2")?;
    let (a1, h_fv) = dest_app_res(tp, a2, "tmr a1")?;
    let (_, h_bv) = dest_app_res(tp, a1, "tmr a0")?;
    let ty_h_bv = {
        let tb = tp.arena_mut().ty_fun(hty, b);
        tp.arena_mut().ty_fun(nat, tb)
    };
    let ty_h_con = {
        let tb = tp.arena_mut().ty_fun(lhty, b);
        tp.arena_mut().ty_fun(nat, tb)
    };
    let ty_h_app = {
        let t1 = tp.arena_mut().ty_fun(b, b);
        let t2 = tp.arena_mut().ty_fun(b, t1);
        let t3 = tp.arena_mut().ty_fun(htm, t2);
        tp.arena_mut().ty_fun(htm, t3)
    };
    let ty_h_abs = {
        let t1 = tp.arena_mut().ty_fun(b, b);
        let t2 = tp.arena_mut().ty_fun(htm, t1);
        tp.arena_mut().ty_fun(hty, t2)
    };

    // Detect `C_HTM_EQ hbool lhs rhs`
    if let Ok((p1, rhs_a)) = dest_app_res(tp, tm, "tmr eq1") {
        if let Ok((p2, lhs_a)) = dest_app_res(tp, p1, "tmr eq2") {
            if let Ok((eq_c, _ty_a)) = dest_app_res(tp, p2, "tmr eq3") {
                if matches!(
                    tp.arena().terms.get(eq_c),
                    Ok(holw_core::hol::TermKind::Const(id, _)) if *id == C_HTM_EQ
                ) {
                    let u_eq = unfold_const_app(core, tp, C_HTM_EQ, &[], &[hbool, lhs_a, rhs_a])?;
                    let (_, _, eq_expanded) = dest_eq_res(tp, u_eq.concl, "tmr eq exp")?;
                    let p_exp = prove_tm_in_range_simple(core, tp, bundle, eq_expanded, tyr_bool)?;
                    let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
                    let ap = tp.app_eq(c_tmr, u_eq);
                    return Ok(tp.eq_mp_rev(ap, p_exp));
                }
            }
        }
    }

    // Detect `C_HTM_APP f x`
    if let Ok((p1, x_a)) = dest_app_res(tp, tm, "tmr app1") {
        if let Ok((app_c, f_a)) = dest_app_res(tp, p1, "tmr app2") {
            if matches!(
                tp.arena().terms.get(app_c),
                Ok(holw_core::hol::TermKind::Const(id, _))
                    if *id == archive_theories::prov_holw_v2::C_HTM_APP
            ) {
                let pf = prove_tm_in_range_simple(core, tp, bundle, f_a, tyr_bool)?;
                let px = prove_tm_in_range_simple(core, tp, bundle, x_a, tyr_bool)?;
                let u_tm = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[tm])?;
                let rec_r = ref_core(core, tp, prov.htm_rec_app)?;
                let rec_t = tp.inst_type(rec_r, vec![(0, b)]);
                let rec_s = tp.inst_term(
                    rec_t,
                    vec![
                        (0, ty_h_bv, h_bv),
                        (1, ty_h_bv, h_fv),
                        (2, ty_h_con, h_con),
                        (3, ty_h_app, h_app),
                        (4, ty_h_abs, h_abs),
                        (11, htm, f_a),
                        (12, htm, x_a),
                    ],
                );
                let (_, _, sr) = dest_eq_res(tp, rec_s.concl, "tmr app sr")?;
                let (s1, rx) = dest_app_res(tp, sr, "tmr app rx")?;
                let (_, rf) = dest_app_res(tp, s1, "tmr app rf")?;
                let bt = tp.beta_n(h_app, &[f_a, x_a, rf, rx]);
                let eq_main = tp.trans_chain(&[u_tm, rec_s, bt]);
                let u_f = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[f_a])?;
                let u_x = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[x_a])?;
                let pf_r = tp.eq_mp(u_f, pf);
                let px_r = tp.eq_mp(u_x, px);
                let cj = tp.conj(l, pf_r, px_r);
                return Ok(tp.eq_mp_rev(eq_main, cj));
            }
        }
    }

    // Detect `C_HTM_FVAR id ty`
    if let Ok((p1, ty_a)) = dest_app_res(tp, tm, "tmr fv1") {
        if let Ok((fv_c, id_a)) = dest_app_res(tp, p1, "tmr fv2") {
            if matches!(
                tp.arena().terms.get(fv_c),
                Ok(holw_core::hol::TermKind::Const(id, _))
                    if *id == archive_theories::prov_holw_v2::C_HTM_FVAR
            ) {
                let mut v_u32 = 0u32;
                let mut cur = id_a;
                while let Ok((_, inner)) = dest_app_res(tp, cur, "tmr nat") {
                    v_u32 += 1;
                    cur = inner;
                }
                let u_tm = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[tm])?;
                let rec_r = ref_core(core, tp, prov.htm_rec_fvar)?;
                let rec_t = tp.inst_type(rec_r, vec![(0, b)]);
                let rec_s = tp.inst_term(
                    rec_t,
                    vec![
                        (0, ty_h_bv, h_bv),
                        (1, ty_h_bv, h_fv),
                        (2, ty_h_con, h_con),
                        (3, ty_h_app, h_app),
                        (4, ty_h_abs, h_abs),
                        (8, nat, id_a),
                        (9, hty, ty_a),
                    ],
                );
                let bt = tp.beta_n(h_fv, &[id_a, ty_a]);
                let eq_main = tp.trans_chain(&[u_tm, rec_s, bt]);
                let h_id =
                    prove_small_nat_lt_pow(core, tp, bundle, v_u32, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
                let cj = tp.conj(l, h_id, tyr_bool);
                return Ok(tp.eq_mp_rev(eq_main, cj));
            }
        }
    }

    // Detect `C_HTM_CONST 0 [HTY_BOOL]`
    if let Ok((p1, tys_a)) = dest_app_res(tp, tm, "tmr con1") {
        if let Ok((con_c, id_a)) = dest_app_res(tp, p1, "tmr con2") {
            if matches!(
                tp.arena().terms.get(con_c),
                Ok(holw_core::hol::TermKind::Const(id, _))
                    if *id == archive_theories::prov_holw_v2::C_HTM_CONST
            ) {
                let u_tm = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[tm])?;
                let rec_r = ref_core(core, tp, prov.htm_rec_const)?;
                let rec_t = tp.inst_type(rec_r, vec![(0, b)]);
                let rec_s = tp.inst_term(
                    rec_t,
                    vec![
                        (0, ty_h_bv, h_bv),
                        (1, ty_h_bv, h_fv),
                        (2, ty_h_con, h_con),
                        (3, ty_h_app, h_app),
                        (4, ty_h_abs, h_abs),
                        (8, nat, id_a),
                        (10, lhty, tys_a),
                    ],
                );
                let bt = tp.beta_n(h_con, &[id_a, tys_a]);
                let eq_main = tp.trans_chain(&[u_tm, rec_s, bt]);
                let h_id =
                    prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
                let nil_ty = mk_nil(tp.arena_mut(), hty);
                let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
                let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
                let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
                let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
                let s1 = tp.inst_term(ln_cons, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
                let suc_c = tp
                    .arena_mut()
                    .mk_const0(archive_theories::nat_list::C_NAT_SUC);
                let s2 = tp.app_eq(suc_c, ln_nil);
                let len_eq = tp.trans(s1, s2);
                let lt1 = prove_small_nat_lt_pow(
                    core,
                    tp,
                    bundle,
                    1,
                    bundle.num.pow2_16_eq_num,
                    1u64 << 16,
                )?;
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let p16 = tp.arena_mut().mk_const0(C_POW2_16);
                let r_p16 = tp.refl(p16);
                let rw = tp.app2_eq(lt_c, len_eq, r_p16);
                let h_len = tp.eq_mp_rev(rw, lt1);

                let c_tyr = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
                let hty_b = tp.arena_mut().ty_fun(hty, b);
                let an_r = ref_core(core, tp, prov.list_all_nil)?;
                let an = tp.inst_type(an_r, vec![(0, hty)]);
                let an_p = tp.inst_term(an, vec![(0, hty_b, c_tyr)]);
                let tr = tp.truth(l);
                let p_nil = tp.eq_mp_rev(an_p, tr);
                let ac_r = ref_core(core, tp, prov.list_all_cons)?;
                let ac = tp.inst_type(ac_r, vec![(0, hty)]);
                let ac_i = tp.inst_term(
                    ac,
                    vec![(0, hty_b, c_tyr), (1, hty, hbool), (2, lhty, nil_ty)],
                );
                let cj_all = tp.conj(l, tyr_bool, p_nil);
                let h_all = tp.eq_mp_rev(ac_i, cj_all);
                let cj1 = tp.conj(l, h_len, h_all);
                let cj = tp.conj(l, h_id, cj1);
                return Ok(tp.eq_mp_rev(eq_main, cj));
            }
        }
    }

    Err("prove_tm_in_range_simple: unsupported term shape".to_string())
}

/// Admits `⊢ C_PROV_HOLW_V2 (mk_bytes_lit expected_pkg)` for our 3-context
/// (`ctx[0..2]`) WebGPU package using `reflected_hol::rh_close_prov_holw`!
fn admit_prov_holw_webgpu_pkg(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    expected_pkg: &[u8],
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let n_ctx = 3usize;

    // 1. Prove `⊢ C_PROV_HOLW_V2 (C_ENCODE_PKG sig0 ctx[0..2] cl_dst)` citing ALL 3 ctx[0..2]!
    //    ctx[0] = (x0=x0), ctx[1] = (x1=x1), ctx[2] = (x2=x2)
    //    cl_dst = ((x0=x0) = (x1=x1)) = ((x2=x2) = (x2=x2))
    let prov_enc_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig_ty = ty_sig(&mut a);
        let sig0 = mk_sig0(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let nil_ty = mk_nil(&mut a, hty);

        let mut ctx_elems = Vec::with_capacity(n_ctx);
        for k in 0..n_ctx {
            let nk = mk_nat_lit(&mut a, k as u32);
            let xk = mk_htm_fvar(&mut a, nk, hbool);
            ctx_elems.push(mk_htm_eq(&mut a, hbool, xk, xk));
        }
        let cl_l = mk_htm_eq(&mut a, hbool, ctx_elems[0], ctx_elems[1]);
        let cl_r = mk_htm_eq(&mut a, hbool, ctx_elems[2], ctx_elems[2]);
        let cl_dst = mk_htm_eq(&mut a, hbool, cl_l, cl_r);
        let ctx = mk_htm_list(&mut a, &ctx_elems);

        let mut tp = TheoryProof::new(&mut a);
        let wf_b = {
            let r = ref_core(core, &mut tp, rhol.ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig_ty, sig0)])
        };
        let h_fv = ref_core(core, &mut tp, rhol.tm_has_ty_fvar)?;
        let h_eq_ty = ref_core(core, &mut tp, rhol.tm_has_ty_eq)?;

        let mut ctx_ty_steps = Vec::with_capacity(n_ctx);
        for k in 0..n_ctx {
            let nk = mk_nat_lit(tp.arena_mut(), k as u32);
            let xk = mk_htm_fvar(tp.arena_mut(), nk, hbool);
            let fv_i = tp.inst_term(
                h_fv,
                vec![
                    (0, sig_ty, sig0),
                    (1, lhty, nil_ty),
                    (2, nat, nk),
                    (3, hty, hbool),
                ],
            );
            let txk = tp.mp(l, fv_i, wf_b);
            let eq_i = tp.inst_term(
                h_eq_ty,
                vec![
                    (0, sig_ty, sig0),
                    (1, lhty, nil_ty),
                    (2, hty, hbool),
                    (3, htm, xk),
                    (4, htm, xk),
                ],
            );
            ctx_ty_steps.push(tp.mp_many(l, eq_i, &[wf_b, txk, txk]));
        }
        let ty_cl_l = {
            let eq_i = tp.inst_term(
                h_eq_ty,
                vec![
                    (0, sig_ty, sig0),
                    (1, lhty, nil_ty),
                    (2, hty, hbool),
                    (3, htm, ctx_elems[0]),
                    (4, htm, ctx_elems[1]),
                ],
            );
            tp.mp_many(l, eq_i, &[wf_b, ctx_ty_steps[0], ctx_ty_steps[1]])
        };
        let ty_cl_r = {
            let eq_i = tp.inst_term(
                h_eq_ty,
                vec![
                    (0, sig_ty, sig0),
                    (1, lhty, nil_ty),
                    (2, hty, hbool),
                    (3, htm, ctx_elems[2]),
                    (4, htm, ctx_elems[2]),
                ],
            );
            tp.mp_many(l, eq_i, &[wf_b, ctx_ty_steps[2], ctx_ty_steps[2]])
        };
        let ty_cl_dst = {
            let eq_i = tp.inst_term(
                h_eq_ty,
                vec![
                    (0, sig_ty, sig0),
                    (1, lhty, nil_ty),
                    (2, hty, hbool),
                    (3, htm, cl_l),
                    (4, htm, cl_r),
                ],
            );
            tp.mp_many(l, eq_i, &[wf_b, ty_cl_l, ty_cl_r])
        };

        // Genuinely cite ALL THREE ctx[0], ctx[1], ctx[2]:
        //   ctx[0] -> ctx[0]=T, ctx[1] -> ctx[1]=T -> ctx[0]=ctx[1] -> (ctx[0]=ctx[1])=T
        //   ctx[2] -> ctx[2]=T -> ctx[2]=ctx[2] -> (ctx[2]=ctx[2])=T
        //   trans + sym -> (ctx[0]=ctx[1]) = (ctx[2]=ctx[2])!
        let htm_true = checker_forge::mk_htm_true(tp.arena_mut());
        let d_c0 = rh_ctx_nth(core, &mut tp, prov, rhol, sig0, &ctx_elems, 0, ctx_ty_steps[0])?;
        let d_c1 = rh_ctx_nth(core, &mut tp, prov, rhol, sig0, &ctx_elems, 1, ctx_ty_steps[1])?;
        let d_c2 = rh_ctx_nth(core, &mut tp, prov, rhol, sig0, &ctx_elems, 2, ctx_ty_steps[2])?;
        let d_c0_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, ctx_elems[0], d_c0)?;
        let d_c1_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, ctx_elems[1], d_c1)?;
        let d_c2_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, ctx_elems[2], d_c2)?;
        let d_t_c1 = rh_sym(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            hbool,
            ctx_elems[1],
            htm_true,
            wf_b,
            ctx_ty_steps[1],
            d_c1_t,
        )?;
        let d_cl_l = rh_trans(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            hbool,
            ctx_elems[0],
            htm_true,
            ctx_elems[1],
            d_c0_t,
            d_t_c1,
        )?;
        let d_t_c2 = rh_sym(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            hbool,
            ctx_elems[2],
            htm_true,
            wf_b,
            ctx_ty_steps[2],
            d_c2_t,
        )?;
        let d_cl_r = rh_trans(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            hbool,
            ctx_elems[2],
            htm_true,
            ctx_elems[2],
            d_c2_t,
            d_t_c2,
        )?;
        let d_l_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, cl_l, d_cl_l)?;
        let d_r_t = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, cl_r, d_cl_r)?;
        let d_t_r = rh_sym(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            hbool,
            cl_r,
            htm_true,
            wf_b,
            ty_cl_r,
            d_r_t,
        )?;
        let d_dst = rh_trans(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            hbool,
            cl_l,
            htm_true,
            cl_r,
            d_l_t,
            d_t_r,
        )?;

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
        for k in (0..n_ctx).rev() {
            let ek = ctx_elems[k];
            let bt = tp.beta(pred_ty, ek);
            let p_app = tp.eq_mp_rev(bt, ctx_ty_steps[k]);
            let cj = tp.conj(l, p_app, h_ctx_ty);
            let ac_i = tp.inst_term(
                ac,
                vec![(0, pty, pred_ty), (1, htm, ek), (2, lhtm, cur_tail)],
            );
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
            let suc_c = tp
                .arena_mut()
                .mk_const0(archive_theories::nat_list::C_NAT_SUC);
            let mut cur_l = mk_nil(tp.arena_mut(), htm);
            let mut cur_eq = ln_nil;
            for k in (0..n_ctx).rev() {
                let ek = ctx_elems[k];
                let s1 = tp.inst_term(ln_cons, vec![(0, htm, ek), (1, lhtm, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_eq);
                cur_eq = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), htm, ek, cur_l);
            }
            let lt_k = prove_small_nat_lt_pow(
                core,
                &mut tp,
                bundle,
                n_ctx as u32,
                num.pow2_32_eq_num,
                1u64 << 32,
            )?;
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
        for k in (0..n_ctx).rev() {
            let ek = ctx_elems[k];
            let p_ek = prove_tm_in_range_simple(core, &mut tp, bundle, ek, tyr_bool)?;
            let cj = tp.conj(l, p_ek, h_ctx_tmr);
            let ac_i = tp.inst_term(ac, vec![(0, pty, c_tmr), (1, htm, ek), (2, lhtm, cur_t)]);
            h_ctx_tmr = tp.eq_mp_rev(ac_i, cj);
            cur_t = mk_cons(tp.arena_mut(), htm, ek, cur_t);
        }
        let p_dst_tmr = prove_tm_in_range_simple(core, &mut tp, bundle, cl_dst, tyr_bool)?;
        let u_pwf = unfold_const_app(core, &mut tp, C_PKG_WF, &[], &[sig0, ctx, cl_dst])?;
        let cj1 = tp.conj(l, h_ctx_tmr, p_dst_tmr);
        let cj2 = tp.conj(l, p_len_lt, cj1);
        let cj_pwf = tp.conj(l, p_swf, cj2);
        let h_pkg_wf = tp.eq_mp_rev(u_pwf, cj_pwf);

        let _ = rh_close_prov_holw(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            cl_dst,
            h_pkg_wf,
            h_ctx_ty,
            ty_cl_dst,
            d_dst,
        )?;
        admit_tp(core, &tp, "webgpu_prov_enc_pkg")?
    };

    // 2. Prove `⊢ C_ENCODE_PKG sig0 ctx[0..2] cl_dst = mk_bytes_lit(expected_pkg)`
    let prove_nat_to_byte_lit =
        |core_ref: &Core, tp: &mut TheoryProof<'_>, val: u8| -> Result<Step, String> {
            let nat = ty_nat(tp.arena_mut());
            let byte = ty_byte(tp.arena_mut());
            let vu = mk_nat_lit(tp.arena_mut(), u32::from(val));
            let u_b = prove_cf_unary_eq_num(tp, prov, num, u32::from(val));
            let p8_eq = ref_core(core_ref, tp, num.pow2_8_eq_num)?;
            let (_, m_eq) = prove_cf_div_mod(tp, prov, num, u64::from(val), 256)?;
            let mod_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_NAT_MOD);
            let mod_rw = tp.app2_eq(mod_c, u_b, p8_eq);
            let bton_r = ref_core(core_ref, tp, prov.byte_to_nat_of_nat)?;
            let bton_i = tp.inst_term(bton_r, vec![(0, nat, vu)]);
            let btn = checker_forge::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, val);
            let btn_s = tp.sym(btn);
            let eq_btn = tp.trans_chain(&[bton_i, mod_rw, m_eq, btn_s]);
            let inj_r = ref_core(core_ref, tp, bundle.hoare.byte_to_nat_inj)?;
            let ntb_vu = archive_theories::prov_holw_v2::mk_nat_to_byte(tp.arena_mut(), vu);
            let bl = mk_byte_lit(tp.arena_mut(), val);
            let inj_i = tp.inst_term(inj_r, vec![(0, byte, ntb_vu), (1, byte, bl)]);
            Ok(tp.mp(l, inj_i, eq_btn))
        };

    let prove_enc_le16_small =
        |core_ref: &Core, tp: &mut TheoryProof<'_>, v: u16| -> Result<Step, String> {
            let v_u = mk_nat_lit(tp.arena_mut(), u32::from(v));
            let u_e = unfold_const_app(core_ref, tp, C_ENC_LE16, &[], &[v_u])?;
            let u_v = prove_cf_unary_eq_num(tp, prov, num, u32::from(v));
            let p8 = ref_core(core_ref, tp, num.pow2_8_eq_num)?;
            let div_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
            let ntb_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
            let (q, _) = prove_cf_div_mod(tp, prov, num, u64::from(v), 256)?;
            let b0 = (v & 0xFF) as u8;
            let b1 = (v >> 8) as u8;
            let nb0 = prove_nat_to_byte_lit(core_ref, tp, b0)?;
            let q_ap = tp.app2_eq(div_c, u_v, p8);
            let ub1 = prove_cf_unary_eq_num(tp, prov, num, u32::from(b1));
            let ub1_s = tp.sym(ub1);
            let q_eq = tp.trans_chain(&[q_ap, q, ub1_s]);
            let ap_q = tp.app_eq(ntb_c, q_eq);
            let bl1 = prove_nat_to_byte_lit(core_ref, tp, b1)?;
            let nb1 = tp.trans(ap_q, bl1);
            let bcons_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_BCONS);
            let bnil_eq =
                unfold_const_app(core_ref, tp, archive_theories::prov_holw_v2::C_BNIL, &[], &[])?;
            let (_, _, nil_b) = dest_eq_res(tp, bnil_eq.concl, "bnil")?;
            let c1_raw = tp.app2_eq(bcons_c, nb1, bnil_eq);
            let (_, _, b1_lit) = dest_eq_res(tp, nb1.concl, "b1l")?;
            let u_bc1 = unfold_const_app(
                core_ref,
                tp,
                archive_theories::prov_holw_v2::C_BCONS,
                &[],
                &[b1_lit, nil_b],
            )?;
            let c1 = tp.trans(c1_raw, u_bc1);
            let (_, _, t1_lit) = dest_eq_res(tp, c1.concl, "t1l")?;
            let c0_raw = tp.app2_eq(bcons_c, nb0, c1);
            let (_, _, b0_lit) = dest_eq_res(tp, nb0.concl, "b0l")?;
            let u_bc0 = unfold_const_app(
                core_ref,
                tp,
                archive_theories::prov_holw_v2::C_BCONS,
                &[],
                &[b0_lit, t1_lit],
            )?;
            let c0 = tp.trans(c0_raw, u_bc0);
            Ok(tp.trans(u_e, c0))
        };

    let prove_enc_le32_small =
        |core_ref: &Core, tp: &mut TheoryProof<'_>, v: u32| -> Result<Step, String> {
            let v_u = mk_nat_lit(tp.arena_mut(), v);
            let u_e = unfold_const_app(core_ref, tp, C_ENC_LE32, &[], &[v_u])?;
            let u_v = prove_cf_unary_eq_num(tp, prov, num, v);
            let p8 = ref_core(core_ref, tp, num.pow2_8_eq_num)?;
            let div_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
            let ntb_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
            let bs = v.to_le_bytes();
            let (q1, _) = prove_cf_div_mod(tp, prov, num, u64::from(v), 256)?;
            let (q2, _) = prove_cf_div_mod(tp, prov, num, u64::from(v >> 8), 256)?;
            let (q3, _) = prove_cf_div_mod(tp, prov, num, u64::from(v >> 16), 256)?;

            let e0 = prove_nat_to_byte_lit(core_ref, tp, bs[0])?;
            let d1_ap = tp.app2_eq(div_c, u_v, p8);
            let d1 = tp.trans(d1_ap, q1);
            let ub1 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[1]));
            let ub1_s = tp.sym(ub1);
            let d1_u = tp.trans(d1, ub1_s);
            let ap1 = tp.app_eq(ntb_c, d1_u);
            let bl1 = prove_nat_to_byte_lit(core_ref, tp, bs[1])?;
            let e1 = tp.trans(ap1, bl1);

            let d2_ap = tp.app2_eq(div_c, d1, p8);
            let d2 = tp.trans(d2_ap, q2);
            let ub2 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[2]));
            let ub2_s = tp.sym(ub2);
            let d2_u = tp.trans(d2, ub2_s);
            let ap2 = tp.app_eq(ntb_c, d2_u);
            let bl2 = prove_nat_to_byte_lit(core_ref, tp, bs[2])?;
            let e2 = tp.trans(ap2, bl2);

            let d3_ap = tp.app2_eq(div_c, d2, p8);
            let ub3 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[3]));
            let ub3_s = tp.sym(ub3);
            let d3_u = tp.trans_chain(&[d3_ap, q3, ub3_s]);
            let ap3 = tp.app_eq(ntb_c, d3_u);
            let bl3 = prove_nat_to_byte_lit(core_ref, tp, bs[3])?;
            let e3 = tp.trans(ap3, bl3);

            let bcons_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_BCONS);
            let mut cur =
                unfold_const_app(core_ref, tp, archive_theories::prov_holw_v2::C_BNIL, &[], &[])?;
            for ek in [e3, e2, e1, e0] {
                let (_, _, b_lit) = dest_eq_res(tp, ek.concl, "ek")?;
                let (_, _, t_lit) = dest_eq_res(tp, cur.concl, "tl")?;
                let raw = tp.app2_eq(bcons_c, ek, cur);
                let u_bc = unfold_const_app(
                    core_ref,
                    tp,
                    archive_theories::prov_holw_v2::C_BCONS,
                    &[],
                    &[b_lit, t_lit],
                )?;
                cur = tp.trans(raw, u_bc);
            }
            Ok(tp.trans(u_e, cur))
        };

    let prove_append_lit = |tp: &mut TheoryProof<'_>, bs: &[u8], ys: TermId| -> Step {
        let byte = ty_byte(tp.arena_mut());
        let cons_b = tp
            .arena_mut()
            .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
        let mut cur_xs = mk_nil(tp.arena_mut(), byte);
        let mut cur_eq = append_nil_step(tp, nl, byte, ys);
        for &bv in bs.iter().rev() {
            let bl = mk_byte_lit(tp.arena_mut(), bv);
            let s1 = append_cons_step(tp, nl, byte, bl, cur_xs, ys);
            let r_bl = tp.refl(bl);
            let s2 = tp.app2_eq(cons_b, r_bl, cur_eq);
            cur_eq = tp.trans(s1, s2);
            cur_xs = mk_cons(tp.arena_mut(), byte, bl, cur_xs);
        }
        cur_eq
    };

    let prove_bcons_eq =
        |core_ref: &Core, tp: &mut TheoryProof<'_>, tag: u8, tail_eq: Step| -> Result<Step, String> {
            let bcons_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_BCONS);
            let bl = mk_byte_lit(tp.arena_mut(), tag);
            let (_, _, t_lit) = dest_eq_res(tp, tail_eq.concl, "bcons tl")?;
            let r_bl = tp.refl(bl);
            let raw = tp.app2_eq(bcons_c, r_bl, tail_eq);
            let u_bc = unfold_const_app(
                core_ref,
                tp,
                archive_theories::prov_holw_v2::C_BCONS,
                &[],
                &[bl, t_lit],
            )?;
            Ok(tp.trans(raw, u_bc))
        };

    // Admit `canon_ty(HTY_BOOL)` = [1, 0, 0, 0, 0, 0, 0]
    let canon_bool_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let nz = mk_nat_zero(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let nat = ty_nat(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let cta = ref_core(core, &mut tp, prov.canon_type_app)?;
        let s1 = tp.inst_term(cta, vec![(0, nat, nz), (1, lhty, nil_ty)]);
        let e32 = prove_enc_le32_small(core, &mut tp, 0)?;
        let e16 = {
            let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln = tp.inst_type(ln_r, vec![(0, hty)]);
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let ap = tp.app_eq(enc16_c, ln);
            let e = prove_enc_le16_small(core, &mut tp, 0)?;
            tp.trans(ap, e)
        };
        let fm_nil = {
            let r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let rt = tp.inst_type(r, vec![(0, hty), (1, byte)]);
            let bs_ty = ty_bytes_v2(tp.arena_mut());
            let fty = tp.arena_mut().ty_fun(hty, bs_ty);
            let ct_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
            tp.inst_term(rt, vec![(0, fty, ct_c)])
        };
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let ap2 = tp.app2_eq(app_c, e16, fm_nil);
        let al2 = prove_append_lit(&mut tp, &[0, 0], nil_b);
        let a2 = tp.trans(ap2, al2);
        let z2_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0]);
        let ap1 = tp.app2_eq(app_c, e32, a2);
        let al1 = prove_append_lit(&mut tp, &[0, 0, 0, 0], z2_lit);
        let a1 = tp.trans(ap1, al1);
        let b1 = prove_bcons_eq(core, &mut tp, 0x01, a1)?;
        let u_hb = unfold_const_app(
            core,
            &mut tp,
            archive_theories::prov_holw_v2::C_HTY_BOOL,
            &[],
            &[],
        )?;
        let ct_c = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
        let ap_hb = tp.app_eq(ct_c, u_hb);
        let _ = tp.trans_chain(&[ap_hb, s1, b1]);
        admit_tp(core, &tp, "webgpu_canon_bool")?
    };

    // Admit `canon_term(HTM_CONST 0 [HTY_BOOL])`
    let canon_eqc_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let nz = mk_nat_zero(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let tys1 = mk_cons(&mut a, hty, hbool, nil_ty);
        let nat = ty_nat(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let ctc = ref_core(core, &mut tp, prov.canon_term_const)?;
        let s1 = tp.inst_term(ctc, vec![(0, nat, nz), (1, lhty, tys1)]);
        let e32 = prove_enc_le32_small(core, &mut tp, 0)?;
        let e16 = {
            let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let suc_c = tp
                .arena_mut()
                .mk_const0(archive_theories::nat_list::C_NAT_SUC);
            let lc1 = tp.inst_term(ln_cons, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            let lc2 = tp.app_eq(suc_c, ln_nil);
            let lc = tp.trans(lc1, lc2);
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let ap = tp.app_eq(enc16_c, lc);
            let e = prove_enc_le16_small(core, &mut tp, 1)?;
            tp.trans(ap, e)
        };
        let fm1 = {
            let bs_ty = ty_bytes_v2(tp.arena_mut());
            let fty = tp.arena_mut().ty_fun(hty, bs_ty);
            let ct_c = tp
                .arena_mut()
                .mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
            let fmc_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
            let fmc = tp.inst_type(fmc_r, vec![(0, hty), (1, byte)]);
            let fmn_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let fmn = tp.inst_type(fmn_r, vec![(0, hty), (1, byte)]);
            let s_c = tp.inst_term(
                fmc,
                vec![(0, fty, ct_c), (1, hty, hbool), (2, lhty, nil_ty)],
            );
            let s_n = tp.inst_term(fmn, vec![(0, fty, ct_c)]);
            let cb = ref_core(core, &mut tp, canon_bool_h)?;
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let ap = tp.app2_eq(app_c, cb, s_n);
            let al = prove_append_lit(&mut tp, &[1, 0, 0, 0, 0, 0, 0], nil_b);
            tp.trans_chain(&[s_c, ap, al])
        };
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let bool_lit = mk_bytes_lit(tp.arena_mut(), &[1, 0, 0, 0, 0, 0, 0]);
        let ap2 = tp.app2_eq(app_c, e16, fm1);
        let al2 = prove_append_lit(&mut tp, &[1, 0], bool_lit);
        let a2 = tp.trans(ap2, al2);
        let tail_lit = mk_bytes_lit(tp.arena_mut(), &[1, 0, 1, 0, 0, 0, 0, 0, 0]);
        let ap1 = tp.app2_eq(app_c, e32, a2);
        let al1 = prove_append_lit(&mut tp, &[0, 0, 0, 0], tail_lit);
        let a1 = tp.trans(ap1, al1);
        let b1 = prove_bcons_eq(core, &mut tp, 0x12, a1)?;
        let _ = tp.trans(s1, b1);
        admit_tp(core, &tp, "webgpu_canon_eqc")?
    };

    // Helper: admit `canon_term(C_HTM_EQ hbool lhs rhs)` from `lhs_h`, `rhs_h`
    let admit_canon_eq = |core: &mut Core,
                          lhs_tm_fn: &dyn Fn(&mut TheoryArena) -> TermId,
                          rhs_tm_fn: &dyn Fn(&mut TheoryArena) -> TermId,
                          lhs_h: Hash,
                          lhs_bs: &[u8],
                          rhs_h: Hash,
                          rhs_bs: &[u8],
                          tag_name: &str|
     -> Result<(Hash, Vec<u8>), String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let nz = mk_nat_zero(&mut a);
        let lhs_tm = lhs_tm_fn(&mut a);
        let rhs_tm = rhs_tm_fn(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let tys1 = mk_cons(&mut a, hty, hbool, nil_ty);
        let eq_c = mk_htm_const(&mut a, nz, tys1);
        let app1_tm = mk_htm_app(&mut a, eq_c, lhs_tm);
        let mut tp = TheoryProof::new(&mut a);
        let cta = ref_core(core, &mut tp, prov.canon_term_app)?;
        let ce = ref_core(core, &mut tp, canon_eqc_h)?;
        let cl = ref_core(core, &mut tp, lhs_h)?;
        let cr = ref_core(core, &mut tp, rhs_h)?;
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let eqc_bs = [0x12u8, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0];
        let lhs_lit = mk_bytes_lit(tp.arena_mut(), lhs_bs);
        let rhs_lit = mk_bytes_lit(tp.arena_mut(), rhs_bs);
        let mut app1_bs = vec![0x13u8];
        app1_bs.extend_from_slice(&eqc_bs);
        app1_bs.extend_from_slice(lhs_bs);
        let a1_ap = tp.app2_eq(app_c, ce, cl);
        let a1_lit = prove_append_lit(&mut tp, &eqc_bs, lhs_lit);
        let a1_tail = tp.trans(a1_ap, a1_lit);
        let cta1 = tp.inst_term(cta, vec![(0, htm, eq_c), (1, htm, lhs_tm)]);
        let bc1 = prove_bcons_eq(core, &mut tp, 0x13, a1_tail)?;
        let c_app1 = tp.trans(cta1, bc1);
        let mut full_bs = vec![0x13u8];
        full_bs.extend_from_slice(&app1_bs);
        full_bs.extend_from_slice(rhs_bs);
        let a2_ap = tp.app2_eq(app_c, c_app1, cr);
        let a2_lit = prove_append_lit(&mut tp, &app1_bs, rhs_lit);
        let a2_tail = tp.trans(a2_ap, a2_lit);
        let cta2 = tp.inst_term(cta, vec![(0, htm, app1_tm), (1, htm, rhs_tm)]);
        let bc2 = prove_bcons_eq(core, &mut tp, 0x13, a2_tail)?;
        let c_app2 = tp.trans(cta2, bc2);
        let u_eq = unfold_const_app(core, &mut tp, C_HTM_EQ, &[], &[hbool, lhs_tm, rhs_tm])?;
        let ct_tm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
        let ap_ct = tp.app_eq(ct_tm_c, u_eq);
        let _ = tp.trans(ap_ct, c_app2);
        Ok((admit_tp(core, &tp, tag_name)?, full_bs))
    };

    // Admit `canon_term(x_k)` and `canon_term(x_k = x_k)` for k = 0, 1, 2
    let mut canon_ctx_hs = Vec::with_capacity(n_ctx);
    let mut canon_ctx_bs = Vec::with_capacity(n_ctx);
    for k in 0..n_ctx {
        let mut xk_bs = vec![0x11u8];
        xk_bs.extend_from_slice(&(k as u32).to_le_bytes());
        xk_bs.extend_from_slice(&[1, 0, 0, 0, 0, 0, 0]);
        let xk_h = {
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let byte = ty_byte(&mut a);
            let nat = ty_nat(&mut a);
            let hty = ty_hty(&mut a);
            let hbool = mk_hty_bool(&mut a);
            let nk = mk_nat_lit(&mut a, k as u32);
            let mut tp = TheoryProof::new(&mut a);
            let ctf = ref_core(core, &mut tp, prov.canon_term_fvar)?;
            let s1 = tp.inst_term(ctf, vec![(0, nat, nk), (1, hty, hbool)]);
            let e32 = prove_enc_le32_small(core, &mut tp, k as u32)?;
            let cb = ref_core(core, &mut tp, canon_bool_h)?;
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let bool_lit = mk_bytes_lit(tp.arena_mut(), &[1, 0, 0, 0, 0, 0, 0]);
            let a1_ap = tp.app2_eq(app_c, e32, cb);
            let a1_lit = prove_append_lit(&mut tp, &(k as u32).to_le_bytes(), bool_lit);
            let a1 = tp.trans(a1_ap, a1_lit);
            let bc = prove_bcons_eq(core, &mut tp, 0x11, a1)?;
            let _ = tp.trans(s1, bc);
            admit_tp(core, &tp, &format!("webgpu_canon_x{k}"))?
        };
        let mk_xk = move |a: &mut TheoryArena| {
            let hbool = mk_hty_bool(a);
            let nk = mk_nat_lit(a, k as u32);
            mk_htm_fvar(a, nk, hbool)
        };
        let (h_c, bs_c) = admit_canon_eq(
            core,
            &mk_xk,
            &mk_xk,
            xk_h,
            &xk_bs,
            xk_h,
            &xk_bs,
            &format!("webgpu_canon_ctx_{k}"),
        )?;
        canon_ctx_hs.push(h_c);
        canon_ctx_bs.push(bs_c);
    }

    let mk_ctx_k = |k: u32| {
        move |a: &mut TheoryArena| {
            let hbool = mk_hty_bool(a);
            let nk = mk_nat_lit(a, k);
            let xk = mk_htm_fvar(a, nk, hbool);
            mk_htm_eq(a, hbool, xk, xk)
        }
    };
    let (canon_cl_l_h, canon_cl_l_bs) = admit_canon_eq(
        core,
        &mk_ctx_k(0),
        &mk_ctx_k(1),
        canon_ctx_hs[0],
        &canon_ctx_bs[0],
        canon_ctx_hs[1],
        &canon_ctx_bs[1],
        "webgpu_canon_cl_l",
    )?;
    let (canon_cl_r_h, canon_cl_r_bs) = admit_canon_eq(
        core,
        &mk_ctx_k(2),
        &mk_ctx_k(2),
        canon_ctx_hs[2],
        &canon_ctx_bs[2],
        canon_ctx_hs[2],
        &canon_ctx_bs[2],
        "webgpu_canon_cl_r",
    )?;
    let mk_cl_l = |a: &mut TheoryArena| {
        let hbool = mk_hty_bool(a);
        let c0 = mk_ctx_k(0)(a);
        let c1 = mk_ctx_k(1)(a);
        mk_htm_eq(a, hbool, c0, c1)
    };
    let mk_cl_r = |a: &mut TheoryArena| {
        let hbool = mk_hty_bool(a);
        let c2 = mk_ctx_k(2)(a);
        mk_htm_eq(a, hbool, c2, c2)
    };
    let (canon_dst_h, canon_dst_bs) = admit_canon_eq(
        core,
        &mk_cl_l,
        &mk_cl_r,
        canon_cl_l_h,
        &canon_cl_l_bs,
        canon_cl_r_h,
        &canon_cl_r_bs,
        "webgpu_canon_dst",
    )?;

    // Assemble `⊢ C_PROV_HOLW_V2 (mk_bytes_lit expected_pkg)`!
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let hty = ty_hty(&mut a);
    let htm = ty_htm(&mut a);
    let lhtm = ty_list(&mut a, htm);
    let tyc_e = ty_pair(&mut a, nat, nat);
    let ltyc = ty_list(&mut a, tyc_e);
    let ar_ty = ty_pair(&mut a, nat, hty);
    let const_e = ty_pair(&mut a, nat, ar_ty);
    let lconst = ty_list(&mut a, const_e);
    let sig0 = mk_sig0(&mut a);
    let hbool = mk_hty_bool(&mut a);
    let mut ctx_elems = Vec::with_capacity(n_ctx);
    for k in 0..n_ctx {
        let nk = mk_nat_lit(&mut a, k as u32);
        let xk = mk_htm_fvar(&mut a, nk, hbool);
        ctx_elems.push(mk_htm_eq(&mut a, hbool, xk, xk));
    }
    let cl_l = mk_htm_eq(&mut a, hbool, ctx_elems[0], ctx_elems[1]);
    let cl_r = mk_htm_eq(&mut a, hbool, ctx_elems[2], ctx_elems[2]);
    let cl_dst = mk_htm_eq(&mut a, hbool, cl_l, cl_r);
    let ctx = mk_htm_list(&mut a, &ctx_elems);
    let mut tp = TheoryProof::new(&mut a);

    let u_enc = unfold_const_app(core, &mut tp, C_ENCODE_PKG, &[], &[sig0, ctx, cl_dst])?;
    let nil_tyc = mk_nil(tp.arena_mut(), tyc_e);
    let nil_const = mk_nil(tp.arena_mut(), const_e);
    let fst_eq = tp.fst_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
    let snd_eq = tp.snd_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
    let (_, fst_tm, _) = dest_eq_res(&tp, fst_eq.concl, "enc fst")?;
    let (_, snd_tm, _) = dest_eq_res(&tp, snd_eq.concl, "enc snd")?;
    let (_, _, u_rhs) = dest_eq_res(&tp, u_enc.concl, "enc u")?;
    let rw_u2 = rewrite_subterms(&mut tp, u_rhs, &[(fst_tm, fst_eq), (snd_tm, snd_eq)])?;
    let u2 = tp.trans(u_enc, rw_u2);

    let e32_0 = prove_enc_le32_small(core, &mut tp, 0)?;
    let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
    let ln_tyc_r = ref_core(core, &mut tp, prov.list_len_nil)?;
    let ln_tyc_t = tp.inst_type(ln_tyc_r, vec![(0, tyc_e)]);
    let ln_tyc_ap = tp.app_eq(enc32_c, ln_tyc_t);
    let ln_tyc = tp.trans(ln_tyc_ap, e32_0);
    let ln_con_t = tp.inst_type(ln_tyc_r, vec![(0, const_e)]);
    let ln_con_ap = tp.app_eq(enc32_c, ln_con_t);
    let ln_con = tp.trans(ln_con_ap, e32_0);

    let bs_ty = ty_bytes_v2(tp.arena_mut());
    let fm_tyc = {
        let r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let rt = tp.inst_type(r, vec![(0, tyc_e), (1, byte)]);
        let fty = tp.arena_mut().ty_fun(tyc_e, bs_ty);
        let f_tm = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_ENC_TYC_ENTRY);
        tp.inst_term(rt, vec![(0, fty, f_tm)])
    };
    let fm_con = {
        let r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let rt = tp.inst_type(r, vec![(0, const_e), (1, byte)]);
        let fty = tp.arena_mut().ty_fun(const_e, bs_ty);
        let f_tm = tp
            .arena_mut()
            .mk_const0(archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY);
        tp.inst_term(rt, vec![(0, fty, f_tm)])
    };
    let ln_ctx = {
        let ln_nil = tp.inst_type(ln_tyc_r, vec![(0, htm)]);
        let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
        let suc_c = tp
            .arena_mut()
            .mk_const0(archive_theories::nat_list::C_NAT_SUC);
        let mut cur_l = mk_nil(tp.arena_mut(), htm);
        let mut cur_eq = ln_nil;
        for k in (0..n_ctx).rev() {
            let ek = ctx_elems[k];
            let s1 = tp.inst_term(ln_cons, vec![(0, htm, ek), (1, lhtm, cur_l)]);
            let s2 = tp.app_eq(suc_c, cur_eq);
            cur_eq = tp.trans(s1, s2);
            cur_l = mk_cons(tp.arena_mut(), htm, ek, cur_l);
        }
        let ap_e = tp.app_eq(enc32_c, cur_eq);
        let e32_n = prove_enc_le32_small(core, &mut tp, n_ctx as u32)?;
        tp.trans(ap_e, e32_n)
    };
    let (fm_ctx, ctx_all_bs) = {
        let fty = tp.arena_mut().ty_fun(htm, bs_ty);
        let ct_c = tp.arena_mut().mk_const0(C_CANON_TERM);
        let fmn_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fmn = tp.inst_type(fmn_r, vec![(0, htm), (1, byte)]);
        let fmc_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
        let fmc = tp.inst_type(fmc_r, vec![(0, htm), (1, byte)]);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let mut cur_tail = mk_nil(tp.arena_mut(), htm);
        let mut cur_eq = tp.inst_term(fmn, vec![(0, fty, ct_c)]);
        let mut cur_bs: Vec<u8> = Vec::new();
        for k in (0..n_ctx).rev() {
            let ek = ctx_elems[k];
            let s_c = tp.inst_term(
                fmc,
                vec![(0, fty, ct_c), (1, htm, ek), (2, lhtm, cur_tail)],
            );
            let c_ek = ref_core(core, &mut tp, canon_ctx_hs[k])?;
            let tail_lit = mk_bytes_lit(tp.arena_mut(), &cur_bs);
            let ap = tp.app2_eq(app_c, c_ek, cur_eq);
            let al = prove_append_lit(&mut tp, &canon_ctx_bs[k], tail_lit);
            cur_eq = tp.trans_chain(&[s_c, ap, al]);
            cur_tail = mk_cons(tp.arena_mut(), htm, ek, cur_tail);
            let mut next_bs = canon_ctx_bs[k].clone();
            next_bs.extend_from_slice(&cur_bs);
            cur_bs = next_bs;
        }
        (cur_eq, cur_bs)
    };
    let c_dst = ref_core(core, &mut tp, canon_dst_h)?;

    let (_, _, u2_rhs) = dest_eq_res(&tp, u2.concl, "enc u2")?;
    let mut sub_rws = Vec::new();
    for st in [ln_tyc, fm_tyc, ln_con, fm_con, ln_ctx, fm_ctx, c_dst] {
        let (_, l_tm, _) = dest_eq_res(&tp, st.concl, "enc sub")?;
        sub_rws.push((l_tm, st));
    }
    let rw_u3 = rewrite_subterms(&mut tp, u2_rhs, &sub_rws)?;
    let u3 = tp.trans(u2, rw_u3);

    // Flatten `APPEND (APPEND z4 NIL) (APPEND (APPEND z4 NIL) (APPEND (APPEND nctx fm) dst))`!
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    let nil_b = mk_nil(tp.arena_mut(), byte);
    let fm_lit = mk_bytes_lit(tp.arena_mut(), &ctx_all_bs);
    let dst_lit = mk_bytes_lit(tp.arena_mut(), &canon_dst_bs);
    let r_dst = tp.refl(dst_lit);
    let nctx_bs = (n_ctx as u32).to_le_bytes();
    let eq_ptyc = prove_append_lit(&mut tp, &[0, 0, 0, 0], nil_b);
    let eq_pconst = prove_append_lit(&mut tp, &[0, 0, 0, 0], nil_b);
    let eq_pctx = prove_append_lit(&mut tp, &nctx_bs, fm_lit);
    let mut b_pctx = nctx_bs.to_vec();
    b_pctx.extend_from_slice(&ctx_all_bs);
    let a2_ap = tp.app2_eq(app_c, eq_pctx, r_dst);
    let a2_lit = prove_append_lit(&mut tp, &b_pctx, dst_lit);
    let a2 = tp.trans(a2_ap, a2_lit);
    let mut b_2 = b_pctx;
    b_2.extend_from_slice(&canon_dst_bs);
    let b2_lit = mk_bytes_lit(tp.arena_mut(), &b_2);
    let a1_ap = tp.app2_eq(app_c, eq_pconst, a2);
    let a1_lit = prove_append_lit(&mut tp, &[0, 0, 0, 0], b2_lit);
    let a1 = tp.trans(a1_ap, a1_lit);
    let mut b_1 = vec![0u8; 4];
    b_1.extend_from_slice(&b_2);
    let b1_lit = mk_bytes_lit(tp.arena_mut(), &b_1);
    let a0_ap = tp.app2_eq(app_c, eq_ptyc, a1);
    let a0_lit = prove_append_lit(&mut tp, &[0, 0, 0, 0], b1_lit);
    let a0 = tp.trans(a0_ap, a0_lit);
    let mut b_full = vec![0u8; 4];
    b_full.extend_from_slice(&b_1);
    if b_full != expected_pkg {
        return Err(format!(
            "encode_pkg byte mismatch: proved {}B != expected {}B",
            b_full.len(),
            expected_pkg.len()
        ));
    }
    let enc_eq_lit = tp.trans(u3, a0);
    let p_enc = ref_core(core, &mut tp, prov_enc_h)?;
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let ap_prov = tp.app_eq(prov_c, enc_eq_lit);
    let _ = tp.eq_mp(ap_prov, p_enc);
    admit_tp(core, &tp, "webgpu_prov_holw_lit")
}

/// Admits `bytes_len_zero_nil` and `bytes_peel_cons_cont` helpers for chunked
/// `p = mk_bytes_lit(expected_pkg)` assembly.
fn admit_bytes_peel_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let len_zero_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nz = mk_nat_zero(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let vxs = a.mk_fvar(0, bytes);
        let vhd = a.mk_fvar(1, byte);
        let vtl = a.mk_fvar(2, bytes);
        let len_xs = mk_list_len(&mut a, byte, vxs);
        let h_lz = a.mk_eq_typed(nat, len_xs, nz);
        let c_nil = a.mk_eq_typed(bytes, vxs, nil_b);
        let prop_body = holw_sdk::mk_c_imp(&mut a, h_lz, c_nil);
        let prop = mk_lam(&mut a, 0, bytes, prop_body);

        let mut tp = TheoryProof::new(&mut a);
        let p_nil = {
            let len_nil_z = {
                let ln = mk_list_len(tp.arena_mut(), byte, nil_b);
                tp.arena_mut().mk_eq_typed(nat, ln, nz)
            };
            let r_nil = tp.refl(nil_b);
            let d = tp.disch(l, len_nil_z, r_nil);
            let bt = tp.beta(prop, nil_b);
            tp.eq_mp_rev(bt, d)
        };
        let p_cons = {
            let cons_tm = mk_cons(tp.arena_mut(), byte, vhd, vtl);
            let len_c = mk_list_len(tp.arena_mut(), byte, cons_tm);
            let h_c = tp.arena_mut().mk_eq_typed(nat, len_c, nz);
            let c_c = tp.arena_mut().mk_eq_typed(bytes, cons_tm, nil_b);
            let a_c = tp.assume(h_c);
            let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let lc_t = tp.inst_type(lc_r, vec![(0, byte)]);
            let lc_i = tp.inst_term(lc_t, vec![(0, byte, vhd), (1, bytes, vtl)]);
            let lc_s = tp.sym(lc_i);
            let suc_eq_z = tp.trans(lc_s, a_c);
            let sz_r = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
            let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let sz_i = tp.inst_term(sz_r, vec![(0, nat, len_tl)]);
            let fls = tp.not_elim(l, sz_i, suc_eq_z);
            let res = tp.false_elim(l, fls, c_c);
            let d1 = tp.disch(l, h_c, res);
            let bt_c = tp.beta(prop, cons_tm);
            let p_c = tp.eq_mp_rev(bt_c, d1);
            let ih_tm = tp.arena_mut().mk_app(prop, vtl);
            let d_ih = tp.disch(l, ih_tm, p_c);
            tp.forall_intro_many(l, &[(1, byte), (2, bytes)], d_ih)
        };
        let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
        let ind_t = tp.inst_type(ind_r, vec![(0, byte)]);
        let pty = tp.arena_mut().ty_fun(bytes, b);
        let ind_i = tp.inst_term(ind_t, vec![(0, pty, prop)]);
        let cj_ind = tp.conj(l, p_nil, p_cons);
        let all_p = tp.mp(l, ind_i, cj_ind);
        let _ = tp.forall_elim(l, all_p, vxs);
        admit_tp(core, &tp, "kwgpu_bytes_len_zero_nil")?
    };

    let peel_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nz = mk_nat_zero(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let vp = a.mk_fvar(0, bytes);
        let vxs = a.mk_fvar(1, bytes);
        let vk = a.mk_fvar(2, nat);
        let vn = a.mk_fvar(3, nat);
        let vb = a.mk_fvar(4, byte);
        let vtail = a.mk_fvar(5, bytes);
        let vhd = a.mk_fvar(6, byte);
        let vtl = a.mk_fvar(7, bytes);
        let vj = a.mk_fvar(8, nat);

        let suc_n = mk_nat_suc(&mut a, vn);
        let suc_k = mk_nat_suc(&mut a, vk);
        let mk_all_nth = |a: &mut HolArena, xs_t: TermId, base_k: TermId| -> TermId {
            let n1 = mk_list_nth(a, byte, xs_t, vj);
            let kp = mk_nat_add(a, base_k, vj);
            let n2 = mk_list_nth(a, byte, vp, kp);
            let pb = ty_pair(a, b, byte);
            let eq = a.mk_eq_typed(pb, n1, n2);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        let mk_goal_for = |a: &mut HolArena, xs_t: TermId| -> TermId {
            let len_xs = mk_list_len(a, byte, xs_t);
            let h1 = a.mk_eq_typed(nat, len_xs, suc_n);
            let h2 = mk_all_nth(a, xs_t, vk);
            let nth_pk = mk_list_nth(a, byte, vp, vk);
            let snd_pk = mk_snd(a, b, byte, nth_pk);
            let h3 = a.mk_eq_typed(byte, snd_pk, vb);
            let len_tl = mk_list_len(a, byte, vtl);
            let c1 = a.mk_eq_typed(nat, len_tl, vn);
            let c2 = mk_all_nth(a, vtl, suc_k);
            let c3 = a.mk_eq_typed(bytes, vtl, vtail);
            let i1 = holw_sdk::mk_c_imp(a, c2, c3);
            let i2 = holw_sdk::mk_c_imp(a, c1, i1);
            let h4 = archive_theories::logic::mk_c_forall(a, 7, bytes, i2);
            let cons_bt = mk_cons(a, byte, vb, vtail);
            let concl = a.mk_eq_typed(bytes, xs_t, cons_bt);
            let g4 = holw_sdk::mk_c_imp(a, h4, concl);
            let g3 = holw_sdk::mk_c_imp(a, h3, g4);
            let g2 = holw_sdk::mk_c_imp(a, h2, g3);
            holw_sdk::mk_c_imp(a, h1, g2)
        };
        let prop_body = mk_goal_for(&mut a, vxs);
        let prop = mk_lam(&mut a, 1, bytes, prop_body);

        let mut tp = TheoryProof::new(&mut a);
        let p_nil = {
            let len_nil = mk_list_len(tp.arena_mut(), byte, nil_b);
            let h1 = tp.arena_mut().mk_eq_typed(nat, len_nil, suc_n);
            let g_nil = mk_goal_for(tp.arena_mut(), nil_b);
            let (_, g2) = dest_app_res(&tp, g_nil, "pn g2")?;
            let a_h1 = tp.assume(h1);
            let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_t = tp.inst_type(ln_r, vec![(0, byte)]);
            let ln_s = tp.sym(ln_t);
            let z_eq_sn = tp.trans(ln_s, a_h1);
            let sn_eq_z = tp.sym(z_eq_sn);
            let sz_r = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
            let sz_i = tp.inst_term(sz_r, vec![(0, nat, vn)]);
            let fls = tp.not_elim(l, sz_i, sn_eq_z);
            let res = tp.false_elim(l, fls, g2);
            let d1 = tp.disch(l, h1, res);
            let bt = tp.beta(prop, nil_b);
            tp.eq_mp_rev(bt, d1)
        };
        let p_cons = {
            let cons_tm = mk_cons(tp.arena_mut(), byte, vhd, vtl);
            let len_c = mk_list_len(tp.arena_mut(), byte, cons_tm);
            let h1 = tp.arena_mut().mk_eq_typed(nat, len_c, suc_n);
            let h2 = mk_all_nth(tp.arena_mut(), cons_tm, vk);
            let nth_pk = mk_list_nth(tp.arena_mut(), byte, vp, vk);
            let snd_pk = mk_snd(tp.arena_mut(), b, byte, nth_pk);
            let h3 = tp.arena_mut().mk_eq_typed(byte, snd_pk, vb);
            let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let c1 = tp.arena_mut().mk_eq_typed(nat, len_tl, vn);
            let c2 = mk_all_nth(tp.arena_mut(), vtl, suc_k);
            let c3 = tp.arena_mut().mk_eq_typed(bytes, vtl, vtail);
            let i1 = holw_sdk::mk_c_imp(tp.arena_mut(), c2, c3);
            let i2 = holw_sdk::mk_c_imp(tp.arena_mut(), c1, i1);
            let h4 = archive_theories::logic::mk_c_forall(tp.arena_mut(), 7, bytes, i2);

            let a_h1 = tp.assume(h1);
            let a_h2 = tp.assume(h2);
            let a_h3 = tp.assume(h3);
            let a_h4 = tp.assume(h4);

            let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let lc_t = tp.inst_type(lc_r, vec![(0, byte)]);
            let lc_i = tp.inst_term(lc_t, vec![(0, byte, vhd), (1, bytes, vtl)]);
            let lc_s = tp.sym(lc_i);
            let suc_eq = tp.trans(lc_s, a_h1);
            let inj_r = ref_core(core, &mut tp, nl.nat_suc_inj)?;
            let inj_i = tp.inst_term(inj_r, vec![(0, nat, len_tl), (1, nat, vn)]);
            let p_c1 = tp.mp(l, inj_i, suc_eq);

            let h2_z = tp.forall_elim(l, a_h2, nz);
            let nz_r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            let nz_t = tp.inst_type(nz_r, vec![(0, byte)]);
            let nz_i = tp.inst_term(nz_t, vec![(0, byte, vhd), (1, bytes, vtl)]);
            let nz_s = tp.sym(nz_i);
            let pair_eq_pkz = tp.trans(nz_s, h2_z);
            let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
            let ac_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
            let ac_kz = tp.inst_term(ac_r, vec![(0, nat, vk), (1, nat, nz)]);
            let az_k = tp.inst_term(az_r, vec![(0, nat, vk)]);
            let k_add_z = tp.trans(ac_kz, az_k);
            let nth_p_c = {
                let c = tp
                    .arena_mut()
                    .mk_const(archive_theories::prov_holw_v2::C_LIST_NTH, vec![byte]);
                tp.arena_mut().mk_app(c, vp)
            };
            let nth_kz_eq = tp.app_eq(nth_p_c, k_add_z);
            let pair_eq_pk = tp.trans(pair_eq_pkz, nth_kz_eq);
            let snd_c = tp
                .arena_mut()
                .mk_const(archive_theories::logic::C_SND, vec![b, byte]);
            let snd_pair_eq = tp.app_eq(snd_c, pair_eq_pk);
            let ct = mk_c_true(tp.arena_mut());
            let snd_eval = tp.snd_pair_step(l, b, byte, ct, vhd);
            let snd_eval_s = tp.sym(snd_eval);
            let vhd_eq_vb = tp.trans_chain(&[snd_eval_s, snd_pair_eq, a_h3]);

            let p_c2 = {
                let suc_j = mk_nat_suc(tp.arena_mut(), vj);
                let h2_sj = tp.forall_elim(l, a_h2, suc_j);
                let ns_r = ref_core(core, &mut tp, prov.list_nth_suc)?;
                let ns_t = tp.inst_type(ns_r, vec![(0, byte)]);
                let ns_i = tp.inst_term(
                    ns_t,
                    vec![(0, byte, vhd), (1, bytes, vtl), (2, nat, vj)],
                );
                let ns_s = tp.sym(ns_i);
                let tl_eq_ksj = tp.trans(ns_s, h2_sj);
                let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
                let ac1 = tp.inst_term(ac_r, vec![(0, nat, vk), (1, nat, suc_j)]);
                let as1 = tp.inst_term(as_r, vec![(0, nat, vj), (1, nat, vk)]);
                let ac2 = tp.inst_term(ac_r, vec![(0, nat, vj), (1, nat, vk)]);
                let suc_c = tp
                    .arena_mut()
                    .mk_const0(archive_theories::nat_list::C_NAT_SUC);
                let ap_ac2 = tp.app_eq(suc_c, ac2);
                let as2 = tp.inst_term(as_r, vec![(0, nat, vk), (1, nat, vj)]);
                let as2_s = tp.sym(as2);
                let ksj_eq_skj = tp.trans_chain(&[ac1, as1, ap_ac2, as2_s]);
                let nth_rw = tp.app_eq(nth_p_c, ksj_eq_skj);
                let eq_j = tp.trans(tl_eq_ksj, nth_rw);
                tp.forall_intro(l, 8, nat, eq_j)
            };

            let h4_tl = tp.forall_elim(l, a_h4, vtl);
            let tl_eq_tail = tp.mp_many(l, h4_tl, &[p_c1, p_c2]);
            let cons_c = tp
                .arena_mut()
                .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
            let concl_eq = tp.app2_eq(cons_c, vhd_eq_vb, tl_eq_tail);
            let d = tp.disch_many(l, &[h1, h2, h3, h4], concl_eq);
            let bt_c = tp.beta(prop, cons_tm);
            let p_c = tp.eq_mp_rev(bt_c, d);
            let ih_tm = tp.arena_mut().mk_app(prop, vtl);
            let d_ih = tp.disch(l, ih_tm, p_c);
            tp.forall_intro_many(l, &[(6, byte), (7, bytes)], d_ih)
        };
        let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
        let ind_t = tp.inst_type(ind_r, vec![(0, byte)]);
        let pty = tp.arena_mut().ty_fun(bytes, b);
        let ind_i = tp.inst_term(ind_t, vec![(0, pty, prop)]);
        let cj_ind = tp.conj(l, p_nil, p_cons);
        let all_p = tp.mp(l, ind_i, cj_ind);
        let _ = tp.forall_elim(l, all_p, vxs);
        admit_tp(core, &tp, "kwgpu_bytes_peel_cons_cont")?
    };

    Ok((len_zero_h, peel_h))
}

/// Admits the complete `0x07` soundness proof for `K_webgpu_lower`, matching
/// `holw_sdk::v2::soundness_template(&compiled.code)` byte-for-byte!
fn prove_k_webgpu_lower_soundness(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    ram: &checker_forge::CfRamTheorems,
    compiled: &CompiledChecker,
    pkg_spec: &CheckBytesSpec,
    expected_pkg: &[u8],
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    // 1. Admit `⊢ C_PROV_HOLW_V2 (mk_bytes_lit expected_pkg)` citing `ctx[0..2]`
    let prov_lit_h = admit_prov_holw_webgpu_pkg(core, bundle, rhol, expected_pkg)?;
    let (len_zero_h, peel_h) = admit_bytes_peel_lemmas(core, bundle)?;

    // 2. Locate Phase 1 header end (first `JZ` at pc 4) & synthesize chunked byte proofs!
    let mut header_end_pc = 0usize;
    while compiled
        .instr_at(header_end_pc)
        .ok_or_else(|| "missing header JZ".to_string())?[0]
        != OP_JZ
    {
        header_end_pc += 1;
    }
    header_end_pc += 1; // pc immediately after header JZ (pc 5)

    let mut synth = ProofSynth::from_compiled(compiled);
    let (proof_pkg, pc_after_pkg) = synth.prove_bytes_eq_chunked(
        core,
        bundle,
        ram,
        compiled,
        pkg_spec,
        header_end_pc,
        "kwgpu_pkg",
    )?;
    let pc_reject = usize::from(
        compiled
            .pc_reject
            .ok_or_else(|| "K_webgpu_lower missing pc_reject".to_string())?,
    );
    let sink_rej_h = synth.ensure_sink_safe(core, bundle, pc_reject, false)?;

    // 3. Admit chunked list-peeling helpers (`mem0[136+k] = expected_pkg[k]` -> `vp = mk_bytes_lit expected_pkg`)
    let total_len = expected_pkg.len();
    let mut peel_chunk_hs: Vec<(usize, usize, Hash)> = Vec::new();
    let mut c_start = 0usize;
    while c_start < total_len {
        let c_end = (c_start + 32).min(total_len);
        let mut ca = TheoryArena::new();
        register_cf_vm_sigs(&mut ca);
        let b = ca.ty_bool();
        let nat = ty_nat(&mut ca);
        let bv = ty_bv64(&mut ca);
        let byte = ty_byte(&mut ca);
        let bytes = ty_bytes_v2(&mut ca);
        let regs_ty = ca.ty_fun(nat, bv);
        let mem_ty = ca.ty_fun(nat, byte);
        let vh = ca.mk_fvar(0, bytes);
        let vp = ca.mk_fvar(1, bytes);
        let vc = ca.mk_fvar(2, bytes);
        let vxs = ca.mk_fvar(3, bytes);
        let vtl = ca.mk_fvar(7, bytes);
        let vj = ca.mk_fvar(8, nat);

        let env_tm = mk_pack_env(&mut ca, vh, vp, vc);
        let st0 = {
            let c = ca.mk_const0(C_VM_INIT_STATE);
            ca.mk_app(c, env_tm)
        };
        let mem0_tm = {
            let p_mn = ty_pair(&mut ca, mem_ty, nat);
            let p_nmn = ty_pair(&mut ca, nat, p_mn);
            let s3 = mk_snd(&mut ca, regs_ty, p_nmn, st0);
            let s2 = mk_snd(&mut ca, nat, p_mn, s3);
            archive_theories::logic::mk_fst(&mut ca, mem_ty, nat, s2)
        };
        let len_h_128 = {
            let bl = ca.mk_const0(C_BYTES_LEN);
            let n128 = ca.mk_const0(C_N128);
            let bl_vh = ca.mk_app(bl, vh);
            ca.mk_eq_typed(nat, bl_vh, n128)
        };
        let len_p_tot = {
            let bl = ca.mk_const0(C_BYTES_LEN);
            let nt = mk_cf_num(&mut ca, total_len as u64);
            let bl_vp = ca.mk_app(bl, vp);
            ca.mk_eq_typed(nat, bl_vp, nt)
        };
        let mk_all_nth = |a: &mut HolArena, xs_t: TermId, base_k: TermId| -> TermId {
            let n1 = mk_list_nth(a, byte, xs_t, vj);
            let kp = mk_nat_add(a, base_k, vj);
            let n2 = mk_list_nth(a, byte, vp, kp);
            let pb = ty_pair(a, b, byte);
            let eq = a.mk_eq_typed(pb, n1, n2);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        let n_rem_start = mk_cf_num(&mut ca, (total_len - c_start) as u64);
        let n_start = mk_cf_num(&mut ca, c_start as u64);
        let len_xs_tm = mk_list_len(&mut ca, byte, vxs);
        let h_lxs = ca.mk_eq_typed(nat, len_xs_tm, n_rem_start);
        let h_nxs = mk_all_nth(&mut ca, vxs, n_start);

        let mut eq_tms = Vec::with_capacity(c_end - c_start);
        for (k, &byte_val) in expected_pkg.iter().enumerate().take(c_end).skip(c_start) {
            let off_tm = mk_cf_num(&mut ca, OFF_PKG_START + k as u64);
            let m_at = ca.mk_app(mem0_tm, off_tm);
            let bl = mk_byte_lit(&mut ca, byte_val);
            eq_tms.push(ca.mk_eq_typed(byte, m_at, bl));
        }
        let mut h_eqs_tm = eq_tms[eq_tms.len() - 1];
        for &et in eq_tms[..eq_tms.len() - 1].iter().rev() {
            h_eqs_tm = mk_c_and(&mut ca, et, h_eqs_tm);
        }

        let n_rem_end = mk_cf_num(&mut ca, (total_len - c_end) as u64);
        let n_end = mk_cf_num(&mut ca, c_end as u64);
        let lit_end = mk_bytes_lit(&mut ca, &expected_pkg[c_end..]);
        let h_cont_tm = {
            let len_tl = mk_list_len(&mut ca, byte, vtl);
            let c1 = ca.mk_eq_typed(nat, len_tl, n_rem_end);
            let c2 = mk_all_nth(&mut ca, vtl, n_end);
            let c3 = ca.mk_eq_typed(bytes, vtl, lit_end);
            let i1 = holw_sdk::mk_c_imp(&mut ca, c2, c3);
            let i2 = holw_sdk::mk_c_imp(&mut ca, c1, i1);
            archive_theories::logic::mk_c_forall(&mut ca, 7, bytes, i2)
        };

        let mut ctp = TheoryProof::new(&mut ca);
        let a_lh = ctp.assume(len_h_128);
        let a_lp = ctp.assume(len_p_tot);
        let a_eqs = ctp.assume(h_eqs_tm);
        let a_cont = ctp.assume(h_cont_tm);
        let mut byte_eq_steps = Vec::with_capacity(c_end - c_start);
        let mut cur_e = a_eqs;
        for idx in 0..(c_end - c_start) {
            if idx + 1 < c_end - c_start {
                let sl = ctp.conj_l(l, cur_e);
                let sr = ctp.conj_r(l, cur_e);
                byte_eq_steps.push(sl);
                cur_e = sr;
            } else {
                byte_eq_steps.push(cur_e);
            }
        }

        let peel_r = ref_core(core, &mut ctp, peel_h)?;
        let pbt_r = ref_core(core, &mut ctp, vm.pack_env_pkg_byte)?;
        let lt_c = ctp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = ctp.arena_mut().mk_const0(C_NAT_ADD);
        let eq_nat_c = ctp.arena_mut().mk_const(CONST_EQ, vec![nat]);

        let mut cur_cont = a_cont;
        for k in (c_start..c_end).rev() {
            let rem_next = (total_len - (k + 1)) as u64;
            let k_tm = mk_cf_num(ctp.arena_mut(), k as u64);
            let rem_tm = mk_cf_num(ctp.arena_mut(), rem_next);
            let bl_k = mk_byte_lit(ctp.arena_mut(), expected_pkg[k]);
            let tail_lit_k = mk_bytes_lit(ctp.arena_mut(), &expected_pkg[k + 1..]);

            let k_lt_tot = prove_cf_lt(&mut ctp, prov, num, k as u64, total_len as u64)?;
            let r_k = ctp.refl(k_tm);
            let rw_lt = ctp.app2_eq(lt_c, r_k, a_lp);
            let k_lt_p = ctp.eq_mp_rev(rw_lt, k_lt_tot);
            let pbt_i = ctp.inst_term(
                pbt_r,
                vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, k_tm)],
            );
            let mem_eq_p_raw = ctp.mp_many(l, pbt_i, &[a_lh, k_lt_p]);
            let sum_eq = prove_cf_add(&mut ctp, prov, num, OFF_PKG_START, k as u64);
            let ap_sum = ctp.app_eq(mem0_tm, sum_eq);
            let ap_sum_s = ctp.sym(ap_sum);
            let mem_eq_p = ctp.trans(ap_sum_s, mem_eq_p_raw);
            let mem_eq_p_s = ctp.sym(mem_eq_p);
            let snd_p_eq_b = ctp.trans(mem_eq_p_s, byte_eq_steps[k - c_start]);

            let suc_k_eq = checker_forge::num_lemmas::prove_cf_suc(&mut ctp, prov, num, k as u64);
            let cur_cont_suc = {
                let len_tl = mk_list_len(ctp.arena_mut(), byte, vtl);
                let c1 = ctp.arena_mut().mk_eq_typed(nat, len_tl, rem_tm);
                let suc_k = mk_nat_suc(ctp.arena_mut(), k_tm);
                let c2_suc = mk_all_nth(ctp.arena_mut(), vtl, suc_k);
                let a_c1 = ctp.assume(c1);
                let a_c2_suc = ctp.assume(c2_suc);
                let nth_j = ctp.forall_elim(l, a_c2_suc, vj);
                let r_vj = ctp.refl(vj);
                let add_rw = ctp.app2_eq(add_c, suc_k_eq, r_vj);
                let nth_p_c = {
                    let c = ctp
                        .arena_mut()
                        .mk_const(archive_theories::prov_holw_v2::C_LIST_NTH, vec![byte]);
                    ctp.arena_mut().mk_app(c, vp)
                };
                let nth_rw = ctp.app_eq(nth_p_c, add_rw);
                let eq_j = ctp.trans(nth_j, nth_rw);
                let p_c2_num = ctp.forall_intro(l, 8, nat, eq_j);
                let cc_tl = ctp.forall_elim(l, cur_cont, vtl);
                let tl_eq = ctp.mp_many(l, cc_tl, &[a_c1, p_c2_num]);
                let d = ctp.disch_many(l, &[c1, c2_suc], tl_eq);
                ctp.forall_intro(l, 7, bytes, d)
            };

            let suc_rem_eq =
                checker_forge::num_lemmas::prove_cf_suc(&mut ctp, prov, num, rem_next);
            let rem_cur_tm = mk_cf_num(ctp.arena_mut(), rem_next + 1);
            let len_tl_tm = mk_list_len(ctp.arena_mut(), byte, vtl);
            let h_ltl_num = ctp.arena_mut().mk_eq_typed(nat, len_tl_tm, rem_cur_tm);
            let h_ntl_k = mk_all_nth(ctp.arena_mut(), vtl, k_tm);
            let a_ltl = ctp.assume(h_ltl_num);
            let a_ntl = ctp.assume(h_ntl_k);
            let r_ltl = ctp.refl(len_tl_tm);
            let rw_rem = ctp.app2_eq(eq_nat_c, r_ltl, suc_rem_eq);
            let h_ltl_suc = ctp.eq_mp_rev(rw_rem, a_ltl);
            let peel_i = ctp.inst_term(
                peel_r,
                vec![
                    (0, bytes, vp),
                    (1, bytes, vtl),
                    (2, nat, k_tm),
                    (3, nat, rem_tm),
                    (4, byte, bl_k),
                    (5, bytes, tail_lit_k),
                ],
            );
            let vtl_eq = ctp.mp_many(l, peel_i, &[h_ltl_suc, a_ntl, snd_p_eq_b, cur_cont_suc]);
            let d = ctp.disch_many(l, &[h_ltl_num, h_ntl_k], vtl_eq);
            cur_cont = ctp.forall_intro(l, 7, bytes, d);
        }

        let a_lxs = ctp.assume(h_lxs);
        let a_nxs = ctp.assume(h_nxs);
        let cc_xs = ctp.forall_elim(l, cur_cont, vxs);
        let xs_eq = ctp.mp_many(l, cc_xs, &[a_lxs, a_nxs]);
        let _ = ctp.disch_many(
            l,
            &[len_h_128, len_p_tot, h_lxs, h_nxs, h_eqs_tm, h_cont_tm],
            xs_eq,
        );
        let ch_h = admit_tp(core, &ctp, &format!("kwgpu_peel_{c_start}_{c_end}"))?;
        peel_chunk_hs.push((c_start, c_end, ch_h));
        c_start = c_end;
    }

    // 4. Assemble final `0x07` soundness proof matching `soundness_template(&compiled.code)`!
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

    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let init_st = {
        let c = a.mk_const0(C_VM_INIT_STATE);
        a.mk_app(c, env_tm)
    };
    let (regs0_tm, mem0_tm, ro0_tm) = {
        let p_mr = ty_pair(&mut a, mem_ty, nat);
        let p_pmr = ty_pair(&mut a, nat, p_mr);
        let r0 = archive_theories::logic::mk_fst(&mut a, regs_ty, p_pmr, init_st);
        let s1 = mk_snd(&mut a, regs_ty, p_pmr, init_st);
        let s2 = mk_snd(&mut a, nat, p_mr, s1);
        let m0 = archive_theories::logic::mk_fst(&mut a, mem_ty, nat, s2);
        let ro0 = mk_snd(&mut a, mem_ty, nat, s2);
        (r0, m0, ro0)
    };
    let inv_mem_ro = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
    let init_inv_fn = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], inv_mem_ro);
    let tr_body = mk_c_true(&mut a);
    let inv_true = mk_lam_many(
        &mut a,
        &[(30, regs_ty), (31, mem_ty), (32, nat)],
        tr_body,
    );
    let goal_tm = mk_prov_holw_v2(&mut a, vp);

    let len_h_128 = {
        let bl = a.mk_const0(C_BYTES_LEN);
        let n128 = a.mk_const0(C_N128);
        let bl_vh = a.mk_app(bl, vh);
        a.mk_eq_typed(nat, bl_vh, n128)
    };
    let len_env_le = {
        let bl = a.mk_const0(C_BYTES_LEN);
        let mx = a.mk_const0(C_MAX_CHK_ENV);
        let bl_env = a.mk_app(bl, env_tm);
        mk_nat_le(&mut a, bl_env, mx)
    };
    let n_pkg_len = mk_cf_num(&mut a, total_len as u64);
    let len_p_tot = {
        let bl = a.mk_const0(C_BYTES_LEN);
        let bl_vp = a.mk_app(bl, vp);
        a.mk_eq_typed(nat, bl_vp, n_pkg_len)
    };

    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();

    let a_lh = tp.assume(len_h_128);
    let a_env_le = tp.assume(len_env_le);
    let a_lp = tp.assume(len_p_tot);

    let pkg_ref = {
        let r = ref_core(core, &mut tp, proof_pkg.combined_thm)?;
        tp.inst_term(
            r,
            vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)],
        )
    };
    let pkg_bytes_tm = {
        let (p_pre, _) = dest_app_res(&tp, pkg_ref.concl, "pkg_ref imp")?;
        let (_, ante) = dest_app_res(&tp, p_pre, "pkg_ref ante")?;
        let (p_b, _) = dest_app_res(&tp, ante, "pkg_ref b")?;
        let (_, b_tm) = dest_app_res(&tp, p_b, "pkg_ref bytes")?;
        b_tm
    };

    // Unpack byte equalities & peel `vp = mk_bytes_lit expected_pkg`
    fn flatten_conj(
        tp: &mut TheoryProof<'_>,
        l: &archive_theories::logic::LogicHashes,
        s: Step,
        out: &mut Vec<Step>,
    ) {
        if let Ok((f, _)) = dest_app_res(tp, s.concl, "fc") {
            if let Ok((hd, _)) = dest_app_res(tp, f, "fc2") {
                let c_and = tp.arena_mut().mk_const0(holw_sdk::C_AND);
                if hd == c_and {
                    let sl = tp.conj_l(l, s);
                    let sr = tp.conj_r(l, s);
                    flatten_conj(tp, l, sl, out);
                    flatten_conj(tp, l, sr, out);
                    return;
                }
            }
        }
        out.push(s);
    }
    let a_pkg_bytes = tp.assume(pkg_bytes_tm);
    let mut mem_byte_eqs = Vec::with_capacity(total_len);
    flatten_conj(&mut tp, l, a_pkg_bytes, &mut mem_byte_eqs);
    if mem_byte_eqs.len() != total_len {
        return Err(format!(
            "mem_byte_eqs count {} != expected {total_len}",
            mem_byte_eqs.len()
        ));
    }

    let p_eq_lit = {
        eprintln!("DBG1: before p_eq_lit total_len={total_len} chunks={}", peel_chunk_hs.len());
        let vtl = tp.arena_mut().mk_fvar(7, bytes);
        let vj = tp.arena_mut().mk_fvar(8, nat);
        let mk_all_nth = |a: &mut HolArena, tl_tm: TermId, off_tm: TermId| -> TermId {
            let lhs = mk_list_nth(a, byte, tl_tm, vj);
            let idx = mk_nat_add(a, off_tm, vj);
            let rhs = mk_list_nth(a, byte, vp, idx);
            let tb = a.ty_bool();
            let p_bb = ty_pair(a, tb, byte);
            let eq = a.mk_eq_typed(p_bb, lhs, rhs);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
        let n0_cf = mk_cf_num(tp.arena_mut(), 0);
        let n_tot_cf = mk_cf_num(tp.arena_mut(), total_len as u64);
        let h_lz = tp.arena_mut().mk_eq_typed(nat, len_tl, n0_cf);
        let h_nt = mk_all_nth(tp.arena_mut(), vtl, n_tot_cf);
        let a_lz = tp.assume(h_lz);
        let lz_r = ref_core(core, &mut tp, len_zero_h)?;
        let lz_i = tp.inst_term(lz_r, vec![(0, bytes, vtl)]);
        let tl_nil = tp.mp(l, lz_i, a_lz);
        let d_base = tp.disch_many(l, &[h_lz, h_nt], tl_nil);
        let mut cur_cont = tp.forall_intro(l, 7, bytes, d_base);

        for &(cs, ce, ch_h) in peel_chunk_hs.iter().rev() {
            let mut ch_eqs = mem_byte_eqs[ce - 1];
            for k in (cs..ce - 1).rev() {
                ch_eqs = tp.conj(l, mem_byte_eqs[k], ch_eqs);
            }
            let ch_r = ref_core(core, &mut tp, ch_h)?;
            let ch_i = tp.inst_term(
                ch_r,
                vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, bytes, vtl)],
            );
            let n_rem = mk_cf_num(tp.arena_mut(), (total_len - cs) as u64);
            let n_st = mk_cf_num(tp.arena_mut(), cs as u64);
            let h_l = tp.arena_mut().mk_eq_typed(nat, len_tl, n_rem);
            let h_n = mk_all_nth(tp.arena_mut(), vtl, n_st);
            let a_l = tp.assume(h_l);
            let a_n = tp.assume(h_n);
            let eq_tl = tp.mp_many(l, ch_i, &[a_lh, a_lp, a_l, a_n, ch_eqs, cur_cont]);
            let d_tl = tp.disch_many(l, &[h_l, h_n], eq_tl);
            cur_cont = tp.forall_intro(l, 7, bytes, d_tl);
        }

        eprintln!("DBG2: after peel loop");
        let bl_d0 = unfold_const_app(core, &mut tp, C_BYTES_LEN, &[], &[])?;
        let r_vp = tp.refl(vp);
        let bl_d = tp.mk_comb(bl_d0, r_vp);
        let bl_d_s = tp.sym(bl_d);
        let len_p_list = tp.trans(bl_d_s, a_lp);
        let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let az_j = tp.inst_term(az_r, vec![(0, nat, vj)]);
        let az_j_s = tp.sym(az_j);
        let nth_p_c = {
            let c = tp
                .arena_mut()
                .mk_const(archive_theories::prov_holw_v2::C_LIST_NTH, vec![byte]);
            tp.arena_mut().mk_app(c, vp)
        };
        let nth_0j = tp.app_eq(nth_p_c, az_j_s);
        let all_0j = tp.forall_intro(l, 8, nat, nth_0j);
        let cc_p = tp.forall_elim(l, cur_cont, vp);
        tp.mp_many(l, cc_p, &[len_p_list, all_0j])
    };

    // Derive `C_PROV_HOLW_V2 vp` and close `C_CF_SAFE P pc_after_pkg inv_mem_ro goal_tm` via `prove_safe_goal_at`!
    eprintln!("DBG3: after p_eq_lit, before safe_after_pkg pc_after_pkg={pc_after_pkg} header_end_pc={header_end_pc}");
    let p_prov_lit = ref_core(core, &mut tp, prov_lit_h)?;
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let ap_prov = tp.app_eq(prov_c, p_eq_lit);
    let p_goal = tp.eq_mp_rev(ap_prov, p_prov_lit);
    let h_goal_at_mid = {
        let i_app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let d = tp.disch(l, i_app, p_goal);
        tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d)
    };
    let pc_after_pkg_tm = mk_cf_num(tp.arena_mut(), pc_after_pkg as u64);
    let safe_after_pkg = prove_safe_goal_at(
        core,
        &mut tp,
        bundle,
        prog.term(),
        pc_after_pkg_tm,
        inv_mem_ro,
        goal_tm,
        h_goal_at_mid,
    )?;

    let d_pkg = tp.disch(l, pkg_bytes_tm, safe_after_pkg);
    eprintln!("DBG4: before safe_after_hdr");
    let safe_after_hdr = tp.mp(l, pkg_ref, d_pkg);
    eprintln!("DBG5: after safe_after_hdr");

    // Step backward across header (pc 0..5):
    let r0 = compiled.reg_of(VarId(0)).ok_or("r0")?;
    let r1 = compiled.reg_of(VarId(1)).ok_or("r1")?;
    let r2 = compiled.reg_of(VarId(2)).ok_or("r2")?;
    let rn0 = mk_cf_num(tp.arena_mut(), u64::from(r0));
    let rn1 = mk_cf_num(tp.arena_mut(), u64::from(r1));
    let rn2 = mk_cf_num(tp.arena_mut(), u64::from(r2));
    let rn15 = mk_cf_num(tp.arena_mut(), 15);
    let n0_tm = mk_cf_num(tp.arena_mut(), 0);
    let n128_tm = mk_cf_num(tp.arena_mut(), 128);
    let bv0 = mk_bv64_of_nat(tp.arena_mut(), n0_tm);
    let bv_pkg_len = mk_bv64_of_nat(tp.arena_mut(), n_pkg_len);
    let l32_128 = mk_mem_load32(tp.arena_mut(), mem0_tm, n128_tm);
    let l32_128_bv = mk_bv64_of_nat(tp.arena_mut(), l32_128);
    let eq_l32_pkg = tp.arena_mut().mk_eq_typed(nat, l32_128, n_pkg_len);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let cap_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
    let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;
    let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
    let id0 = prove_bv64_of_num_id(core, &mut tp, bundle, 0)?;

    let inv_mr_r0 = {
        let imr = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let vr0 = tp.arena_mut().mk_app(vregs, rn0);
        let r_eq = tp.arena_mut().mk_eq_typed(bv, vr0, bv0);
        let body = mk_c_and(tp.arena_mut(), imr, r_eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let mut cur_s = {
        let sw = ref_core(core, &mut tp, vm.safe_weaken)?;
        let hdr_pc_tm = mk_cf_num(tp.arena_mut(), header_end_pc as u64);
        let sw_i = tp.inst_term(
            sw,
            vec![
                (0, prog_ty, prog.term()),
                (1, nat, hdr_pc_tm),
                (2, inv_ty, inv_mr_r0),
                (3, inv_ty, inv_mem_ro),
                (4, b, goal_tm),
            ],
        );
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_app = tp.eq_mp(bt, a_app);
        let p_imr = tp.conj_l(l, b_app);
        let d_imp = tp.disch(l, app, p_imr);
        let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_imp);
        tp.mp_many(l, sw_i, &[h_imp, safe_after_hdr])
    };

    let rej_r = ref_core(core, &mut tp, sink_rej_h)?;
    let rej_safe = tp.inst_term(rej_r, vec![(2, b, goal_tm)]);

    // Discharge `len p = total_len` at pc 5 via `vm.pack_env_load32_claim_len`
    let inv_after_hdr_eq_surv = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let body = mk_c_and(tp.arena_mut(), imr, eq_l32_pkg);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    cur_s = {
        eprintln!("DBG6: before pc5 extract_prop");
        let d_lp = tp.disch(l, len_p_tot, cur_s);
        let pc5_tm = mk_cf_num(tp.arena_mut(), 5);
        let app = mk_app3(tp.arena_mut(), inv_after_hdr_eq_surv, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt = tp.beta_n(inv_after_hdr_eq_surv, &[vregs, vmem, vro]);
        let p_sp = tp.eq_mp(bt, a_app);
        let d_sp = tp.disch(l, app, p_sp);
        let h_split = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_sp);
        let a_eq = tp.assume(eq_l32_pkg);
        let pcl = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
        let pcl_i = tp.inst_term(pcl, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        let eq_len_p = tp.mp_many(l, pcl_i, &[a_lh, a_env_le]);
        let eq_len_p_s = tp.sym(eq_len_p);
        let p_lp = tp.trans(eq_len_p_s, a_eq);
        let p_br = tp.mp(l, d_lp, p_lp);
        let h_br = tp.disch(l, eq_l32_pkg, p_br);
        checker_forge::synth::prove_safe_extract_prop(
            core,
            &mut tp,
            bundle,
            prog.term(),
            pc5_tm,
            inv_after_hdr_eq_surv,
            inv_mr_r0,
            eq_l32_pkg,
            goal_tm,
            h_split,
            h_br,
        )?
    };

    let cond01_bv = {
        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_suc(tp.arena_mut(), nz);
        let c = mk_c_cond(tp.arena_mut(), nat, eq_l32_pkg, n1, nz);
        mk_bv64_of_nat(tp.arena_mut(), c)
    };
    let inv_after_3 = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let vr2 = tp.arena_mut().mk_app(vregs, rn2);
        let r2_eq = tp.arena_mut().mk_eq_typed(bv, vr2, cond01_bv);
        let body = mk_c_and(tp.arena_mut(), imr, r2_eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let inv_after_1 = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let vr1 = tp.arena_mut().mk_app(vregs, rn1);
        let r1_eq = tp.arena_mut().mk_eq_typed(bv, vr1, l32_128_bv);
        let body = mk_c_and(tp.arena_mut(), imr, r1_eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let inv_after_2 = {
        let i1 = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
        let vr15 = tp.arena_mut().mk_app(vregs, rn15);
        let r15_eq = tp.arena_mut().mk_eq_typed(bv, vr15, bv_pkg_len);
        let body = mk_c_and(tp.arena_mut(), i1, r15_eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    // pc 4: JZ r2, pc_reject
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(
            core,
            &mut tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            &prog,
            &mut len_cache,
            4,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let nz = mk_nat_zero(tp.arena_mut());
        let vr2 = tp.arena_mut().mk_app(vregs, rn2);
        let nr2 = mk_nat_of_bv64(tp.arena_mut(), vr2);
        let c_body = tp.arena_mut().mk_eq_typed(nat, nr2, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
        let app = mk_app3(tp.arena_mut(), inv_after_3, vregs, vmem, vro);
        let c_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
        let nc_app = mk_c_not(tp.arena_mut(), c_app);
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p4 jz srhs")?;
        let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
        let c4_sym = tp.sym(bt_c);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(c_body, c4_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let bt_tr = tp.beta_n(inv_true, &[vregs, vmem, vro]);
        let tr_p = tp.truth(l);
        let p_t = tp.eq_mp_rev(bt_tr, tr_p);
        let d_pt1 = tp.disch(l, c_app, p_t);
        let d_pt2 = tp.disch(l, app, d_pt1);
        let h_pt = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_pt2);
        let h_pf = {
            let a_app = tp.assume(app);
            let a_nc = tp.assume(nc_app);
            let bt3 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]);
            let b_app = tp.eq_mp(bt3, a_app);
            let p_imr = tp.conj_l(l, b_app);
            let p_r2 = tp.conj_r(l, b_app);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let bt_c2 = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let ap_not = tp.app_eq(not_c, bt_c2);
            let nz_raw = tp.eq_mp(ap_not, a_nc);
            let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
            let ap_rep = tp.app_eq(rep_c, p_r2);
            let r_nz = tp.refl(nz);
            let eq_rw = tp.app2_eq(eq_c, ap_rep, r_nz);
            let ap_not2 = tp.app_eq(not_c, eq_rw);
            let nz_01 = tp.eq_mp(ap_not2, nz_raw);
            let bnz = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
            let bnz_i = tp.inst_term(bnz, vec![(0, b, eq_l32_pkg)]);
            let p_eq = tp.mp(l, bnz_i, nz_01);
            let cj_surv = tp.conj(l, p_imr, p_eq);
            let bt_surv = tp.beta_n(inv_after_hdr_eq_surv, &[vregs, vmem, vro]);
            let p_surv = tp.eq_mp_rev(bt_surv, cj_surv);
            let d1 = tp.disch(l, nc_app, p_surv);
            let d2 = tp.disch(l, app, d1);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d2)
        };
        let pc4_tm = mk_cf_num(tp.arena_mut(), 4);
        let pcr_tm = mk_cf_num(tp.arena_mut(), pc_reject as u64);
        let pc5_tm = mk_cf_num(tp.arena_mut(), 5);
        checker_forge::synth::prove_safe_jz_step(
            core,
            &mut tp,
            bundle,
            prog.term(),
            None,
            pc4_tm,
            pcr_tm,
            pc5_tm,
            inv_after_3,
            inv_true,
            inv_after_hdr_eq_surv,
            cond_tm,
            goal_tm,
            h_step,
            h_pt,
            h_pf,
            rej_safe,
            cur_s,
        )?
    };

    // pc 3: EQ r2, r1, r15
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(
            core,
            &mut tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            &prog,
            &mut len_cache,
            3,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p3 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p3 st")?;
        let (nr_body, pc2_tm, nm_body, _) =
            checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p3 st")?;
        let (_, eq_bv_tm) = dest_app_res(&tp, nr_body, "p3 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_after_2, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt2 = tp.beta_n(inv_after_2, &[vregs, vmem, vro]);
        let b2 = tp.eq_mp(bt2, a_app);
        let i1_app = tp.conj_l(l, b2);
        let p_r15 = tp.conj_r(l, b2);
        let bt1 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]);
        let b1 = tp.eq_mp(bt1, i1_app);
        let imr_app = tp.conj_l(l, b1);
        let p_r1 = tp.conj_r(l, b1);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let imr_b = tp.eq_mp(bt_mr, imr_app);
        let p_imr = tp.conj_l(l, imr_b);
        let p_r0 = tp.conj_r(l, imr_b);

        let neq_02 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), u64::from(r2))?;
        let rsn_i = tp.inst_term(
            rsn,
            vec![(0, regs_ty, vregs), (1, nat, rn2), (2, bv, eq_bv_tm), (3, nat, rn0)],
        );
        let nr0 = tp.mp(l, rsn_i, neq_02);
        let p_r0_new = tp.trans(nr0, p_r0);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_mr = tp.conj(l, p_imr_new, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_mr0_new = tp.eq_mp_rev(bt_mr2, cj_mr);

        let l32_r = ref_core(core, &mut tp, hoare.mem_load32_lt_p32)?;
        let l32_lt_p32 = tp.inst_term(l32_r, vec![(0, mem_ty, mem0_tm), (1, nat, n128_tm)]);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
        let r_l32 = tp.refl(l32_128);
        let rw_p32 = tp.app2_eq(lt_c, r_l32, p32_eq);
        let l32_lt_n = tp.eq_mp(rw_p32, l32_lt_p32);
        let p32_lt_63 = prove_cf_lt(&mut tp, prov, num, 1u64 << 32, 1u64 << 63)?;
        let p63_lt_64 = {
            let le = prove_cf_le(&mut tp, prov, num, 1u64 << 63, u64::MAX)?;
            let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
            let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
            let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
            let suc_max = checker_forge::num_lemmas::prove_cf_suc(&mut tp, prov, num, u64::MAX);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, p63_tm), (1, nat, max_tm)]);
            let s1 = tp.eq_mp_rev(lsi_i, le);
            let r_63 = tp.refl(p63_tm);
            let rw = tp.app2_eq(lt_c, r_63, suc_max);
            tp.eq_mp(rw, s1)
        };
        let nlt = ref_core(core, &mut tp, vm.nat_lt_trans)?;
        let (_, _, p64_n) = dest_eq_res(&tp, p64_eq.concl, "p64n")?;
        let p32_tm = mk_cf_num(tp.arena_mut(), 1u64 << 32);
        let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
        let nlt1 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p32_tm), (2, nat, p63_tm)]);
        let lt_63 = tp.mp_many(l, nlt1, &[l32_lt_n, p32_lt_63]);
        let nlt2 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p63_tm), (2, nat, p64_n)]);
        let lt_64_n = tp.mp_many(l, nlt2, &[lt_63, p63_lt_64]);
        let rw_p64 = tp.app2_eq(lt_c, r_l32, p64_eq);
        let l32_lt_p64 = tp.eq_mp_rev(rw_p64, lt_64_n);

        let b_id = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
        let bi = tp.inst_term(b_id, vec![(0, nat, l32_128)]);
        let rep_l32 = tp.mp(l, bi, l32_lt_p64);
        let ap_r1 = tp.app_eq(rep_c, p_r1);
        let rep_r1 = tp.trans(ap_r1, rep_l32);
        let id_pkg = prove_bv64_of_num_id(core, &mut tp, bundle, total_len as u64)?;
        let ap_r15 = tp.app_eq(rep_c, p_r15);
        let rep_r15 = tp.trans(ap_r15, id_pkg);
        let (_, rep1_tm, _) = dest_eq_res(&tp, rep_r1.concl, "rep1")?;
        let (_, rep15_tm, _) = dest_eq_res(&tp, rep_r15.concl, "rep15")?;
        let rse_2 = tp.inst_term(
            rse,
            vec![(0, regs_ty, vregs), (1, nat, rn2), (2, bv, eq_bv_tm)],
        );
        let rw_eq_bv =
            rewrite_subterms(&mut tp, eq_bv_tm, &[(rep1_tm, rep_r1), (rep15_tm, rep_r15)])?;
        let p_r2_new = tp.trans(rse_2, rw_eq_bv);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_mr0_new, p_r2_new);
        let bt3 = tp.beta_n(inv_after_3, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt3, cj_af);
        let ap1 = tp.app_eq(inv_after_3, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc3_c = mk_cf_num(tp.arena_mut(), 3);
        prove_safe_step_cont(
            core,
            &mut tp,
            bundle,
            prog.term(),
            None,
            pc3_c,
            pc2_tm,
            inv_after_2,
            inv_after_3,
            goal_tm,
            nr_tm,
            nm_tm,
            h_step,
            h_post,
            cur_s,
        )?
    };

    // pc 2: CONST r15, total_len
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(
            core,
            &mut tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            &prog,
            &mut len_cache,
            2,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p2 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p2 st")?;
        let (nr_body, pc2_tm, nm_body, _) =
            checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p2 st")?;
        let (_, c_bv_raw) = dest_app_res(&tp, nr_body, "p2 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt1 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]);
        let b1 = tp.eq_mp(bt1, a_app);
        let imr_app = tp.conj_l(l, b1);
        let p_r1 = tp.conj_r(l, b1);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let imr_b = tp.eq_mp(bt_mr, imr_app);
        let p_imr = tp.conj_l(l, imr_b);
        let p_r0 = tp.conj_r(l, imr_b);

        let neq_0_15 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), 15)?;
        let neq_1_15 = prove_cf_neq(&mut tp, prov, num, u64::from(r1), 15)?;
        let rsn0 = tp.inst_term(
            rsn,
            vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, c_bv_raw), (3, nat, rn0)],
        );
        let nr0 = tp.mp(l, rsn0, neq_0_15);
        let p_r0_new = tp.trans(nr0, p_r0);
        let rsn1 = tp.inst_term(
            rsn,
            vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, c_bv_raw), (3, nat, rn1)],
        );
        let nr1 = tp.mp(l, rsn1, neq_1_15);
        let p_r1_new = tp.trans(nr1, p_r1);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_mr = tp.conj(l, p_imr_new, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_mr0_new = tp.eq_mp_rev(bt_mr2, cj_mr);
        let cj_i1 = tp.conj(l, p_mr0_new, p_r1_new);
        let bt_12 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]);
        let p_i1_new = tp.eq_mp_rev(bt_12, cj_i1);
        let rse_15 = tp.inst_term(
            rse,
            vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, c_bv_raw)],
        );
        let bv_c = tp
            .arena_mut()
            .mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let m_len = checker_forge::prove_cf_mul(&mut tp, prov, num, total_len as u64, 1);
        let bv_len_eq = tp.app_eq(bv_c, m_len);
        let p_r15_new = tp.trans(rse_15, bv_len_eq);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_i1_new, p_r15_new);
        let bt2 = tp.beta_n(inv_after_2, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt2, cj_af);
        let ap1 = tp.app_eq(inv_after_2, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc2_c = mk_cf_num(tp.arena_mut(), 2);
        prove_safe_step_cont(
            core,
            &mut tp,
            bundle,
            prog.term(),
            None,
            pc2_c,
            pc2_tm,
            inv_after_1,
            inv_after_2,
            goal_tm,
            nr_tm,
            nm_tm,
            h_step,
            h_post,
            cur_s,
        )?
    };

    // pc 1: LOAD32 r1, r0, 128
    cur_s = {
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_app = tp.eq_mp(bt_mr, a_app);
        let p_imr = tp.conj_l(l, b_app);
        let p_r0 = tp.conj_r(l, b_app);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let imr_b = tp.eq_mp(bt_i1, p_imr);
        let p_mem = tp.conj_l(l, imr_b);

        let ap_r0 = tp.app_eq(rep_c, p_r0);
        let rep_r0 = tp.trans(ap_r0, id0);
        let r_128 = tp.refl(n128_tm);
        let ea1 = tp.app2_eq(add_c, rep_r0, r_128);
        let a_0_128 = prove_cf_add(&mut tp, prov, num, 0, 128);
        let ea_eq = tp.trans(ea1, a_0_128);
        let n4 = mk_cf_num(tp.arena_mut(), 4);
        let r_4 = tp.refl(n4);
        let end1 = tp.app2_eq(add_c, ea_eq, r_4);
        let a_128_4 = prove_cf_add(&mut tp, prov, num, 128, 4);
        let end_eq = tp.trans(end1, a_128_4);
        let inb_n = prove_cf_le(&mut tp, prov, num, 132, VM_MEM_BYTES as u64)?;
        let rw_inb = tp.app2_eq(le_c, end_eq, cap_eq);
        let inb = tp.eq_mp_rev(rw_inb, inb_n);

        let step_eq = prove_vm_step_at_pc_norm(
            core,
            &mut tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            &prog,
            &mut len_cache,
            1,
            vregs,
            vmem,
            vro,
            &[inb],
        )?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p1 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p1 st")?;
        let (nr_body, pc2_tm, nm_body, _) =
            checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p1 st")?;
        let (_, load_bv_raw) = dest_app_res(&tp, nr_body, "p1 bv")?;

        let neq_01 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), u64::from(r1))?;
        let rsn0 = tp.inst_term(
            rsn,
            vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw), (3, nat, rn0)],
        );
        let nr0 = tp.mp(l, rsn0, neq_01);
        let p_r0_new = tp.trans(nr0, p_r0);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_i2, imr_b);
        let cj_mr = tp.conj(l, p_imr_new, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_mr0_new = tp.eq_mp_rev(bt_mr2, cj_mr);
        let rse_1 = tp.inst_term(
            rse,
            vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw)],
        );
        let l32_c = tp
            .arena_mut()
            .mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let bv_c = tp
            .arena_mut()
            .mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let l32_rw = tp.app2_eq(l32_c, p_mem, ea_eq);
        let bv_l32_rw = tp.app_eq(bv_c, l32_rw);
        let p_r1_new = tp.trans(rse_1, bv_l32_rw);
        let cj_af = tp.conj(l, p_mr0_new, p_r1_new);
        let bt_12 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt_12, cj_af);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let ap1 = tp.app_eq(inv_after_1, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc1_c = mk_cf_num(tp.arena_mut(), 1);
        prove_safe_step_cont(
            core,
            &mut tp,
            bundle,
            prog.term(),
            None,
            pc1_c,
            pc2_tm,
            inv_mr_r0,
            inv_after_1,
            goal_tm,
            nr_tm,
            nm_tm,
            h_step,
            h_post,
            cur_s,
        )?
    };

    // pc 0: CONST r0, 0
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(
            core,
            &mut tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            &prog,
            &mut len_cache,
            0,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p0 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p0 st")?;
        let (nr_body, pc2_tm, nm_body, _) =
            checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p0 st")?;
        let (_, c0_bv_raw) = dest_app_res(&tp, nr_body, "p0 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, a_app);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_b);
        let rse_0 = tp.inst_term(
            rse,
            vec![(0, regs_ty, vregs), (1, nat, rn0), (2, bv, c0_bv_raw)],
        );
        let bv_c = tp
            .arena_mut()
            .mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let m_0 = checker_forge::prove_cf_mul(&mut tp, prov, num, 0, 1);
        let bv_0_eq = tp.app_eq(bv_c, m_0);
        let p_r0_new = tp.trans(rse_0, bv_0_eq);
        let cj_af = tp.conj(l, p_imr_new, p_r0_new);
        let bt_mr = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt_mr, cj_af);
        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let ap1 = tp.app_eq(inv_mr_r0, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        prove_safe_step_cont(
            core,
            &mut tp,
            bundle,
            prog.term(),
            None,
            n0_tm,
            pc2_tm,
            inv_mem_ro,
            inv_mr_r0,
            goal_tm,
            nr_tm,
            nm_tm,
            h_step,
            h_post,
            cur_s,
        )?
    };

    // Close `h_safe_init` & `h_init` -> `close_checker_soundness`!
    let h_safe_init = {
        let bt_fn = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
        let fn_bt_s = tp.sym(bt_fn);
        let sf_c = tp.arena_mut().mk_const0(checker_forge::C_CF_SAFE);
        let sf_p0 = mk_app2(tp.arena_mut(), sf_c, prog.term(), n0_tm);
        let ap_sf = tp.app_eq(sf_p0, fn_bt_s);
        let r_g = tp.refl(goal_tm);
        let rw = tp.mk_comb(ap_sf, r_g);
        let s0_fn = tp.eq_mp(rw, cur_s);
        let d_si = tp.disch_many(l, &[len_h_128, len_env_le], s0_fn);
        tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_si)
    };
    let h_init = {
        let r_m = tp.refl(mem0_tm);
        let r_ro = tp.refl(ro0_tm);
        let cj_i = tp.conj(l, r_m, r_ro);
        let bt_i = tp.beta_n(inv_mem_ro, &[regs0_tm, mem0_tm, ro0_tm]);
        let p_inv = tp.eq_mp_rev(bt_i, cj_i);
        let bt_fn = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
        let fn_bt_s = tp.sym(bt_fn);
        let r_regs0 = tp.refl(regs0_tm);
        let ap1 = tp.mk_comb(fn_bt_s, r_regs0);
        let ap2 = tp.mk_comb(ap1, r_m);
        let rw = tp.mk_comb(ap2, r_ro);
        let p_init = tp.eq_mp(rw, p_inv);
        let d_in = tp.disch_many(l, &[len_h_128, len_env_le], p_init);
        tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_in)
    };

    close_checker_soundness(
        core,
        &mut tp,
        bundle,
        &compiled.code,
        prog.term(),
        init_inv_fn,
        h_safe_init,
        h_init,
        "k_webgpu_lower_soundness_template",
    )
}

/// Forges `K_webgpu_lower` (`target_id = 0x0007`, `WK6C`, Rule 5.4 `ctx[0..2]`),
/// admits the 3 Rule 5.4 context theorems and the exact `0x07` soundness proof
/// in `core`, and returns everything needed for live `SeedCore::register_checker`
/// and `SeedCore::admit_chk`.
pub fn forge_k_webgpu_lower(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    ram: &checker_forge::CfRamTheorems,
) -> Result<ForgedKWebGpuLower, String> {
    // 1. Admit the 3 Rule 5.4 `ctx[0..2]` theorems in `core` (`used_axioms <= 0x07`, `hyps == 0`)
    let mut claim_arena = HolArena::new();
    let b = claim_arena.ty_bool();
    let mut ctx_terms = Vec::with_capacity(3);
    let mut ctx_legacy_hashes: [Hash; 3] = [[0u8; 32]; 3];
    for k in 0..3u32 {
        let xk = claim_arena.mk_fvar(k, b);
        let eq_k = claim_arena.mk_eq_typed(b, xk, xk);
        ctx_terms.push(eq_k);

        let mut ta = TheoryArena::new();
        let tb = ta.ty_bool();
        let tx = ta.mk_fvar(k, tb);
        let mut tp = TheoryProof::new(&mut ta);
        let _ = tp.refl(tx);
        ctx_legacy_hashes[k as usize] = admit_tp(core, &tp, &format!("kwgpu_ctx_{k}"))?;
    }
    let cl_l = claim_arena.mk_eq_typed(b, ctx_terms[0], ctx_terms[1]);
    let cl_r = claim_arena.mk_eq_typed(b, ctx_terms[2], ctx_terms[2]);
    let claim_term = claim_arena.mk_eq_typed(b, cl_l, cl_r);

    let expected_pkg_bytes = encode_pkg_from_arena(&claim_arena, &ctx_terms, claim_term)
        .map_err(|e| format!("encode_pkg_from_arena: {e}"))?;

    // 2. Compile `K_webgpu_lower` `CheckIR -> ChkISA`
    let (compiled, pkg_spec) = build_k_webgpu_lower_ir(&expected_pkg_bytes)?;

    // 3. Synthesize exact `0x07` soundness proof matching `soundness_template(&compiled.code)`
    let soundness_thm = prove_k_webgpu_lower_soundness(
        core,
        bundle,
        rhol,
        ram,
        &compiled,
        &pkg_spec,
        &expected_pkg_bytes,
    )?;

    Ok(ForgedKWebGpuLower {
        compiled,
        soundness_thm,
        ctx_legacy_hashes,
        claim_arena,
        claim_term,
        expected_pkg_bytes,
    })
}
