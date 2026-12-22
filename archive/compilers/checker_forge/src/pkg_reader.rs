//! Reusable `pkg_reader` `CheckIR` library matching Lock 1 §2.5 (136-byte input
//! envelope header), §3.2 (`encode_pkg`), and Rule 5.4 (embedded canonical byte
//! verification for cited `ctx[j]` lemmas).
//!
//! Zero external crates, zero `unsafe`, zero panics.

use holw_sdk::v2::{CHK_HEADER_BYTES, MAX_CHK_ENV};

use crate::ir::{BinOpKind, IrBuilder, LoopInvHol, MemWidth, Operand, ReturnCode, VarId};

/// Offset of `claim_len` (`le32`) in the §2.5 136-byte header.
pub const OFF_CLAIM_LEN: u8 = 128;
/// Offset of `cert_len` (`le32`) in the §2.5 136-byte header.
pub const OFF_CERT_LEN: u8 = 132;
/// Start offset of `claim_bytes = encode_pkg(sig, ctx, claim)` in VM memory (§2.5).
pub const OFF_PKG_START: u64 = CHK_HEADER_BYTES as u64;

/// Statically disjoint 1 MiB scratch regions strictly above `MAX_CHK_ENV = 4 MiB` (§2.3).
/// Every address in `[0x400000 .. 0x800000)` is guaranteed `>= ro_end` for every
/// non-trapping envelope (`ro_end <= MAX_CHK_ENV`), eliminating aliasing with `[0..ro_end)`.
pub const SCRATCH_REGION_0: u64 = 0x0040_0000;
pub const SCRATCH_REGION_1: u64 = 0x0050_0000;
pub const SCRATCH_REGION_2: u64 = 0x0060_0000;
pub const SCRATCH_REGION_3: u64 = 0x0070_0000;

/// Register roles for `pkg_reader` header loading.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PkgHeaderVars {
    pub cur: VarId,
    pub pkg_end: VarId,
    pub cert_end: VarId,
    pub tmp: VarId,
}

/// Emits `CheckIR` loading the §2.5 header:
/// - `cur = 136`
/// - `pkg_end = 136 + load32(0 + 128)`
/// - `cert_end = pkg_end + load32(0 + 132)`
/// - guards `pkg_end <= MAX_CHK_ENV` and `cert_end <= MAX_CHK_ENV` (else `Reject`).
pub fn emit_load_header(b: &mut IrBuilder, v: PkgHeaderVars) {
    b.let_const(v.tmp, 0);
    // claim_len -> cur temporarily, cert_len -> cert_end temporarily
    b.load(v.cur, MemWidth::U32, v.tmp, OFF_CLAIM_LEN);
    b.load(v.cert_end, MemWidth::U32, v.tmp, OFF_CERT_LEN);
    // pkg_end = 136 + claim_len
    b.binop(v.pkg_end, BinOpKind::Add, v.cur, OFF_PKG_START);
    // cert_end = pkg_end + cert_len
    b.binop(v.cert_end, BinOpKind::Add, v.pkg_end, v.cert_end);
    // Guard pkg_end <= MAX_CHK_ENV  <=>  pkg_end < MAX_CHK_ENV + 1
    b.binop(
        v.tmp,
        BinOpKind::LtU,
        v.pkg_end,
        (MAX_CHK_ENV as u64) + 1,
    );
    b.guard_reject(v.tmp);
    // Guard cert_end <= MAX_CHK_ENV
    b.binop(
        v.tmp,
        BinOpKind::LtU,
        v.cert_end,
        (MAX_CHK_ENV as u64) + 1,
    );
    b.guard_reject(v.tmp);
    // Set cursor to pkg start (136)
    b.let_const(v.cur, OFF_PKG_START);
}

/// Emits `CheckIR` verifying that `mem[cur .. cur + expected.len()] == expected`
/// and advancing `cur += expected.len()`, halting with `on_fail` on bounds or
/// byte mismatch.
///
/// Used directly to enforce **Lock 1 Rule 5.4** (comparing `ctx[j]` against its
/// embedded canonical bytes) and fixed `sig`/wrapper prefixes.
///
/// Uses 64-bit `LOAD64` chunks with `imm8` offsets up to 248 (batching cursor
/// updates once every 256 bytes) plus `LOAD32`/`LOAD8` for tail bytes `< 8`.
pub fn emit_check_bytes_eq(
    b: &mut IrBuilder,
    cur: VarId,
    end: VarId,
    expected: &[u8],
    tmp_val: VarId,
    tmp_cmp: VarId,
    on_fail: ReturnCode,
) {
    if expected.is_empty() {
        return;
    }
    let total = expected.len() as u64;
    // Bounds check: cur + total <= end  <=>  cur + total < end + 1
    b.binop(tmp_val, BinOpKind::Add, cur, total);
    b.binop(tmp_cmp, BinOpKind::Add, end, 1u64);
    b.binop(tmp_cmp, BinOpKind::LtU, tmp_val, tmp_cmp);
    b.guard(tmp_cmp, on_fail);

    let mut pos = 0usize;
    while pos < expected.len() {
        // Process up to 248 bytes relative to `cur` before bumping `cur`.
        let window_start = pos;
        let window_limit = expected.len().min(window_start + 256);
        while pos + 8 <= window_limit && (pos - window_start) <= 248 {
            let off = (pos - window_start) as u8;
            let chunk = u64::from_le_bytes([
                expected[pos],
                expected[pos + 1],
                expected[pos + 2],
                expected[pos + 3],
                expected[pos + 4],
                expected[pos + 5],
                expected[pos + 6],
                expected[pos + 7],
            ]);
            b.load(tmp_val, MemWidth::U64, cur, off);
            b.binop(tmp_cmp, BinOpKind::Eq, tmp_val, chunk);
            b.guard(tmp_cmp, on_fail);
            pos += 8;
        }
        while pos + 4 <= window_limit && (pos - window_start) <= 252 {
            let off = (pos - window_start) as u8;
            let chunk = u64::from(u32::from_le_bytes([
                expected[pos],
                expected[pos + 1],
                expected[pos + 2],
                expected[pos + 3],
            ]));
            b.load(tmp_val, MemWidth::U32, cur, off);
            b.binop(tmp_cmp, BinOpKind::Eq, tmp_val, chunk);
            b.guard(tmp_cmp, on_fail);
            pos += 4;
        }
        while pos < window_limit && (pos - window_start) <= 255 {
            let off = (pos - window_start) as u8;
            let chunk = u64::from(expected[pos]);
            b.load(tmp_val, MemWidth::U8, cur, off);
            b.binop(tmp_cmp, BinOpKind::Eq, tmp_val, chunk);
            b.guard(tmp_cmp, on_fail);
            pos += 1;
        }
        let advanced = (pos - window_start) as u64;
        if advanced > 0 {
            b.binop(cur, BinOpKind::Add, cur, advanced);
        }
    }
}

/// Emits a bounds-checked `le32` read at `cur` into `dst`, advancing `cur += 4`.
pub fn emit_read_u32(
    b: &mut IrBuilder,
    cur: VarId,
    end: VarId,
    dst: VarId,
    tmp: VarId,
    on_fail: ReturnCode,
) {
    b.binop(dst, BinOpKind::Add, cur, 4u64);
    b.binop(tmp, BinOpKind::Add, end, 1u64);
    b.binop(tmp, BinOpKind::LtU, dst, tmp);
    b.guard(tmp, on_fail);
    b.load(dst, MemWidth::U32, cur, 0);
    b.binop(cur, BinOpKind::Add, cur, 4u64);
}

/// Emits a bounds-checked `le16` read at `cur` into `dst` (low 16 bits via two `LOAD8`s
/// to avoid over-reading past `end`), advancing `cur += 2`.
pub fn emit_read_u16(
    b: &mut IrBuilder,
    cur: VarId,
    end: VarId,
    dst: VarId,
    tmp: VarId,
    on_fail: ReturnCode,
) {
    b.binop(dst, BinOpKind::Add, cur, 2u64);
    b.binop(tmp, BinOpKind::Add, end, 1u64);
    b.binop(tmp, BinOpKind::LtU, dst, tmp);
    b.guard(tmp, on_fail);
    b.load(dst, MemWidth::U8, cur, 0);
    b.load(tmp, MemWidth::U8, cur, 1);
    b.binop(tmp, BinOpKind::Shl, tmp, 8u64);
    b.binop(dst, BinOpKind::Or, dst, tmp);
    b.binop(cur, BinOpKind::Add, cur, 2u64);
}

/// Emits an iterative, zero-recursion `CheckIR::While` loop skipping one canonical
/// §4.3 `canon_type` at `cur` (using a `pending` slot counter, zero stack RAM).
///
/// Rejects malformed tags (`!= 0x00, 0x01`) or truncated inputs cleanly.
pub fn emit_skip_canon_type(
    b: &mut IrBuilder,
    cur: VarId,
    end: VarId,
    pending: VarId,
    tmp1: VarId,
    tmp2: VarId,
    on_fail: ReturnCode,
) {
    b.let_const(pending, 1);
    let mut body = IrBuilder::new();
    // Require cur < end
    body.binop(tmp1, BinOpKind::LtU, cur, end);
    body.guard(tmp1, on_fail);
    // tag = mem[cur]
    body.load(tmp1, MemWidth::U8, cur, 0);

    // If tag == 0 (TY_VAR): skip 3 bytes, pending -= 1
    let mut ty_var_br = IrBuilder::new();
    ty_var_br.binop(tmp2, BinOpKind::Add, cur, 3u64);
    ty_var_br.binop(tmp1, BinOpKind::Add, end, 1u64);
    ty_var_br.binop(tmp1, BinOpKind::LtU, tmp2, tmp1);
    ty_var_br.guard(tmp1, on_fail);
    ty_var_br.let_var(cur, tmp2);
    ty_var_br.binop(pending, BinOpKind::Sub, pending, 1u64);

    // Else: must be tag == 1 (TY_APP): skip 7 bytes, pending = pending - 1 + arity
    let mut ty_app_br = IrBuilder::new();
    ty_app_br.binop(tmp2, BinOpKind::Eq, tmp1, 1u64);
    ty_app_br.guard(tmp2, on_fail);
    ty_app_br.binop(tmp2, BinOpKind::Add, cur, 7u64);
    ty_app_br.binop(tmp1, BinOpKind::Add, end, 1u64);
    ty_app_br.binop(tmp1, BinOpKind::LtU, tmp2, tmp1);
    ty_app_br.guard(tmp1, on_fail);
    // Read u16 arity at cur + 5, cur + 6
    ty_app_br.load(tmp1, MemWidth::U8, cur, 5);
    ty_app_br.load(tmp2, MemWidth::U8, cur, 6);
    ty_app_br.binop(tmp2, BinOpKind::Shl, tmp2, 8u64);
    ty_app_br.binop(tmp1, BinOpKind::Or, tmp1, tmp2);
    // pending = pending - 1 + arity
    ty_app_br.binop(pending, BinOpKind::Sub, pending, 1u64);
    ty_app_br.binop(pending, BinOpKind::Add, pending, tmp1);
    ty_app_br.binop(cur, BinOpKind::Add, cur, 7u64);

    body.if_zero(tmp1, ty_var_br.build(), ty_app_br.build());
    b.while_nz(pending, LoopInvHol::named("skip_canon_type"), body.build());
}

/// Emits reusable `CheckIR` skipping the `sig` section (`tycs` and `consts`) of
/// an `encode_pkg` stream (§3.2), positioning `cur` directly at `le32(n_ctx)`.
#[allow(clippy::too_many_arguments)]
pub fn emit_skip_pkg_sig(
    b: &mut IrBuilder,
    cur: VarId,
    end: VarId,
    count: VarId,
    pending: VarId,
    tmp1: VarId,
    tmp2: VarId,
    on_fail: ReturnCode,
) {
    // 1. Skip n_tyc * 6 bytes
    emit_read_u32(b, cur, end, count, tmp1, on_fail);
    b.binop(tmp1, BinOpKind::Mul, count, 6u64);
    b.binop(cur, BinOpKind::Add, cur, tmp1);
    b.binop(tmp1, BinOpKind::Add, end, 1u64);
    b.binop(tmp1, BinOpKind::LtU, cur, tmp1);
    b.guard(tmp1, on_fail);

    // 2. Skip n_const entries: (le32 ext || le16 arity || canon_type)
    emit_read_u32(b, cur, end, count, tmp1, on_fail);
    let mut c_body = IrBuilder::new();
    c_body.binop(cur, BinOpKind::Add, cur, 6u64);
    c_body.binop(tmp1, BinOpKind::Add, end, 1u64);
    c_body.binop(tmp1, BinOpKind::LtU, cur, tmp1);
    c_body.guard(tmp1, on_fail);
    emit_skip_canon_type(&mut c_body, cur, end, pending, tmp1, tmp2, on_fail);
    c_body.binop(count, BinOpKind::Sub, count, 1u64);
    b.while_nz(count, LoopInvHol::named("skip_pkg_consts"), c_body.build());
}

/// Enforces **Lock 1 Rule 5.4** on a general `encode_pkg` stream positioned at
/// `le32(n_ctx)`: requires `n_ctx == expected_ctx.len()` and verifies every
/// `ctx[j]` byte-for-byte against `expected_ctx[j]`, leaving `cur` directly at
/// the start of `canon_term(claim)`.
pub fn emit_verify_ctx_exact(
    b: &mut IrBuilder,
    cur: VarId,
    end: VarId,
    expected_ctx: &[&[u8]],
    tmp1: VarId,
    tmp2: VarId,
    on_fail: ReturnCode,
) {
    emit_read_u32(b, cur, end, tmp1, tmp2, on_fail);
    b.binop(tmp2, BinOpKind::Eq, tmp1, Operand::Const(expected_ctx.len() as u64));
    b.guard(tmp2, on_fail);
    for canon_bytes in expected_ctx {
        emit_check_bytes_eq(b, cur, end, canon_bytes, tmp1, tmp2, on_fail);
    }
}
