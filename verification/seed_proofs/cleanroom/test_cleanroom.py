#!/usr/bin/env python3
"""
Comprehensive Clean-Room Test Suite for Stage 4 PR-52 Layer-0 Kernel (`holw_cleanroom.py`).

Covers:
  1. Independent pure-Python FIPS 180-4 (SHA-512) & FIPS 202 (SHA3-512) cross-checked
     against official NIST CAVP vectors, hashlib, sha512sum, and `openssl dgst -sha3-512`.
  2. Complete positive & negative 0x07 HOL-W conformance suite across all 14 ProofOps,
     every rule violation, (fvar_id, ty) identity, wire decoding, and LIFO rollback.
  3. Complete 23-opcode ChkISA VM suite + all 6 trap sub-codes + OOF + MOVZ/MOVK lanes
     + high-water memory zeroing (Rule 2.4).
  4. End-to-end register_checker + reflect_checker (.chk) positive & negative tests,
     including operational non-vacuity rejection of always-rejecting checkers.
  5. Hostile 16 MiB deep-nesting & billion-laughs DoS tests (<= 100 ms rejection).
  6. Simulated hash-collision injection across all 4 collision guards (ERR_HASH_COLLISION).
  7. Live CLI end-to-end tests (`replay --cas <dir>` and `has-thm --cas <dir> <256hex>`).
"""

from __future__ import annotations

import hashlib
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import unittest
from typing import Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import holw_cleanroom as cr

# ============================================================================
# Independent Pure-Python FIPS 180-4 (SHA-512) & FIPS 202 (SHA3-512)
# Implemented directly from the NIST standards (zero hashlib, zero tables for SHA3)
# ============================================================================

_SHA512_H0 = (
    0x6A09E667F3BCC908,
    0xBB67AE8584CAA73B,
    0x3C6EF372FE94F82B,
    0xA54FF53A5F1D36F1,
    0x510E527FADE682D1,
    0x9B05688C2B3E6C1F,
    0x1F83D9ABFB41BD6B,
    0x5BE0CD19137E2179,
)

_SHA512_K = (
    0x428A2F98D728AE22, 0x7137449123EF65CD, 0xB5C0FBCFEC4D3B2F, 0xE9B5DBA58189DBBC,
    0x3956C25BF348B538, 0x59F111F1B605D019, 0x923F82A4AF194F9B, 0xAB1C5ED5DA6D8118,
    0xD807AA98A3030242, 0x12835B0145706FBE, 0x243185BE4EE4B28C, 0x550C7DC3D5FFB4E2,
    0x72BE5D74F27B896F, 0x80DEB1FE3B1696B1, 0x9BDC06A725C71235, 0xC19BF174CF692694,
    0xE49B69C19EF14AD2, 0xEFBE4786384F25E3, 0x0FC19DC68B8CD5B5, 0x240CA1CC77AC9C65,
    0x2DE92C6F592B0275, 0x4A7484AA6EA6E483, 0x5CB0A9DCBD41FBD4, 0x76F988DA831153B5,
    0x983E5152EE66DFAB, 0xA831C66D2DB43210, 0xB00327C898FB213F, 0xBF597FC7BEEF0EE4,
    0xC6E00BF33DA88FC2, 0xD5A79147930AA725, 0x06CA6351E003826F, 0x142929670A0E6E70,
    0x27B70A8546D22FFC, 0x2E1B21385C26C926, 0x4D2C6DFC5AC42AED, 0x53380D139D95B3DF,
    0x650A73548BAF63DE, 0x766A0ABB3C77B2A8, 0x81C2C92E47EDAEE6, 0x92722C851482353B,
    0xA2BFE8A14CF10364, 0xA81A664BBC423001, 0xC24B8B70D0F89791, 0xC76C51A30654BE30,
    0xD192E819D6EF5218, 0xD69906245565A910, 0xF40E35855771202A, 0x106AA07032BBD1B8,
    0x19A4C116B8D2D0C8, 0x1E376C085141AB53, 0x2748774CDF8EEB99, 0x34B0BCB5E19B48A8,
    0x391C0CB3C5C95A63, 0x4ED8AA4AE3418ACB, 0x5B9CCA4F7763E373, 0x682E6FF3D6B2B8A3,
    0x748F82EE5DEFB2FC, 0x78A5636F43172F60, 0x84C87814A1F0AB72, 0x8CC702081A6439EC,
    0x90BEFFFA23631E28, 0xA4506CEBDE82BDE9, 0xBEF9A3F7B2C67915, 0xC67178F2E372532B,
    0xCA273ECEEA26619C, 0xD186B8C721C0C207, 0xEADA7DD6CDE0EB1E, 0xF57D4F7FEE6ED178,
    0x06F067AA72176FBA, 0x0A637DC5A2C898A6, 0x113F9804BEF90DAE, 0x1B710B35131C471B,
    0x28DB77F523047D84, 0x32CAAB7B40C72493, 0x3C9EBE0A15C9BEBC, 0x431D67C49C100D4C,
    0x4CC5D4BECB3E42B6, 0x597F299CFC657E2A, 0x5FCB6FAB3AD6FAEC, 0x6C44198C4A475817,
)

_M64 = 0xFFFFFFFFFFFFFFFF


def _rotr64(x: int, n: int) -> int:
    return ((x >> n) | (x << (64 - n))) & _M64


def _rotl64(x: int, n: int) -> int:
    n &= 63
    return x if n == 0 else (((x << n) | (x >> (64 - n))) & _M64)


def pure_sha512(data: bytes) -> bytes:
    """Pure-Python FIPS 180-4 SHA-512 matching §4.2."""
    nb = len(data)
    msg = bytearray(data)
    msg.append(0x80)
    while (len(msg) % 128) != 112:
        msg.append(0)
    hi = nb >> 61
    lo = (nb << 3) & _M64
    msg.extend(struct.pack(">QQ", hi, lo))

    h0, h1, h2, h3, h4, h5, h6, h7 = _SHA512_H0
    for blk in range(0, len(msg), 128):
        w = list(struct.unpack_from(">16Q", msg, blk))
        for t in range(16, 80):
            s0 = _rotr64(w[t - 15], 1) ^ _rotr64(w[t - 15], 8) ^ (w[t - 15] >> 7)
            s1 = _rotr64(w[t - 2], 19) ^ _rotr64(w[t - 2], 61) ^ (w[t - 2] >> 6)
            w.append((w[t - 16] + s0 + w[t - 7] + s1) & _M64)
        a, b, c, d, e, f, g, h = h0, h1, h2, h3, h4, h5, h6, h7
        for t in range(80):
            S1 = _rotr64(e, 14) ^ _rotr64(e, 18) ^ _rotr64(e, 41)
            ch = (e & f) ^ ((~e & _M64) & g)
            t1 = (h + S1 + ch + _SHA512_K[t] + w[t]) & _M64
            S0 = _rotr64(a, 28) ^ _rotr64(a, 34) ^ _rotr64(a, 39)
            maj = (a & b) ^ (a & c) ^ (b & c)
            t2 = (S0 + maj) & _M64
            h, g, f, e = g, f, e, (d + t1) & _M64
            d, c, b, a = c, b, a, (t1 + t2) & _M64
        h0 = (h0 + a) & _M64
        h1 = (h1 + b) & _M64
        h2 = (h2 + c) & _M64
        h3 = (h3 + d) & _M64
        h4 = (h4 + e) & _M64
        h5 = (h5 + f) & _M64
        h6 = (h6 + g) & _M64
        h7 = (h7 + h) & _M64
    return struct.pack(">8Q", h0, h1, h2, h3, h4, h5, h6, h7)


def _keccak_f1600(lanes: List[int]) -> None:
    """Zero-table FIPS 202 Keccak-f[1600] with LFSR rc(t), ρ recurrence, and π formula (§4.2)."""
    lfsr = 0x01
    for _ in range(24):
        # θ
        c = [
            lanes[x] ^ lanes[x + 5] ^ lanes[x + 10] ^ lanes[x + 15] ^ lanes[x + 20]
            for x in range(5)
        ]
        d = [c[(x - 1) % 5] ^ _rotl64(c[(x + 1) % 5], 1) for x in range(5)]
        for y in range(5):
            for x in range(5):
                lanes[x + 5 * y] ^= d[x]
        # ρ and π (recurrence (t+1)(t+2)/2 and (x,y) -> (y, 2x+3y mod 5))
        x, y = 1, 0
        cur = lanes[x + 5 * y]
        for t in range(24):
            r = ((t + 1) * (t + 2) // 2) % 64
            nx, ny = y, (2 * x + 3 * y) % 5
            nxt = lanes[nx + 5 * ny]
            lanes[nx + 5 * ny] = _rotl64(cur, r)
            cur = nxt
            x, y = nx, ny
        # χ
        for y in range(5):
            row = [lanes[x + 5 * y] for x in range(5)]
            for x in range(5):
                lanes[x + 5 * y] = row[x] ^ ((~row[(x + 1) % 5] & _M64) & row[(x + 2) % 5])
        # ι (FIPS 202 Algorithm 5 LFSR)
        rc = 0
        for j in range(7):
            bit = lfsr & 1
            if bit:
                rc |= 1 << ((1 << j) - 1)
            hi = lfsr & 0x80
            lfsr = (lfsr << 1) & 0xFF
            if hi:
                lfsr ^= 0x71
        lanes[0] ^= rc


def pure_sha3_512(data: bytes) -> bytes:
    """Pure-Python FIPS 202 SHA3-512 (rate=72, domain pad 0x06..0x80) matching §4.2."""
    rate = 72
    state = bytearray(200)
    pos = 0
    for b in data:
        state[pos] ^= b
        pos += 1
        if pos == rate:
            lanes = list(struct.unpack("<25Q", state))
            _keccak_f1600(lanes)
            state[:] = struct.pack("<25Q", *lanes)
            pos = 0
    state[pos] ^= 0x06
    state[rate - 1] ^= 0x80
    lanes = list(struct.unpack("<25Q", state))
    _keccak_f1600(lanes)
    state[:] = struct.pack("<25Q", *lanes)
    return bytes(state[:64])


# ============================================================================
# Standalone Wire Encoders for Tests (.holb, .reg, .chk, ChkISA)
# ============================================================================


def enc_instr(op: int, dst: int = 0, a: int = 0, b: int = 0) -> bytes:
    return bytes((op & 0xFF, dst & 0xFF, a & 0xFF, b & 0xFF))


def enc_const(reg: int, imm16: int, lane: int = 0, keep: int = 0) -> bytes:
    dst = (reg & 15) | ((lane & 3) << 4) | ((keep & 1) << 6)
    return enc_instr(cr.VM_OP_CONST, dst, imm16 & 0xFF, (imm16 >> 8) & 0xFF)


def enc_const64(reg: int, val: int) -> bytes:
    out = bytearray()
    out.extend(enc_const(reg, val & 0xFFFF, lane=0, keep=0))
    for lane in (1, 2, 3):
        part = (val >> (16 * lane)) & 0xFFFF
        if part:
            out.extend(enc_const(reg, part, lane=lane, keep=1))
    return bytes(out)


def enc_jz(reg: int, target: int) -> bytes:
    return enc_instr(cr.VM_OP_JZ, reg, target & 0xFF, (target >> 8) & 0xFF)


def enc_jmp(target: int, dst: int = 0) -> bytes:
    return enc_instr(cr.VM_OP_JMP, dst, target & 0xFF, (target >> 8) & 0xFF)


def enc_halt(code: int, a: int = 0, b: int = 0) -> bytes:
    return enc_instr(cr.VM_OP_HALT, code, a, b)


class StreamBuilder:
    """Builds exact §4.4 interleaved record streams for .holb, .chk, and .reg blobs."""

    def __init__(self) -> None:
        self.records: List[bytes] = []
        self.n_types = 0
        self.n_terms = 0
        self.n_steps = 0
        self._ty_cache: Dict[tuple, int] = {}
        self._tm_cache: Dict[tuple, int] = {}

    def ty_var(self, var_id: int, dedup: bool = True) -> int:
        key = (cr.TY_VAR, var_id)
        if dedup and key in self._ty_cache:
            return self._ty_cache[key]
        idx = self.n_types
        self.n_types += 1
        self.records.append(struct.pack("<BH", cr.TY_VAR, var_id))
        if dedup:
            self._ty_cache[key] = idx
        return idx

    def ty_app(self, ctor_ext: int, args: Sequence[int] = (), dedup: bool = True) -> int:
        args_t = tuple(args)
        key = (cr.TY_APP, ctor_ext, args_t)
        if dedup and key in self._ty_cache:
            return self._ty_cache[key]
        idx = self.n_types
        self.n_types += 1
        rec = bytearray(struct.pack("<BIH", cr.TY_APP, ctor_ext, len(args_t)))
        for a in args_t:
            rec.extend(struct.pack("<I", a))
        self.records.append(bytes(rec))
        if dedup:
            self._ty_cache[key] = idx
        return idx

    def ty_bool(self) -> int:
        return self.ty_app(cr.TY_BOOL, ())

    def ty_ind(self) -> int:
        return self.ty_app(cr.TY_IND, ())

    def ty_fun(self, dom: int, rng: int) -> int:
        return self.ty_app(cr.TY_FUN, (dom, rng))

    def bvar(self, bidx: int, ty: int, dedup: bool = True) -> int:
        key = (cr.TM_BVAR, bidx, ty)
        if dedup and key in self._tm_cache:
            return self._tm_cache[key]
        idx = self.n_terms
        self.n_terms += 1
        self.records.append(struct.pack("<BII", cr.TM_BVAR, bidx, ty))
        if dedup:
            self._tm_cache[key] = idx
        return idx

    def fvar(self, fid: int, ty: int, dedup: bool = True) -> int:
        key = (cr.TM_FVAR, fid, ty)
        if dedup and key in self._tm_cache:
            return self._tm_cache[key]
        idx = self.n_terms
        self.n_terms += 1
        self.records.append(struct.pack("<BII", cr.TM_FVAR, fid, ty))
        if dedup:
            self._tm_cache[key] = idx
        return idx

    def const(self, const_ext: int, ty_args: Sequence[int] = (), dedup: bool = True) -> int:
        args_t = tuple(ty_args)
        key = (cr.TM_CONST, const_ext, args_t)
        if dedup and key in self._tm_cache:
            return self._tm_cache[key]
        idx = self.n_terms
        self.n_terms += 1
        rec = bytearray(struct.pack("<BIH", cr.TM_CONST, const_ext, len(args_t)))
        for a in args_t:
            rec.extend(struct.pack("<I", a))
        self.records.append(bytes(rec))
        if dedup:
            self._tm_cache[key] = idx
        return idx

    def app(self, fn: int, arg: int, dedup: bool = True) -> int:
        key = (cr.TM_APP, fn, arg)
        if dedup and key in self._tm_cache:
            return self._tm_cache[key]
        idx = self.n_terms
        self.n_terms += 1
        self.records.append(struct.pack("<BII", cr.TM_APP, fn, arg))
        if dedup:
            self._tm_cache[key] = idx
        return idx

    def abs(self, dom: int, body: int, dedup: bool = True) -> int:
        key = (cr.TM_ABS, dom, body)
        if dedup and key in self._tm_cache:
            return self._tm_cache[key]
        idx = self.n_terms
        self.n_terms += 1
        self.records.append(struct.pack("<BII", cr.TM_ABS, dom, body))
        if dedup:
            self._tm_cache[key] = idx
        return idx

    def eq(self, ty: int, lhs: int, rhs: int) -> int:
        return self.app(self.app(self.const(cr.CONST_EQ, (ty,)), lhs), rhs)

    def tm_true(self) -> int:
        tb = self.ty_bool()
        id_b = self.abs(tb, self.bvar(0, tb))
        return self.eq(self.ty_fun(tb, tb), id_b, id_b)

    def tm_and(self, p: int, q: int) -> int:
        tb = self.ty_bool()
        bbb = self.ty_fun(tb, self.ty_fun(tb, tb))
        f0 = self.bvar(0, bbb)
        t_tm = self.tm_true()
        lhs = self.abs(bbb, self.app(self.app(f0, p), q))
        rhs = self.abs(bbb, self.app(self.app(f0, t_tm), t_tm))
        return self.eq(self.ty_fun(bbb, tb), lhs, rhs)

    def tm_imp(self, p: int, q: int) -> int:
        return self.eq(self.ty_bool(), self.tm_and(p, q), p)

    # ProofOps 0..13
    def _op(self, op: int, payload: bytes) -> int:
        idx = self.n_steps
        self.n_steps += 1
        self.records.append(bytes((0x20 + op,)) + payload)
        return idx

    def op_refl(self, t: int) -> int:
        return self._op(cr.OP_REFL, struct.pack("<I", t))

    def op_trans(self, s1: int, s2: int) -> int:
        return self._op(cr.OP_TRANS, struct.pack("<II", s1, s2))

    def op_mk_comb(self, s1: int, s2: int) -> int:
        return self._op(cr.OP_MK_COMB, struct.pack("<II", s1, s2))

    def op_abs(self, fid: int, ty: int, s: int) -> int:
        return self._op(cr.OP_ABS, struct.pack("<III", fid, ty, s))

    def op_beta(self, abs_t: int, arg: int) -> int:
        return self._op(cr.OP_BETA, struct.pack("<II", abs_t, arg))

    def op_assume(self, p: int) -> int:
        return self._op(cr.OP_ASSUME, struct.pack("<I", p))

    def op_eq_mp(self, s_eq: int, s_p: int) -> int:
        return self._op(cr.OP_EQ_MP, struct.pack("<II", s_eq, s_p))

    def op_deduct_antisym(self, s1: int, s2: int) -> int:
        return self._op(cr.OP_DEDUCT_ANTISYM, struct.pack("<II", s1, s2))

    def op_inst_type(self, pairs: Sequence[Tuple[int, int]], s: int) -> int:
        buf = bytearray(struct.pack("<I", len(pairs)))
        for var, ty in pairs:
            buf.extend(struct.pack("<HI", var, ty))
        buf.extend(struct.pack("<I", s))
        return self._op(cr.OP_INST_TYPE, bytes(buf))

    def op_inst_term(self, triples: Sequence[Tuple[int, int, int]], s: int) -> int:
        buf = bytearray(struct.pack("<I", len(triples)))
        for fid, ty, tm in triples:
            buf.extend(struct.pack("<III", fid, ty, tm))
        buf.extend(struct.pack("<I", s))
        return self._op(cr.OP_INST_TERM, bytes(buf))

    def op_def_const(self, ext_id: int, arity: int, rhs: int) -> int:
        return self._op(cr.OP_DEF_CONST, struct.pack("<IHI", ext_id, arity, rhs))

    def op_def_type(self, ty_ext: int, arity: int, abs_ext: int, rep_ext: int, s_wit: int) -> int:
        return self._op(cr.OP_DEF_TYPE, struct.pack("<IHIII", ty_ext, arity, abs_ext, rep_ext, s_wit))

    def op_axiom(self, k: int) -> int:
        return self._op(cr.OP_AXIOM, struct.pack("<B", k))

    def op_ref_thm(self, digest: bytes) -> int:
        assert len(digest) == 128
        return self._op(cr.OP_REF_THM, digest)

    # Derived proof helpers in pure 0x07 HOL-W
    def prove_true(self) -> int:
        tb = self.ty_bool()
        id_b = self.abs(tb, self.bvar(0, tb))
        return self.op_refl(id_b)

    def prove_sym(self, ty: int, a: int, s_ab: int) -> int:
        """From Γ ⊢ a = b (at type ty), prove Γ ⊢ b = a."""
        s_eq = self.op_refl(self.const(cr.CONST_EQ, (ty,)))
        s_lhs = self.op_mk_comb(s_eq, s_ab)
        s_both = self.op_mk_comb(s_lhs, self.op_refl(a))
        return self.op_eq_mp(s_both, self.op_refl(a))

    def prove_imp_true(self, a: int) -> int:
        """Prove ⊢ imp(a, T) = (and(a, T) = a) for any closed bool term a."""
        tb = self.ty_bool()
        bbb = self.ty_fun(tb, self.ty_fun(tb, tb))
        t_tm = self.tm_true()
        s_t = self.prove_true()
        and_a_t = self.tm_and(a, t_tm)

        # Direction 1: {and(a, T)} ⊢ a
        s_ass_and = self.op_assume(and_a_t)
        fst = self.abs(tb, self.abs(tb, self.bvar(1, tb)))
        s_app_fst = self.op_mk_comb(s_ass_and, self.op_refl(fst))

        # (λf. f a T) fst = fst a T = (λy. a) T = a
        f0 = self.bvar(0, bbb)
        lam_l = self.abs(bbb, self.app(self.app(f0, a), t_tm))
        lam_r = self.abs(bbb, self.app(self.app(f0, t_tm), t_tm))
        s_b1 = self.op_beta(lam_l, fst)
        s_b2 = self.op_mk_comb(self.op_beta(fst, a), self.op_refl(t_tm))
        s_b3 = self.op_beta(self.abs(tb, a), t_tm)
        s_lhs_a = self.op_trans(self.op_trans(s_b1, s_b2), s_b3)  # (lam_l fst) = a

        # (λf. f T T) fst = T
        s_r1 = self.op_beta(lam_r, fst)
        s_r2 = self.op_mk_comb(self.op_beta(fst, t_tm), self.op_refl(t_tm))
        s_r3 = self.op_beta(self.abs(tb, t_tm), t_tm)
        s_rhs_t = self.op_trans(self.op_trans(s_r1, s_r2), s_r3)  # (lam_r fst) = T

        s_lam_r_eq_a = self.op_trans(self.prove_sym(tb, self.app(lam_l, fst), s_app_fst), s_lhs_a)
        s_t_eq_a = self.op_trans(self.prove_sym(tb, self.app(lam_r, fst), s_rhs_t), s_lam_r_eq_a)
        s_dir1 = self.op_eq_mp(s_t_eq_a, s_t)  # {and(a, T)} ⊢ a

        # Direction 2: {a} ⊢ and(a, T)
        s_ass_a = self.op_assume(a)
        s_a_eq_t = self.op_deduct_antisym(s_ass_a, s_t)  # {a} ⊢ a = T
        fv_f = self.fvar(999999, bbb)
        s_f_eq = self.op_mk_comb(self.op_mk_comb(self.op_refl(fv_f), s_a_eq_t), self.op_refl(t_tm))
        s_dir2 = self.op_abs(999999, bbb, s_f_eq)  # {a} ⊢ and(a, T)

        return self.op_deduct_antisym(s_dir2, s_dir1)  # ⊢ and(a, T) = a

    def prove_imp_of_thm(self, a: int, b: int, s_b: int) -> int:
        """From ⊢ b (empty hyps), prove ⊢ imp(a, b)."""
        tb = self.ty_bool()
        bbb = self.ty_fun(tb, self.ty_fun(tb, tb))
        t_tm = self.tm_true()
        s_t = self.prove_true()
        s_b_eq_t = self.op_deduct_antisym(s_b, s_t)  # ⊢ b = T
        s_t_eq_b = self.prove_sym(tb, b, s_b_eq_t)  # ⊢ T = b
        fv_f = self.fvar(999998, bbb)
        s_f_eq = self.op_mk_comb(self.op_refl(self.app(fv_f, a)), s_t_eq_b)
        s_lam_eq = self.op_abs(999998, bbb, s_f_eq)  # ⊢ (λf. f a T) = (λf. f a b)
        lam_at = self.abs(bbb, self.app(self.app(self.bvar(0, bbb), a), t_tm))
        lam_tt = self.abs(bbb, self.app(self.app(self.bvar(0, bbb), t_tm), t_tm))
        eq_bbb = self.const(cr.CONST_EQ, (self.ty_fun(bbb, tb),))
        s_and_eq = self.op_mk_comb(self.op_mk_comb(self.op_refl(eq_bbb), s_lam_eq), self.op_refl(lam_tt))
        s_imp_t = self.prove_imp_true(a)  # ⊢ and(a, T) = a
        s_imp_b = self.op_trans(
            self.prove_sym(tb, self.tm_and(a, t_tm), s_and_eq),
            s_imp_t,
        )  # ⊢ and(a, b) = a == imp(a, b)
        return s_imp_b

    def prove_forall_intro(self, fid: int, tau: int, s_body: int) -> int:
        """From ⊢ body (empty hyps), prove ⊢ ∀(fid:tau). body."""
        s_t = self.prove_true()
        s_eq_t = self.op_deduct_antisym(s_body, s_t)  # ⊢ body = T
        return self.op_abs(fid, tau, s_eq_t)

    def encode_stream(self) -> bytes:
        out = bytearray(struct.pack("<I", len(self.records)))
        for rec in self.records:
            out.extend(rec)
        return bytes(out)

    def build_holb(self) -> bytes:
        hdr = struct.pack("<4sBBH", cr.MAGIC_HOLB, cr.WIRE_VERSION, cr.WIRE_DIGEST_ALG, 0)
        return hdr + self.encode_stream()

    def build_chk(self, checker_hash: bytes, fuel: int, used: Sequence[bytes], claim_idx: int, cert: bytes) -> bytes:
        assert len(checker_hash) == 128
        out = bytearray(struct.pack("<4sBBH", cr.MAGIC_CHK, cr.WIRE_VERSION, cr.WIRE_DIGEST_ALG, 0))
        out.extend(checker_hash)
        out.extend(struct.pack("<QI", fuel, len(used)))
        for u in used:
            assert len(u) == 128
            out.extend(u)
        out.extend(self.encode_stream())
        out.extend(struct.pack("<II", claim_idx, len(cert)))
        out.extend(cert)
        return bytes(out)

    def build_reg(
        self,
        code: bytes,
        sound_thm: bytes,
        w_fuel: int,
        w_used: Sequence[bytes],
        w_claim_idx: int,
        w_cert: bytes,
    ) -> bytes:
        assert len(code) % 4 == 0 and len(sound_thm) == 128
        n_instrs = len(code) // 4
        out = bytearray(struct.pack("<4sBBH", cr.MAGIC_REG, cr.WIRE_VERSION, cr.WIRE_DIGEST_ALG, 0))
        out.extend(struct.pack("<I", n_instrs))
        out.extend(code)
        out.extend(sound_thm)
        out.extend(struct.pack("<QI", w_fuel, len(w_used)))
        for u in w_used:
            assert len(u) == 128
            out.extend(u)
        out.extend(self.encode_stream())
        out.extend(struct.pack("<II", w_claim_idx, len(w_cert)))
        out.extend(w_cert)
        return bytes(out)


def build_reflection_env_holbs() -> Tuple[List[bytes], Dict[str, int]]:
    """
    Build valid pure 0x07 .holb blobs defining all 26 §3.5 reflection root constants
    (backed by genuine conservative DEF_TYPE types + DEF_CONST definitions).
    """
    holbs: List[bytes] = []
    # Define 7 conservative types via DEF_TYPE (subtypes of bool with predicate λx:bool. T)
    type_specs = [
        ("Bytes", 0x3016_0001, 0x3016_1001, 0x3016_2001),
        ("Prog", 0x3011_0100, 0x3011_1100, 0x3011_2100),
        ("Bv64", 0x3013_0001, 0x3013_1001, 0x3013_2001),
        ("VmRes", 0x3011_0101, 0x3011_1101, 0x3011_2101),
        ("Nat", 0x3016_0002, 0x3016_1002, 0x3016_2002),
        ("Word32", 0x3016_0003, 0x3016_1003, 0x3016_2003),
        ("Nib", 0x3016_0004, 0x3016_1004, 0x3016_2004),
    ]
    ids: Dict[str, int] = {}

    # 1. Define the 7 types + default inhabitant constants in one clean .holb
    sb = StreamBuilder()
    tb = sb.ty_bool()
    t_tm = sb.tm_true()
    s_t = sb.prove_true()
    pred_true = sb.abs(tb, t_tm)  # λx:bool. T
    s_beta = sb.op_beta(pred_true, t_tm)  # ⊢ (λx. T) T = T
    s_sym = sb.prove_sym(tb, sb.app(pred_true, t_tm), s_beta)  # ⊢ T = (λx. T) T
    s_wit = sb.op_eq_mp(s_sym, s_t)  # ⊢ (λx. T) T

    for name, ty_ext, abs_ext, rep_ext in type_specs:
        ids[name] = ty_ext
        ids[f"abs_{name}"] = abs_ext
        ids[f"rep_{name}"] = rep_ext
        sb.op_def_type(ty_ext, 0, abs_ext, rep_ext, s_wit)

    # Helper default inhabitants via abs(T)
    def mk_inhab(name: str) -> int:
        return sb.app(sb.const(ids[f"abs_{name}"]), t_tm)

    ty_bytes = sb.ty_app(ids["Bytes"])
    ty_prog = sb.ty_app(ids["Prog"])
    ty_bv64 = sb.ty_app(ids["Bv64"])
    ty_vmres = sb.ty_app(ids["VmRes"])
    ty_nat = sb.ty_app(ids["Nat"])
    ty_w32 = sb.ty_app(ids["Word32"])
    ty_nib = sb.ty_app(ids["Nib"])

    # Define all 26 §3.5 root constants (arity 0)
    # C_PROV_HOLW : Bytes -> bool := λp:Bytes. T (for clean zero-axiom soundness proof in unit tests)
    sb.op_def_const(cr.C_PROV_HOLW, 0, sb.abs(ty_bytes, t_tm))
    # C_VM_ACCEPT : VmRes := abs_VmRes(T)
    sb.op_def_const(cr.C_VM_ACCEPT, 0, mk_inhab("VmRes"))
    # C_VM_RUN_SPEC : Prog -> Bytes -> Bv64 -> VmRes
    sb.op_def_const(
        cr.C_VM_RUN_SPEC,
        0,
        sb.abs(ty_prog, sb.abs(ty_bytes, sb.abs(ty_bv64, sb.const(cr.C_VM_ACCEPT)))),
    )
    # C_PACK_ENV : Bytes -> Bytes -> Bytes -> Bytes := λh p c. h
    sb.op_def_const(
        cr.C_PACK_ENV,
        0,
        sb.abs(ty_bytes, sb.abs(ty_bytes, sb.abs(ty_bytes, sb.bvar(2, ty_bytes)))),
    )
    # C_N128 : Nat := abs_Nat(T)
    sb.op_def_const(cr.C_N128, 0, mk_inhab("Nat"))
    # C_BYTES_LEN : Bytes -> Nat := λb:Bytes. C_N128
    sb.op_def_const(cr.C_BYTES_LEN, 0, sb.abs(ty_bytes, sb.const(cr.C_N128)))
    # C_PROG_LEAF : Word32 -> Prog
    sb.op_def_const(cr.C_PROG_LEAF, 0, sb.abs(ty_w32, mk_inhab("Prog")))
    # C_PROG_NODE : Prog -> Prog -> Prog := λl r. l
    sb.op_def_const(cr.C_PROG_NODE, 0, sb.abs(ty_prog, sb.abs(ty_prog, sb.bvar(1, ty_prog))))
    # C_W32 : Nib^8 -> Word32
    w32_body = mk_inhab("Word32")
    for _ in range(8):
        w32_body = sb.abs(ty_nib, w32_body)
    sb.op_def_const(cr.C_W32, 0, w32_body)
    # C_NIB_0..15 : Nib
    for k in range(16):
        sb.op_def_const(cr.C_NIB_BASE + k, 0, mk_inhab("Nib"))

    holbs.append(sb.build_holb())
    return holbs, ids


def build_soundness_proof_holb(
    code: bytes,
    ids: Dict[str, int],
    prov_def_digest: bytes,
) -> bytes:
    """
    Build a genuine pure 0x07 .holb proof of exact S_expected for `code`
    (against the test reflection environment where C_PROV_HOLW := λp. T).
    """
    assert len(code) % 4 == 0 and len(code) >= 4
    n_instrs = len(code) // 4
    sb = StreamBuilder()
    tb = sb.ty_bool()
    ty_bytes = sb.ty_app(ids["Bytes"])
    ty_bv64 = sb.ty_app(ids["Bv64"])
    ty_nat = sb.ty_app(ids["Nat"])
    ty_vmres = sb.ty_app(ids["VmRes"])

    # Build exact ProgTree P matching §3.7
    c_w32 = sb.const(cr.C_W32)
    c_leaf = sb.const(cr.C_PROG_LEAF)
    c_node = sb.const(cr.C_PROG_NODE)
    nibs = [sb.const(cr.C_NIB_BASE + k) for k in range(16)]
    level: List[int] = []
    for i in range(n_instrs):
        w = struct.unpack_from("<I", code, i * 4)[0]
        wt = c_w32
        for j in range(8):
            wt = sb.app(wt, nibs[(w >> (4 * j)) & 0xF])
        level.append(sb.app(c_leaf, wt))
    while len(level) > 1:
        nxt: List[int] = []
        i = 0
        while i + 1 < len(level):
            nxt.append(sb.app(sb.app(c_node, level[i]), level[i + 1]))
            i += 2
        if i < len(level):
            nxt.append(level[i])
        level = nxt
    prog_tm = level[0]

    h = sb.fvar(0, ty_bytes)
    p = sb.fvar(1, ty_bytes)
    c = sb.fvar(2, ty_bytes)
    f = sb.fvar(3, ty_bv64)

    a1 = sb.eq(ty_nat, sb.app(sb.const(cr.C_BYTES_LEN), h), sb.const(cr.C_N128))
    env = sb.app(sb.app(sb.app(sb.const(cr.C_PACK_ENV), h), p), c)
    vm_call = sb.app(sb.app(sb.app(sb.const(cr.C_VM_RUN_SPEC), prog_tm), env), f)
    a2 = sb.eq(ty_vmres, vm_call, sb.const(cr.C_VM_ACCEPT))
    a3 = sb.app(sb.const(cr.C_PROV_HOLW), p)

    # Prove ⊢ C_PROV_HOLW p from REF_THM(C_PROV_HOLW = λx. T)
    s_def = sb.op_ref_thm(prov_def_digest)
    s_app = sb.op_mk_comb(s_def, sb.op_refl(p))  # ⊢ C_PROV_HOLW p = (λx. T) p
    lam_t = sb.abs(ty_bytes, sb.tm_true())
    s_beta = sb.op_beta(lam_t, p)  # ⊢ (λx. T) p = T
    s_a3_eq_t = sb.op_trans(s_app, s_beta)  # ⊢ C_PROV_HOLW p = T
    s_a3 = sb.op_eq_mp(sb.prove_sym(tb, a3, s_a3_eq_t), sb.prove_true())  # ⊢ C_PROV_HOLW p

    # Prove ⊢ imp(A2, A3), then ⊢ imp(A1, imp(A2, A3))
    s_imp2 = sb.prove_imp_of_thm(a2, a3, s_a3)
    imp2_tm = sb.tm_imp(a2, a3)
    s_imp1 = sb.prove_imp_of_thm(a1, imp2_tm, s_imp2)

    # 4 forall intros: f, c, p, h
    s = sb.prove_forall_intro(3, ty_bv64, s_imp1)
    s = sb.prove_forall_intro(2, ty_bytes, s)
    s = sb.prove_forall_intro(1, ty_bytes, s)
    sb.prove_forall_intro(0, ty_bytes, s)
    return sb.build_holb()


# ============================================================================
# 1. FIPS 180-4 & FIPS 202 Test Vectors + Pure-Python & System Cross-Checks
# ============================================================================


class TestDualDigests(unittest.TestCase):
    # Official NIST FIPS 180-4 SHA-512 CAVP test vectors
    NIST_SHA512 = [
        (
            b"",
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
            "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e",
        ),
        (
            b"abc",
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
            "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
            b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
            "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909",
        ),
    ]

    # Official NIST FIPS 202 SHA3-512 CAVP test vectors
    NIST_SHA3_512 = [
        (
            b"",
            "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
            "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26",
        ),
        (
            b"abc",
            "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e"
            "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
            b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            "afebb2ef542e6579c50cad06d2e578f9f8dd6881d7dc824d26360feebf18a4fa"
            "73e3261122948efcfd492e74e82e2189ed0fb440d187f382270cb455f21dd185",
        ),
    ]

    NIST_MILLION_A_SHA512 = (
        "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb"
        "de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"
    )
    NIST_MILLION_A_SHA3_512 = (
        "3c3a876da14034ab60627c077bb98f7e120a2a5370212dffb3385a18d4f38859"
        "ed311d0a9d5141ce9cc5c66ee689b266a8aa18ace8282a0e0db596c90b0a7b87"
    )

    def test_nist_vectors_and_pure_python_cross_check(self) -> None:
        for msg, exp in self.NIST_SHA512:
            self.assertEqual(pure_sha512(msg).hex(), exp)
            self.assertEqual(hashlib.sha512(msg).hexdigest(), exp)

        for msg, exp in self.NIST_SHA3_512:
            self.assertEqual(pure_sha3_512(msg).hex(), exp)
            self.assertEqual(hashlib.sha3_512(msg).hexdigest(), exp)

        # Boundary lengths: SHA-512 (111, 112, 127, 128, 129) & SHA3-512 (71 -> 0x86, 72, 143, 144)
        for length in (0, 1, 70, 71, 72, 73, 111, 112, 113, 127, 128, 129, 143, 144, 145, 255, 256):
            msg = bytes((i * 37 + 11) & 0xFF for i in range(length))
            self.assertEqual(pure_sha512(msg), hashlib.sha512(msg).digest(), f"sha512 len={length}")
            self.assertEqual(pure_sha3_512(msg), hashlib.sha3_512(msg).digest(), f"sha3_512 len={length}")

        # 1,000,000 x 'a' official NIST vector
        million_a = b"a" * 1_000_000
        self.assertEqual(hashlib.sha512(million_a).hexdigest(), self.NIST_MILLION_A_SHA512)
        self.assertEqual(hashlib.sha3_512(million_a).hexdigest(), self.NIST_MILLION_A_SHA3_512)

    def test_domain_tags_and_streaming_hv2(self) -> None:
        expected_tags = [
            (cr.TAG_THM, 13),
            (cr.TAG_PROG, 14),
            (cr.TAG_HOLB, 14),
            (cr.TAG_CHK, 13),
            (cr.TAG_REG, 13),
            (cr.TAG_DEFGRAPH, 18),
            (cr.TAG_LEDGER, 16),
        ]
        for tag, exp_len in expected_tags:
            self.assertEqual(len(tag), exp_len)
            self.assertEqual(tag[-1], 0)
            payload = b"cleanroom-v2-domain-payload-" + tag
            got = cr.hv2(tag, payload)
            self.assertEqual(len(got), 128)
            self.assertEqual(got, pure_sha512(tag + payload) + pure_sha3_512(tag + payload))
            # Streaming chunked equality
            h = cr.HashV2(tag)
            h.update(payload[:7])
            h.update(payload[7:19])
            h.update(payload[19:])
            self.assertEqual(h.digest(), got)

    def test_system_sha512sum_and_openssl_sha3_512(self) -> None:
        self.assertIsNotNone(shutil.which("sha512sum"), "sha512sum must be installed")
        self.assertIsNotNone(shutil.which("openssl"), "openssl must be installed")

        samples = [
            b"",
            b"abc",
            b"WRELA-V2-THM\x00\x10\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00",
            bytes((i * 13 + 5) & 0xFF for i in range(71)),
            bytes((i * 17 + 3) & 0xFF for i in range(128)),
            b"a" * 1_000_000,
        ]
        for msg in samples:
            p512 = subprocess.run(["sha512sum"], input=msg, capture_output=True, check=True)
            sys_sha512 = p512.stdout.decode("ascii").split()[0]
            self.assertEqual(hashlib.sha512(msg).hexdigest(), sys_sha512)
            if len(msg) <= 256:
                self.assertEqual(pure_sha512(msg).hex(), sys_sha512)

            p3 = subprocess.run(
                ["openssl", "dgst", "-sha3-512", "-r"],
                input=msg,
                capture_output=True,
                check=True,
            )
            sys_sha3 = p3.stdout.decode("ascii").split()[0]
            self.assertEqual(hashlib.sha3_512(msg).hexdigest(), sys_sha3)
            if len(msg) <= 256:
                self.assertEqual(pure_sha3_512(msg).hex(), sys_sha3)


# ============================================================================
# 2. Positive & Negative 0x07 HOL-W Conformance Suite (All 14 ProofOps)
# ============================================================================


class TestHolWConformance(unittest.TestCase):
    def assertCoreErr(self, expected_code: int, fn, *args, **kwargs) -> cr.CoreError:
        with self.assertRaises(cr.CoreError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(
            ctx.exception.code,
            expected_code,
            f"expected {cr.ERROR_NAMES[expected_code]} ({expected_code}), got {ctx.exception}",
        )
        return ctx.exception

    def test_all_14_proof_ops_positive(self) -> None:
        st = cr.HolState()

        # Ops 0 (REFL), 1 (TRANS), 2 (MK_COMB), 3 (ABS), 4 (BETA), 5 (ASSUME),
        # 6 (EQ_MP), 7 (DEDUCT_ANTISYM), 8 (INST_TYPE), 9 (INST_TERM), 10 (DEF_CONST),
        # 11 (DEF_TYPE), 12 (AXIOM 0/1/2), 13 (REF_THM).

        # (a) REFL + TRANS + MK_COMB + BETA + ABS + ASSUME + EQ_MP + DEDUCT_ANTISYM
        sb = StreamBuilder()
        tb = sb.ty_bool()
        ti = sb.ty_ind()
        p = sb.fvar(0, tb)
        s_imp_t = sb.prove_imp_true(p)  # exercises REFL, TRANS, MK_COMB, ABS, BETA, ASSUME, EQ_MP, DEDUCT_ANTISYM
        self.assertGreater(s_imp_t, 0)
        d_imp_t, _ = st.admit_holb(sb.build_holb())
        self.assertTrue(st.has_thm(d_imp_t))
        canon, axioms = st.thm_canon(d_imp_t)
        self.assertEqual(axioms, 0)
        self.assertEqual(cr.hv2(cr.TAG_THM, canon), d_imp_t)

        # (b) (fvar_id, ty) identity in ABS: FVar(3, bool) in hyp does NOT block ABS(3, ind, s)!
        sb2b = StreamBuilder()
        tb = sb2b.ty_bool()
        ti = sb2b.ty_ind()
        hb = sb2b.fvar(3, tb)
        xi = sb2b.fvar(3, ti)
        s_hyp = sb2b.op_assume(hb)
        s_t = sb2b.prove_true()
        s_refl_xi = sb2b.op_refl(xi)
        s_hb_eq_t = sb2b.op_deduct_antisym(s_hyp, s_t)
        s_eqi_eq_t = sb2b.op_deduct_antisym(s_refl_xi, s_t)
        s_hyp_eqi = sb2b.op_eq_mp(
            sb2b.op_trans(s_hb_eq_t, sb2b.prove_sym(tb, sb2b.eq(ti, xi, xi), s_eqi_eq_t)),
            s_hyp,
        )
        s_abs_ok = sb2b.op_abs(3, ti, s_hyp_eqi)  # {FVar(3,bool)} ⊢ (λx:ind. x)=(λx:ind. x)
        # INST_TERM (3, bool) := T; note (3, ind) already abstracted, and hyps become {T}
        s_inst = sb2b.op_inst_term([(3, tb, sb2b.tm_true())], s_abs_ok)
        # Discharge {T} via DEDUCT_ANTISYM(s_inst, s_t) -> ⊢ ((λx. x)=(λx. x)) = T, then EQ_MP
        s_eq_res = sb2b.op_deduct_antisym(s_inst, s_t)
        lam_id_i = sb2b.abs(ti, sb2b.bvar(0, ti))
        sb2b.op_eq_mp(sb2b.prove_sym(tb, sb2b.eq(sb2b.ty_fun(ti, ti), lam_id_i, lam_id_i), s_eq_res), s_t)
        d_fvar_id, _ = st.admit_holb(sb2b.build_holb())
        self.assertTrue(st.has_thm(d_fvar_id))

        # (c) INST_TYPE simultaneous swap {'0 -> '1, '1 -> '0} + AXIOM 0/1/2 + REF_THM
        sb_ax0 = StreamBuilder()
        sb_ax0.op_axiom(0)
        d_eta, _ = st.admit_holb(sb_ax0.build_holb())
        self.assertEqual(st.thm_canon(d_eta)[1], cr.AX_ETA)
        eta_node = st.terms[st.thms[st._thm_by_digest[d_eta]].concl]
        self.assertEqual((eta_node.bvar_depth, eta_node.has_fvar, eta_node.max_tyvar, eta_node.ty), (0, 1, 1, st.ty_bool))

        sb_ax1 = StreamBuilder()
        sb_ax1.op_axiom(1)
        d_choice, _ = st.admit_holb(sb_ax1.build_holb())
        self.assertEqual(st.thm_canon(d_choice)[1], cr.AX_CHOICE)
        choice_node = st.terms[st.thms[st._thm_by_digest[d_choice]].concl]
        self.assertEqual((choice_node.bvar_depth, choice_node.has_fvar, choice_node.max_tyvar, choice_node.ty), (0, 1, 0, st.ty_bool))

        sb_ax2 = StreamBuilder()
        sb_ax2.op_axiom(2)
        d_inf, _ = st.admit_holb(sb_ax2.build_holb())
        self.assertEqual(st.thm_canon(d_inf)[1], cr.AX_INFINITY)
        inf_node = st.terms[st.thms[st._thm_by_digest[d_inf]].concl]
        self.assertEqual((inf_node.bvar_depth, inf_node.has_fvar, inf_node.max_tyvar, inf_node.ty), (0, 0, -1, st.ty_bool))

        # Simultaneous INST_TYPE swap on AX_ETA (which has '0 -> '1) -> becomes '1 -> '0
        sb_it = StreamBuilder()
        tv0 = sb_it.ty_var(0)
        tv1 = sb_it.ty_var(1)
        s_ref = sb_it.op_ref_thm(d_eta)
        sb_it.op_inst_type([(0, tv1), (1, tv0)], s_ref)
        d_eta_swapped, _ = st.admit_holb(sb_it.build_holb())
        self.assertNotEqual(d_eta_swapped, d_eta)
        self.assertEqual(st.thm_canon(d_eta_swapped)[1], cr.AX_ETA)

        # Applying the same swap a second time returns the EXACT original d_eta digest!
        sb_it2 = StreamBuilder()
        tv0 = sb_it2.ty_var(0)
        tv1 = sb_it2.ty_var(1)
        s_ref2 = sb_it2.op_ref_thm(d_eta_swapped)
        sb_it2.op_inst_type([(0, tv1), (1, tv0)], s_ref2)
        d_eta_back, _ = st.admit_holb(sb_it2.build_holb())
        self.assertEqual(d_eta_back, d_eta)

        # (d) INST_TERM simultaneous swap: swap FVar(0, bool) <-> FVar(1, bool)
        sb_tm = StreamBuilder()
        tb = sb_tm.ty_bool()
        v0 = sb_tm.fvar(0, tb)
        v1 = sb_tm.fvar(1, tb)
        eq01 = sb_tm.eq(tb, v0, v1)
        s_r = sb_tm.op_refl(eq01)  # ⊢ (v0=v1) = (v0=v1)
        sb_tm.op_inst_term([(0, tb, v1), (1, tb, v0)], s_r)  # ⊢ (v1=v0) = (v1=v0)
        d_swapped_tm, _ = st.admit_holb(sb_tm.build_holb())

        sb_tm_exp = StreamBuilder()
        tb = sb_tm_exp.ty_bool()
        sb_tm_exp.op_refl(sb_tm_exp.eq(tb, sb_tm_exp.fvar(1, tb), sb_tm_exp.fvar(0, tb)))
        d_swapped_exp, _ = st.admit_holb(sb_tm_exp.build_holb())
        self.assertEqual(d_swapped_tm, d_swapped_exp)

        # (e) BETA with nested ABS & higher BVar decrementing
        sb_beta = StreamBuilder()
        tb = sb_beta.ty_bool()
        # (λx:bool. λy:bool. x = y) T  ==  (λy:bool. T = y)
        inner = sb_beta.abs(tb, sb_beta.eq(tb, sb_beta.bvar(1, tb), sb_beta.bvar(0, tb)))
        outer = sb_beta.abs(tb, inner)
        sb_beta.op_beta(outer, sb_beta.tm_true())
        d_beta, _ = st.admit_holb(sb_beta.build_holb())
        self.assertTrue(st.has_thm(d_beta))

        # (f) DEF_CONST (in-blob forward reference!) & DEF_TYPE (polymorphic, checking both abs_rep & rep_abs)
        sb_def = StreamBuilder()
        tb = sb_def.ty_bool()
        tv0 = sb_def.ty_var(0)
        # Define polymorphic identity const 0x4000_0001 : '0 -> '0
        id_poly = sb_def.abs(tv0, sb_def.bvar(0, tv0))
        sb_def.op_def_const(0x4000_0001, 1, id_poly)
        # Reference newly defined const in the SAME .holb stream (interleaved pool!)
        c_id_bool = sb_def.const(0x4000_0001, (tb,))
        sb_def.op_refl(c_id_bool)
        d_fwd, _ = st.admit_holb(sb_def.build_holb())
        self.assertTrue(st.has_thm(d_fwd))

        # DEF_TYPE inheriting axiom bits from s_wit (using AX_ETA -> axiom bit 0x01)
        sb_dt = StreamBuilder()
        tb = sb_dt.ty_bool()
        tv0 = sb_dt.ty_var(0)
        # Prove witness ⊢ (λx:'0. T) x with axiom AX_ETA attached via unused hyp elimination
        s_eta = sb_dt.op_ref_thm(d_eta)
        s_t = sb_dt.prove_true()
        # Combine s_eta and s_t via DEDUCT_ANTISYM to get ⊢ T with axiom AX_ETA!
        # Wait: {T} ⊢ T from ASSUME, or DEDUCT_ANTISYM(s_eta, s_t) -> ⊢ eta = T (ax=1)
        # Then SYM -> ⊢ T = eta, EQ_MP -> ⊢ eta; better: ⊢ (λx:'0. T) (FVar(5,'0)) = T -> EQ_MP -> ⊢ (λx:'0. T) (FVar(5,'0))
        # To propagate AX_ETA into witness: s_eta_eq_t = DEDUCT_ANTISYM(s_eta, s_t) (ax=1),
        # s_t_with_ax = EQ_MP(s_eta_eq_t, s_eta) (ax=1, concl=T)!
        s_eta_eq_t = sb_dt.op_deduct_antisym(s_eta, s_t)
        s_t_ax = sb_dt.op_eq_mp(s_eta_eq_t, s_eta)  # ⊢ T with axioms = AX_ETA!
        pred = sb_dt.abs(tv0, sb_dt.tm_true())
        w = sb_dt.fvar(5, tv0)
        s_b = sb_dt.op_beta(pred, w)
        s_wit = sb_dt.op_eq_mp(sb_dt.prove_sym(tb, sb_dt.app(pred, w), s_b), s_t_ax)
        sb_dt.op_def_type(0x4000_0010, 1, 0x4000_0011, 0x4000_0012, s_wit)
        d_abs_rep, _ = st.admit_holb(sb_dt.build_holb())
        self.assertEqual(st.thm_canon(d_abs_rep)[1], cr.AX_ETA)

        # Verify rep_abs was ALSO inserted into thms[] and is reachable via REF_THM!
        ctor_entry = st.ctors[st._ctor_by_ext[0x4000_0010]]
        rep_abs_digest = st.thms[ctor_entry.rep_abs_thm].digest
        self.assertEqual(st.thm_canon(rep_abs_digest)[1], cr.AX_ETA)
        sb_ref_ra = StreamBuilder()
        sb_ref_ra.op_ref_thm(rep_abs_digest)
        d_ra_again, _ = st.admit_holb(sb_ref_ra.build_holb())
        self.assertEqual(d_ra_again, rep_abs_digest)

    def test_single_rule_violations_and_lifo_rollback(self) -> None:
        st = cr.HolState()

        # Pre-admit one theorem for baseline
        sb0 = StreamBuilder()
        sb0.prove_true()
        st.admit_holb(sb0.build_holb())

        def snapshot() -> tuple:
            return (
                len(st.types),
                len(st.terms),
                len(st.ctors),
                len(st.consts),
                len(st.thms),
                st.n_ledger,
                st.tip,
            )

        base = snapshot()

        # 1. Bad APP type -> ERR_TYPE
        sb = StreamBuilder()
        tb = sb.ty_bool()
        ti = sb.ty_ind()
        fn = sb.abs(tb, sb.bvar(0, tb))
        sb.app(fn, sb.fvar(0, ti))
        sb.prove_true()
        self.assertCoreErr(cr.ERR_TYPE, st.admit_holb, sb.build_holb())
        self.assertEqual(snapshot(), base)

        # 2. Binder type mismatch in ABS -> ERR_TYPE
        sb = StreamBuilder()
        tb = sb.ty_bool()
        ti = sb.ty_ind()
        sb.abs(tb, sb.bvar(0, ti))
        sb.prove_true()
        self.assertCoreErr(cr.ERR_TYPE, st.admit_holb, sb.build_holb())
        self.assertEqual(snapshot(), base)

        # 3. Arity mismatch in TY_APP and TM_CONST -> ERR_TYPE
        sb = StreamBuilder()
        sb.ty_app(cr.TY_FUN, (sb.ty_bool(),))
        sb.prove_true()
        self.assertCoreErr(cr.ERR_TYPE, st.admit_holb, sb.build_holb())
        sb = StreamBuilder()
        sb.const(cr.CONST_EQ, ())
        sb.prove_true()
        self.assertCoreErr(cr.ERR_TYPE, st.admit_holb, sb.build_holb())

        # 4. Free-var capture in ABS -> ERR_RULE
        sb = StreamBuilder()
        tb = sb.ty_bool()
        v = sb.fvar(7, tb)
        s_h = sb.op_assume(v)
        s_eq = sb.op_deduct_antisym(s_h, sb.prove_true())  # {v} ⊢ v = T
        sb.op_abs(7, tb, s_eq)  # (7, bool) is free in hyp {v}!
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())
        self.assertEqual(snapshot(), base)

        # 5. Dropped / non-empty hyp at end of .holb -> ERR_RULE
        sb = StreamBuilder()
        tb = sb.ty_bool()
        sb.op_assume(sb.fvar(0, tb))
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        # 6. ASSUME non-bool -> ERR_TYPE; ASSUME open term -> ERR_RULE
        sb = StreamBuilder()
        sb.op_assume(sb.fvar(0, sb.ty_ind()))
        self.assertCoreErr(cr.ERR_TYPE, st.admit_holb, sb.build_holb())
        sb = StreamBuilder()
        sb.op_assume(sb.bvar(0, sb.ty_bool()))
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        # 7. REFL open term -> ERR_RULE
        sb = StreamBuilder()
        sb.op_refl(sb.bvar(0, sb.ty_bool()))
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        # 8. TRANS mismatch -> ERR_RULE; EQ_MP mismatch -> ERR_RULE; MK_COMB type mismatch -> ERR_TYPE
        sb = StreamBuilder()
        tb = sb.ty_bool()
        s1 = sb.op_refl(sb.fvar(0, tb))
        s2 = sb.op_refl(sb.fvar(1, tb))
        sb.op_trans(s1, s2)
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        tb = sb.ty_bool()
        s1 = sb.op_refl(sb.fvar(0, tb))
        s2 = sb.prove_true()
        sb.op_eq_mp(s1, s2)
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        tb = sb.ty_bool()
        ti = sb.ty_ind()
        s1 = sb.op_refl(sb.abs(tb, sb.bvar(0, tb)))
        s2 = sb.op_refl(sb.fvar(0, ti))
        sb.op_mk_comb(s1, s2)
        self.assertCoreErr(cr.ERR_TYPE, st.admit_holb, sb.build_holb())

        # 9. BETA non-ABS -> ERR_RULE; BETA bad arg type -> ERR_TYPE
        sb = StreamBuilder()
        tb = sb.ty_bool()
        sb.op_beta(sb.fvar(0, tb), sb.fvar(0, tb))
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        tb = sb.ty_bool()
        ti = sb.ty_ind()
        sb.op_beta(sb.abs(tb, sb.bvar(0, tb)), sb.fvar(0, ti))
        self.assertCoreErr(cr.ERR_TYPE, st.admit_holb, sb.build_holb())

        # 10. DEF_CONST violations: duplicate, builtin reuse, FVar in rhs, max_tyvar leak, phantom tyvar leak
        sb = StreamBuilder()
        sb.op_def_const(cr.CONST_EQ, 0, sb.tm_true())
        self.assertCoreErr(cr.ERR_DUPLICATE, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        sb.op_def_const(0x5000_0001, 0, sb.tm_true())
        sb.op_def_const(0x5000_0001, 0, sb.tm_true())  # duplicate in same blob + rollback test!
        self.assertCoreErr(cr.ERR_DUPLICATE, st.admit_holb, sb.build_holb())
        self.assertEqual(snapshot(), base)  # first DEF_CONST MUST have been rolled back!
        self.assertNotIn(0x5000_0001, st._const_by_ext)

        sb = StreamBuilder()
        sb.op_def_const(0x5000_0002, 0, sb.fvar(0, sb.ty_bool()))
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        # Open rhs (BVar) in DEF_CONST -> ERR_RULE; BVar(0xFFFFFFFF) overflow -> ERR_LIMIT
        sb = StreamBuilder()
        sb.op_def_const(0x5000_0002, 0, sb.bvar(0, sb.ty_bool()))
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())
        sb = StreamBuilder()
        sb.bvar(0xFFFFFFFF, sb.ty_bool())
        sb.prove_true()
        self.assertCoreErr(cr.ERR_LIMIT, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        tv0 = sb.ty_var(0)
        sb.op_def_const(0x5000_0003, 0, sb.abs(tv0, sb.bvar(0, tv0)))  # max_tyvar=0 >= arity=0
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        # Phantom tyvar leak: const c has arity 2 but type bool; applying c['0, '5] inside arity-1 DEF_CONST
        sb = StreamBuilder()
        sb.op_def_const(0x5000_0004, 2, sb.tm_true())
        c_phantom = sb.const(0x5000_0004, (sb.ty_var(0), sb.ty_var(5)))
        sb.op_def_const(0x5000_0005, 1, c_phantom)
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())
        self.assertEqual(snapshot(), base)

        # 11. DEF_TYPE violations: non-Bool P (witness must be App(P,w) with ty(P)=R->bool),
        #     non-App witness, FVar in P, max_tyvar leak, duplicate ext_ids, abs==rep
        sb = StreamBuilder()
        tb = sb.ty_bool()
        s_t = sb.prove_true()
        sb.op_def_type(0x5000_0010, 0, 0x5000_0011, 0x5000_0011, s_t)  # abs == rep
        self.assertCoreErr(cr.ERR_DUPLICATE, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        tb = sb.ty_bool()
        # Witness with non-empty hyp
        p = sb.abs(tb, sb.tm_true())
        s_h = sb.op_assume(sb.app(p, sb.tm_true()))
        sb.op_def_type(0x5000_0010, 0, 0x5000_0011, 0x5000_0012, s_h)
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        tb = sb.ty_bool()
        # P contains FVar (FVar(1, bool -> bool))
        # Build ⊢ (λx:bool. FVar(1,bool) = FVar(1,bool)) T
        fv = sb.fvar(1, tb)
        p_fv = sb.abs(tb, sb.eq(tb, fv, fv))
        s_b = sb.op_beta(p_fv, sb.tm_true())
        s_wit = sb.op_eq_mp(sb.prove_sym(tb, sb.app(p_fv, sb.tm_true()), s_b), sb.op_refl(fv))
        sb.op_def_type(0x5000_0010, 0, 0x5000_0011, 0x5000_0012, s_wit)
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        tb = sb.ty_bool()
        tv0 = sb.ty_var(0)
        # P uses '0 (max_tyvar=0) while DEF_TYPE arity=0
        p_tv = sb.abs(tv0, sb.tm_true())
        w_tv = sb.fvar(0, tv0)
        s_b = sb.op_beta(p_tv, w_tv)
        s_wit = sb.op_eq_mp(sb.prove_sym(tb, sb.app(p_tv, w_tv), s_b), sb.prove_true())
        sb.op_def_type(0x5000_0010, 0, 0x5000_0011, 0x5000_0012, s_wit)
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())

        # Non-Bool DefType predicate (P : bool -> ind): ASSUME(P T) fails with ERR_TYPE
        sb = StreamBuilder()
        tb = sb.ty_bool()
        ti = sb.ty_ind()
        p_nonbool = sb.abs(tb, sb.fvar(0, ti))
        sb.op_assume(sb.app(p_nonbool, sb.tm_true()))
        self.assertCoreErr(cr.ERR_TYPE, st.admit_holb, sb.build_holb())

        # Non-App witness: construct a theorem whose concl is FVar(0, bool) -> not possible without hyp,
        # OR define a 0-ary bool const `C_TRUE = T`, prove `⊢ C_TRUE` (TM_CONST, NOT TM_APP!) -> ERR_RULE!
        sb = StreamBuilder()
        tb = sb.ty_bool()
        s_def = sb.op_def_const(0x5000_0020, 0, sb.tm_true())
        c_true = sb.const(0x5000_0020)
        s_ctrue = sb.op_eq_mp(sb.prove_sym(tb, c_true, s_def), sb.prove_true())
        sb.op_def_type(0x5000_0021, 0, 0x5000_0022, 0x5000_0023, s_ctrue)
        self.assertCoreErr(cr.ERR_RULE, st.admit_holb, sb.build_holb())
        self.assertEqual(snapshot(), base)

        # 12. Forbidden axiom bit 0x08 (k=3, 4, 5, 255) -> ERR_AXIOM
        for bad_k in (3, 4, 5, 8, 255):
            sb = StreamBuilder()
            sb.op_axiom(bad_k)
            self.assertCoreErr(cr.ERR_AXIOM, st.admit_holb, sb.build_holb())

        # 13. REF_THM missing -> ERR_UNKNOWN
        sb = StreamBuilder()
        sb.op_ref_thm(b"\xab" * 128)
        self.assertCoreErr(cr.ERR_UNKNOWN, st.admit_holb, sb.build_holb())

        # 14. Duplicate INST_TYPE and INST_TERM keys -> ERR_DUPLICATE
        sb = StreamBuilder()
        tb = sb.ty_bool()
        s = sb.op_axiom(0)
        sb.op_inst_type([(0, tb), (0, sb.ty_ind())], s)
        self.assertCoreErr(cr.ERR_DUPLICATE, st.admit_holb, sb.build_holb())

        sb = StreamBuilder()
        tb = sb.ty_bool()
        s = sb.op_refl(sb.fvar(0, tb))
        sb.op_inst_term([(0, tb, sb.tm_true()), (0, tb, sb.tm_true())], s)
        self.assertCoreErr(cr.ERR_DUPLICATE, st.admit_holb, sb.build_holb())

        # 15. Wire decoding violations -> ERR_DECODE
        valid_holb = sb0.build_holb()
        self.assertCoreErr(cr.ERR_DECODE, st.admit_holb, b"NOPE" + valid_holb[4:])  # bad magic
        self.assertCoreErr(cr.ERR_DECODE, st.admit_holb, valid_holb[:4] + b"\x01" + valid_holb[5:])  # bad ver
        self.assertCoreErr(cr.ERR_DECODE, st.admit_holb, valid_holb[:5] + b"\x01" + valid_holb[6:])  # bad alg
        self.assertCoreErr(cr.ERR_DECODE, st.admit_holb, valid_holb[:6] + b"\x01\x00" + valid_holb[8:])  # reserved
        self.assertCoreErr(cr.ERR_DECODE, st.admit_holb, valid_holb[:-1])  # truncated
        self.assertCoreErr(cr.ERR_DECODE, st.admit_holb, valid_holb + b"\x00")  # trailing bytes

        # Last record not an op -> ERR_DECODE
        sb = StreamBuilder()
        sb.prove_true()
        sb.ty_var(0)
        self.assertCoreErr(cr.ERR_DECODE, st.admit_holb, sb.build_holb())

        # Forward reference -> ERR_DECODE
        sb = StreamBuilder()
        sb.op_refl(0)  # no terms yet!
        self.assertCoreErr(cr.ERR_DECODE, st.admit_holb, sb.build_holb())
        self.assertEqual(snapshot(), base)


# ============================================================================
# 3. Complete 23-Opcode ChkISA VM Suite & Every Trap Code
# ============================================================================


class TestChkIsaVm(unittest.TestCase):
    def run_prog(
        self,
        code: bytes,
        env: bytes = b"",
        fuel: int = 10_000,
        mem: Optional[bytearray] = None,
        mem_hi: int = 0,
    ) -> Tuple[cr.VmOut, bytearray, int]:
        if mem is None:
            mem = bytearray(cr.VM_MEM_BYTES)
        elif mem_hi > 0:
            mem[:mem_hi] = b"\x00" * mem_hi
        mem[: len(env)] = env
        ro_end = len(env)
        out, new_hi = cr.vm_run(code, len(code) // 4, mem, ro_end, fuel, ro_end)
        return out, mem, new_hi

    def test_all_23_opcodes_and_const_lanes(self) -> None:
        # Exercise CONST (MOVZ/MOVK lanes 0..3), MOV, ADD, SUB, MUL, DIVU, MODU,
        # AND, OR, XOR, SHL (&63), SHRU (&63), EQ, LTU, LOAD8/32/64, STORE8/32/64, JZ, JMP, HALT
        ro_end = 256
        env = bytearray(ro_end)
        env[0] = 0xAB
        struct.pack_into("<I", env, 4, 0xDEADBEEF)
        struct.pack_into("<Q", env, 8, 0x0123456789ABCDEF)

        prog = bytearray()
        # r0 = 0x0123456789ABCDEF via MOVZ lane 0 + MOVK lanes 1, 2, 3
        prog += enc_const(0, 0xCDEF, lane=0, keep=0)
        prog += enc_const(0, 0x89AB, lane=1, keep=1)
        prog += enc_const(0, 0x4567, lane=2, keep=1)
        prog += enc_const(0, 0x0123, lane=3, keep=1)
        # r1 = LOAD64(mem[0 + 8]) -> must equal r0
        prog += enc_const(2, 0)  # base 0
        prog += enc_instr(cr.VM_OP_LOAD64, 1, 2, 8)
        prog += enc_instr(cr.VM_OP_EQ, 3, 0, 1)
        # If r3 == 0 -> jump to fail
        jz_fail_patches: List[int] = []

        def assert_r3_eq_1() -> None:
            jz_fail_patches.append(len(prog) // 4)
            prog.extend(enc_jz(3, 0))  # backpatched

        assert_r3_eq_1()

        # Verify MOVZ on lane 2 zeroes lanes 0, 1, 3
        prog += enc_const(4, 0xFFFF, lane=0, keep=0)
        prog += enc_const(4, 0x1234, lane=2, keep=0)  # should be 0x0000123400000000
        prog += enc_const(5, 0x1234, lane=2, keep=0)
        prog += enc_instr(cr.VM_OP_EQ, 3, 4, 5)
        assert_r3_eq_1()

        # Verify MOVK overwrites lane 2 while preserving others
        prog += enc_const(4, 0x5678, lane=0, keep=1)
        prog += enc_const(4, 0x9999, lane=2, keep=1)  # 0x0000999900005678
        prog += enc_const64(5, 0x0000999900005678)
        prog += enc_instr(cr.VM_OP_EQ, 3, 4, 5)
        assert_r3_eq_1()

        # MOV + ADD wraparound + SUB underflow
        prog += enc_const64(6, 0xFFFFFFFFFFFFFFFF)
        prog += enc_instr(cr.VM_OP_MOV, 7, 6, 0)
        prog += enc_const(8, 1)
        prog += enc_instr(cr.VM_OP_ADD, 9, 7, 8)  # 0
        prog += enc_instr(cr.VM_OP_SUB, 10, 9, 8)  # 0xFFFFFFFFFFFFFFFF
        prog += enc_instr(cr.VM_OP_EQ, 3, 10, 6)
        assert_r3_eq_1()

        # MUL, DIVU (unsigned > 2^63!), MODU
        prog += enc_const64(6, 0x8000000000000005)
        prog += enc_const(7, 2)
        prog += enc_instr(cr.VM_OP_DIVU, 8, 6, 7)  # 0x4000000000000002
        prog += enc_instr(cr.VM_OP_MODU, 9, 6, 7)  # 1
        prog += enc_instr(cr.VM_OP_MUL, 10, 8, 7)
        prog += enc_instr(cr.VM_OP_ADD, 10, 10, 9)
        prog += enc_instr(cr.VM_OP_EQ, 3, 10, 6)
        assert_r3_eq_1()

        # AND, OR, XOR
        prog += enc_const(6, 0xF0F0)
        prog += enc_const(7, 0x0FF0)
        prog += enc_instr(cr.VM_OP_AND, 8, 6, 7)  # 0x00F0
        prog += enc_instr(cr.VM_OP_OR, 9, 6, 7)  # 0xFFF0
        prog += enc_instr(cr.VM_OP_XOR, 10, 6, 7)  # 0xFF00
        prog += enc_instr(cr.VM_OP_OR, 11, 8, 10)  # 0xFFF0
        prog += enc_instr(cr.VM_OP_EQ, 3, 9, 11)
        assert_r3_eq_1()

        # SHL & SHRU with & 63 masking and logical (unsigned) right shift
        prog += enc_const64(6, 0x8000000000000001)
        prog += enc_const(7, 65)  # 65 & 63 == 1
        prog += enc_instr(cr.VM_OP_SHRU, 8, 6, 7)  # 0x4000000000000000
        prog += enc_const64(9, 0x4000000000000000)
        prog += enc_instr(cr.VM_OP_EQ, 3, 8, 9)
        assert_r3_eq_1()
        prog += enc_instr(cr.VM_OP_SHL, 10, 8, 7)  # 0x8000000000000000
        prog += enc_const64(11, 0x8000000000000000)
        prog += enc_instr(cr.VM_OP_EQ, 3, 10, 11)
        assert_r3_eq_1()

        # LTU unsigned: 1 < 0xFFFFFFFFFFFFFFFF == 1
        prog += enc_const(6, 1)
        prog += enc_const64(7, 0xFFFFFFFFFFFFFFFF)
        prog += enc_instr(cr.VM_OP_LTU, 3, 6, 7)
        assert_r3_eq_1()

        # LOAD8, LOAD32, STORE8, STORE32, STORE64 at scratch (base = 256)
        prog += enc_const(12, 0)
        prog += enc_instr(cr.VM_OP_LOAD8, 6, 12, 0)  # 0xAB
        prog += enc_instr(cr.VM_OP_LOAD32, 7, 12, 4)  # 0xDEADBEEF
        prog += enc_const(13, ro_end)
        prog += enc_instr(cr.VM_OP_STORE8, 6, 13, 0)
        prog += enc_instr(cr.VM_OP_STORE32, 7, 13, 4)
        prog += enc_instr(cr.VM_OP_STORE64, 0, 13, 8)
        prog += enc_instr(cr.VM_OP_LOAD8, 8, 13, 0)
        prog += enc_instr(cr.VM_OP_EQ, 3, 6, 8)
        assert_r3_eq_1()
        prog += enc_instr(cr.VM_OP_LOAD32, 9, 13, 4)
        prog += enc_instr(cr.VM_OP_EQ, 3, 7, 9)
        assert_r3_eq_1()
        prog += enc_instr(cr.VM_OP_LOAD64, 10, 13, 8)
        prog += enc_instr(cr.VM_OP_EQ, 3, 0, 10)
        assert_r3_eq_1()

        # Loop using JZ + JMP: sum 1..10 = 55
        prog += enc_const(6, 10)  # counter
        prog += enc_const(7, 0)  # acc
        prog += enc_const(8, 1)  # one
        loop_pc = len(prog) // 4
        jz_done_pc = loop_pc
        prog += enc_jz(6, 0)  # backpatch to done
        prog += enc_instr(cr.VM_OP_ADD, 7, 7, 6)
        prog += enc_instr(cr.VM_OP_SUB, 6, 6, 8)
        prog += enc_jmp(loop_pc)
        done_pc = len(prog) // 4
        prog[jz_done_pc * 4 : jz_done_pc * 4 + 4] = enc_jz(6, done_pc)

        prog += enc_const(9, 55)
        prog += enc_instr(cr.VM_OP_EQ, 3, 7, 9)
        assert_r3_eq_1()

        prog += enc_halt(cr.VM_ACCEPT)
        fail_pc = len(prog) // 4
        prog += enc_halt(cr.VM_REJECT)

        for patch_pc in jz_fail_patches:
            prog[patch_pc * 4 : patch_pc * 4 + 4] = enc_jz(3, fail_pc)

        out, mem, hi = self.run_prog(bytes(prog), env=bytes(env), fuel=1000)
        self.assertEqual(out.status, cr.VM_ACCEPT)
        self.assertEqual(out.trap, cr.TRAP_NONE)
        self.assertEqual(hi, ro_end + 16)
        self.assertEqual(mem[ro_end], 0xAB)
        self.assertEqual(struct.unpack_from("<I", mem, ro_end + 4)[0], 0xDEADBEEF)
        self.assertEqual(struct.unpack_from("<Q", mem, ro_end + 8)[0], 0x0123456789ABCDEF)

        # HALT 0 (REJECT), HALT 1 (ACCEPT), HALT 2 (FALLBACK)
        for status in (cr.VM_REJECT, cr.VM_ACCEPT, cr.VM_FALLBACK):
            o, _, _ = self.run_prog(enc_halt(status))
            self.assertEqual(o.status, status)
            self.assertEqual(o.trap, cr.TRAP_NONE)
            self.assertEqual(o.fuel_used, 1)

    def test_all_trap_codes_and_precedence(self) -> None:
        # 1. VM_OOF (fuel == 0) takes precedence over TRAP_PC
        o, _, _ = self.run_prog(enc_jmp(999), fuel=0)
        self.assertEqual((o.status, o.trap, o.fuel_used), (cr.VM_OOF, cr.TRAP_NONE, 0))

        # 2. JMP OOB with fuel == 1 hits OOF on next step, with fuel == 2 hits TRAP_PC (fuel_used == 1)
        o, _, _ = self.run_prog(enc_jmp(999), fuel=1)
        self.assertEqual((o.status, o.trap, o.pc, o.fuel_used), (cr.VM_OOF, cr.TRAP_NONE, 999, 1))
        o, _, _ = self.run_prog(enc_jmp(999), fuel=2)
        self.assertEqual((o.status, o.trap, o.pc, o.fuel_used), (cr.VM_TRAP, cr.TRAP_PC, 999, 1))

        # 3. TRAP_BAD_OP (op=23 and op=255)
        for bad_op in (23, 255):
            o, _, _ = self.run_prog(enc_instr(bad_op, 0, 0, 0))
            self.assertEqual((o.status, o.trap, o.fuel_used), (cr.VM_TRAP, cr.TRAP_BAD_OP, 1))

        # 4. TRAP_BAD_FIELD across instruction families
        bad_fields = [
            enc_instr(cr.VM_OP_CONST, 0x80, 0, 0),  # bit 7 set
            enc_instr(cr.VM_OP_MOV, 16, 0, 0),  # dst >= 16
            enc_instr(cr.VM_OP_MOV, 0, 16, 0),  # a >= 16
            enc_instr(cr.VM_OP_MOV, 0, 0, 1),  # b != 0
            enc_instr(cr.VM_OP_ADD, 16, 0, 0),
            enc_instr(cr.VM_OP_ADD, 0, 16, 0),
            enc_instr(cr.VM_OP_ADD, 0, 0, 16),
            enc_instr(cr.VM_OP_LOAD8, 16, 0, 0),
            enc_instr(cr.VM_OP_STORE64, 0, 16, 0),
            enc_instr(cr.VM_OP_JZ, 16, 0, 0),
            enc_jmp(0, dst=1),  # JMP with dst != 0
            enc_halt(3),  # HALT imm > 2
            enc_halt(1, a=1),  # HALT a != 0
            enc_halt(1, b=1),  # HALT b != 0
        ]
        for ins in bad_fields:
            o, _, _ = self.run_prog(ins)
            self.assertEqual((o.status, o.trap), (cr.VM_TRAP, cr.TRAP_BAD_FIELD), f"ins={ins.hex()}")

        # 5. TRAP_DIV_ZERO for DIVU and MODU
        for op in (cr.VM_OP_DIVU, cr.VM_OP_MODU):
            o, _, _ = self.run_prog(enc_const(0, 7) + enc_instr(op, 2, 0, 1) + enc_halt(1))
            self.assertEqual((o.status, o.trap, o.pc), (cr.VM_TRAP, cr.TRAP_DIV_ZERO, 1))

        # 6. TRAP_MEM_OOB (exact boundaries & u64 wraparound safety!)
        oob_cases = [
            # LOAD8 at VM_MEM_BYTES - 1 with imm8=0 -> OK; imm8=1 -> OOB
            (enc_const64(0, cr.VM_MEM_BYTES - 1) + enc_instr(cr.VM_OP_LOAD8, 1, 0, 1) + enc_halt(1), cr.TRAP_MEM_OOB),
            # LOAD64 at VM_MEM_BYTES - 7 -> OOB
            (enc_const64(0, cr.VM_MEM_BYTES - 7) + enc_instr(cr.VM_OP_LOAD64, 1, 0, 0) + enc_halt(1), cr.TRAP_MEM_OOB),
            # STORE8 with base=0xFFFFFFFFFFFFFFFF, imm8=1 -> MUST trap MEM_OOB (NOT wrap around to RO!)
            (enc_const64(0, 0xFFFFFFFFFFFFFFFF) + enc_instr(cr.VM_OP_STORE8, 1, 0, 1) + enc_halt(1), cr.TRAP_MEM_OOB),
        ]
        for prog, exp_trap in oob_cases:
            o, _, _ = self.run_prog(prog, env=b"\x00" * 136)
            self.assertEqual((o.status, o.trap), (cr.VM_TRAP, exp_trap))

        # Exact legal upper bound LOAD64 at VM_MEM_BYTES - 8
        prog_ok = enc_const64(0, cr.VM_MEM_BYTES - 8) + enc_instr(cr.VM_OP_LOAD64, 1, 0, 0) + enc_halt(1)
        o, _, _ = self.run_prog(prog_ok)
        self.assertEqual(o.status, cr.VM_ACCEPT)

        # 7. TRAP_RO_WRITE at ro_end - 1, legal at ro_end
        ro_prog_bad = enc_const(0, 135) + enc_instr(cr.VM_OP_STORE8, 1, 0, 0) + enc_halt(1)
        o, _, _ = self.run_prog(ro_prog_bad, env=b"\x00" * 136)
        self.assertEqual((o.status, o.trap), (cr.VM_TRAP, cr.TRAP_RO_WRITE))

        ro_prog_ok = enc_const(0, 136) + enc_instr(cr.VM_OP_STORE8, 1, 0, 0) + enc_halt(1)
        o, _, _ = self.run_prog(ro_prog_ok, env=b"\x00" * 136)
        self.assertEqual(o.status, cr.VM_ACCEPT)

    def test_memory_zeroing_between_runs_rule_2_4(self) -> None:
        # Run 1: longer envelope (512 non-zero bytes) + scratch store at 1024.
        # Run 2: shorter envelope (136 bytes) checks mem[136], mem[511], and mem[1024] are ALL ZERO!
        mem = bytearray(cr.VM_MEM_BYTES)
        p1 = enc_const(0, 1024) + enc_const(1, 0xCAFE) + enc_instr(cr.VM_OP_STORE64, 1, 0, 0) + enc_halt(1)
        o1, mem, hi1 = self.run_prog(p1, env=b"\xFF" * 512, mem=mem, mem_hi=0)
        self.assertEqual(o1.status, cr.VM_ACCEPT)
        self.assertEqual(hi1, 1032)

        # Run 2 checks mem[136], mem[511], and mem[1024] are all 0 (ORs them together; accepts iff sum == 0)
        p2 = bytearray()
        p2 += enc_const(0, 136)
        p2 += enc_instr(cr.VM_OP_LOAD64, 1, 0, 0)
        p2 += enc_const(0, 504)
        p2 += enc_instr(cr.VM_OP_LOAD64, 2, 0, 0)
        p2 += enc_instr(cr.VM_OP_OR, 1, 1, 2)
        p2 += enc_const(0, 1024)
        p2 += enc_instr(cr.VM_OP_LOAD64, 2, 0, 0)
        p2 += enc_instr(cr.VM_OP_OR, 1, 1, 2)
        p2 += enc_jz(1, (len(p2) // 4) + 2)
        p2 += enc_halt(cr.VM_REJECT)
        p2 += enc_halt(cr.VM_ACCEPT)

        o2, _, _ = self.run_prog(bytes(p2), env=b"\xAA" * 136, mem=mem, mem_hi=hi1)
        self.assertEqual(o2.status, cr.VM_ACCEPT)


# ============================================================================
# 4. End-to-End Reflection: register_checker + reflect_checker (.chk)
# ============================================================================


class TestReflectionEndToEnd(unittest.TestCase):
    def _setup_state_with_roots(self) -> Tuple[cr.HolState, Dict[str, int], bytes, bytes]:
        holbs, ids = build_reflection_env_holbs()
        st = cr.HolState()
        for h in holbs:
            st.admit_holb(h)
        dg = st.defgraph_digest()
        # Re-create state with pin_override = dg
        st_pinned = cr.HolState(pin_override=dg)
        for h in holbs:
            st_pinned.admit_holb(h)
        # Digest of C_PROV_HOLW's definitional theorem (inserted during DEF_CONST)
        prov_const_idx = st_pinned._const_by_ext[cr.C_PROV_HOLW]
        prov_tm = st_pinned.intern_const(prov_const_idx, ())
        prov_def_eq = st_pinned.mk_eq(prov_tm, st_pinned.consts[prov_const_idx].rhs)
        prov_def_digest = st_pinned.hash_thm_concl(prov_def_eq)
        return st_pinned, ids, dg, prov_def_digest

    def _magic_cert_checker_bytecode(self) -> bytes:
        """
        Real ChkISA checker that inspects the 136-byte header + encode_pkg + cert:
          - Loads claim_len = u32(mem[128]), cert_len = u32(mem[132])
          - Rejects if cert_len == 0
          - Loads first byte of cert at mem[136 + claim_len]
          - Accepts (HALT 1) if cert[0] == 0x42
          - Fallbacks (HALT 2) if cert[0] == 0x22
          - Rejects (HALT 0) otherwise
        """
        prog = bytearray()
        prog += enc_const(0, 0)  # r0 = 0
        prog += enc_instr(cr.VM_OP_LOAD32, 1, 0, 128)  # r1 = claim_len
        prog += enc_instr(cr.VM_OP_LOAD32, 2, 0, 132)  # r2 = cert_len
        jz_rej_idx = len(prog) // 4
        prog += enc_jz(2, 0)  # if cert_len == 0 -> reject
        prog += enc_const(3, 136)
        prog += enc_instr(cr.VM_OP_ADD, 4, 1, 3)  # r4 = 136 + claim_len
        prog += enc_instr(cr.VM_OP_LOAD8, 5, 4, 0)  # r5 = cert[0]
        prog += enc_const(6, 0x42)
        prog += enc_instr(cr.VM_OP_EQ, 7, 5, 6)
        jz_not_acc_idx = len(prog) // 4
        prog += enc_jz(7, 0)
        prog += enc_halt(cr.VM_ACCEPT)
        not_acc_pc = len(prog) // 4
        prog += enc_const(6, 0x22)
        prog += enc_instr(cr.VM_OP_EQ, 7, 5, 6)
        jz_rej2_idx = len(prog) // 4
        prog += enc_jz(7, 0)
        prog += enc_halt(cr.VM_FALLBACK)
        rej_pc = len(prog) // 4
        prog += enc_halt(cr.VM_REJECT)

        prog[jz_rej_idx * 4 : jz_rej_idx * 4 + 4] = enc_jz(2, rej_pc)
        prog[jz_not_acc_idx * 4 : jz_not_acc_idx * 4 + 4] = enc_jz(7, not_acc_pc)
        prog[jz_rej2_idx * 4 : jz_rej2_idx * 4 + 4] = enc_jz(7, rej_pc)
        return bytes(prog)

    def test_register_and_reflect_positive_and_negative(self) -> None:
        st, ids, dg, prov_def_digest = self._setup_state_with_roots()

        # 1. Verify default PIN_REFLECT_DEFGRAPH (no pin_override) REJECTS with ERR_PIN!
        holbs, _ = build_reflection_env_holbs()
        st_default_pin = cr.HolState()
        for h in holbs:
            st_default_pin.admit_holb(h)
        code = self._magic_cert_checker_bytecode()
        sound_holb = build_soundness_proof_holb(code, ids, prov_def_digest)
        d_sound_def, _ = st_default_pin.admit_holb(sound_holb)
        sb_w = StreamBuilder()
        w_claim = sb_w.tm_true()
        reg_blob = sb_w.build_reg(code, d_sound_def, 10_000, [], w_claim, b"\x42")
        with self.assertRaises(cr.CoreError) as ctx:
            st_default_pin.register_checker(reg_blob)
        self.assertEqual(ctx.exception.code, cr.ERR_PIN)

        # 2. Missing root constant rejects with ERR_PIN
        st_empty = cr.HolState(pin_override=dg)
        sb_t = StreamBuilder()
        sb_t.prove_true()
        d_t, _ = st_empty.admit_holb(sb_t.build_holb())
        sb_w0 = StreamBuilder()
        reg_missing_roots = sb_w0.build_reg(enc_halt(1), d_t, 100, [], sb_w0.tm_true(), b"")
        with self.assertRaises(cr.CoreError) as ctx:
            st_empty.register_checker(reg_missing_roots)
        self.assertEqual(ctx.exception.code, cr.ERR_PIN)

        # 3. Wrong sound_thm shape rejects with ERR_SHAPE
        d_sound, _ = st.admit_holb(sound_holb)
        sb_t2 = StreamBuilder()
        sb_t2.prove_true()
        d_true, _ = st.admit_holb(sb_t2.build_holb())
        sb_bad_shape = StreamBuilder()
        reg_bad_shape = sb_bad_shape.build_reg(code, d_true, 10_000, [], sb_bad_shape.tm_true(), b"\x42")
        with self.assertRaises(cr.CoreError) as ctx:
            st.register_checker(reg_bad_shape)
        self.assertEqual(ctx.exception.code, cr.ERR_SHAPE)

        # 4. Operational non-vacuity check: ALWAYS-REJECTING checker (HALT 0) with VALID S_expected
        #    MUST be rejected with ERR_VACUOUS and rolled back!
        always_rej_code = enc_halt(cr.VM_REJECT)
        rej_sound_holb = build_soundness_proof_holb(always_rej_code, ids, prov_def_digest)
        d_rej_sound, _ = st.admit_holb(rej_sound_holb)
        sb_rej_w = StreamBuilder()
        reg_always_rej = sb_rej_w.build_reg(always_rej_code, d_rej_sound, 1000, [], sb_rej_w.tm_true(), b"\x42")
        n_chk_before = len(st.checkers)
        with self.assertRaises(cr.CoreError) as ctx:
            st.register_checker(reg_always_rej)
        self.assertEqual(ctx.exception.code, cr.ERR_VACUOUS)
        self.assertEqual(st.last_vm.status, cr.VM_REJECT)
        self.assertEqual(len(st.checkers), n_chk_before)  # rolled back!

        # 5. Good checker with bad witness cert (0x00) -> ERR_VACUOUS
        sb_bad_w = StreamBuilder()
        reg_bad_w = sb_bad_w.build_reg(code, d_sound, 10_000, [], sb_bad_w.tm_true(), b"\x00")
        with self.assertRaises(cr.CoreError) as ctx:
            st.register_checker(reg_bad_w)
        self.assertEqual(ctx.exception.code, cr.ERR_VACUOUS)
        self.assertEqual(len(st.checkers), n_chk_before)

        # 6. Good checker with valid witness cert (0x42) -> SUCCEEDS!
        #    Also confirm witness claim is NOT admitted!
        sb_ok_w = StreamBuilder()
        tb = sb_ok_w.ty_bool()
        wit_claim = sb_ok_w.eq(tb, sb_ok_w.fvar(77, tb), sb_ok_w.fvar(77, tb))
        reg_ok = sb_ok_w.build_reg(code, d_sound, 10_000, [d_true], wit_claim, b"\x42")
        chk_hash, _ = st.register_checker(reg_ok)
        self.assertEqual(len(chk_hash), 128)
        self.assertEqual(len(st.checkers), n_chk_before + 1)

        # Witness claim must NOT have been admitted by register_checker (§3.6 step 5)
        wit_tm_in_st = st.mk_eq(st.intern_fvar(77, st.ty_bool), st.intern_fvar(77, st.ty_bool))
        self.assertFalse(st.has_thm(st.hash_thm_concl(wit_tm_in_st)))

        # Idempotent re-registration succeeds
        chk_hash2, _ = st.register_checker(reg_ok)
        self.assertEqual(chk_hash2, chk_hash)
        self.assertEqual(len(st.checkers), n_chk_before + 1)

        # 7. reflect_checker (.chk) positive admission with used context theorem & custom claim
        sb_chk = StreamBuilder()
        tb = sb_chk.ty_bool()
        reflected_claim = sb_chk.eq(tb, sb_chk.fvar(88, tb), sb_chk.fvar(88, tb))
        chk_blob = sb_chk.build_chk(chk_hash, 10_000, [d_true], reflected_claim, b"\x42")
        d_reflected, _ = st.admit_chk(chk_blob)
        self.assertTrue(st.has_thm(d_reflected))
        # §3.4 Step 7: reflected theorems MUST report ALLOWED_AXIOMS (0x07)
        _, refl_axioms = st.thm_canon(d_reflected)
        self.assertEqual(refl_axioms, cr.ALLOWED_AXIOMS)

        # Downstream .holb can reuse reflected theorem via REF_THM and inherits 0x07 axioms
        sb_use = StreamBuilder()
        sb_use.op_ref_thm(d_reflected)
        d_reused, _ = st.admit_holb(sb_use.build_holb())
        self.assertEqual(d_reused, d_reflected)

        # 8. Negative .chk tests
        # Rejecting cert (0x00) -> ERR_REJECT, last_vm.status == VM_REJECT
        sb_c1 = StreamBuilder()
        c1_claim = sb_c1.eq(sb_c1.ty_bool(), sb_c1.fvar(89, sb_c1.ty_bool()), sb_c1.fvar(89, sb_c1.ty_bool()))
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_c1.build_chk(chk_hash, 10_000, [], c1_claim, b"\x00"))
        self.assertEqual(ctx.exception.code, cr.ERR_REJECT)
        self.assertEqual(st.last_vm.status, cr.VM_REJECT)

        # Fallback cert (0x22) -> ERR_REJECT, last_vm.status == VM_FALLBACK
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_c1.build_chk(chk_hash, 10_000, [], c1_claim, b"\x22"))
        self.assertEqual(ctx.exception.code, cr.ERR_REJECT)
        self.assertEqual(st.last_vm.status, cr.VM_FALLBACK)

        # Low fuel (2) -> ERR_REJECT, last_vm.status == VM_OOF
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_c1.build_chk(chk_hash, 2, [], c1_claim, b"\x42"))
        self.assertEqual(ctx.exception.code, cr.ERR_REJECT)
        self.assertEqual(st.last_vm.status, cr.VM_OOF)

        # Fuel > MAX_CHK_FUEL -> ERR_LIMIT
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_c1.build_chk(chk_hash, cr.MAX_CHK_FUEL + 1, [], c1_claim, b"\x42"))
        self.assertEqual(ctx.exception.code, cr.ERR_LIMIT)

        # Unknown checker -> ERR_UNKNOWN
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_c1.build_chk(b"\x99" * 128, 10_000, [], c1_claim, b"\x42"))
        self.assertEqual(ctx.exception.code, cr.ERR_UNKNOWN)

        # Unknown used theorem -> ERR_UNKNOWN
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_c1.build_chk(chk_hash, 10_000, [b"\x77" * 128], c1_claim, b"\x42"))
        self.assertEqual(ctx.exception.code, cr.ERR_UNKNOWN)

        # Non-bool claim -> ERR_TYPE
        sb_nonbool = StreamBuilder()
        nb_claim = sb_nonbool.fvar(0, sb_nonbool.ty_ind())
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_nonbool.build_chk(chk_hash, 10_000, [], nb_claim, b"\x42"))
        self.assertEqual(ctx.exception.code, cr.ERR_TYPE)

        # Open claim (BVar) -> ERR_RULE
        sb_open = StreamBuilder()
        open_claim = sb_open.bvar(0, sb_open.ty_bool())
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_open.build_chk(chk_hash, 10_000, [], open_claim, b"\x42"))
        self.assertEqual(ctx.exception.code, cr.ERR_RULE)

        # Oversized cert (> MAX_CHK_ENV) -> ERR_LIMIT
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_c1.build_chk(chk_hash, 10_000, [], c1_claim, b"\x42" * (cr.MAX_CHK_ENV)))
        self.assertEqual(ctx.exception.code, cr.ERR_LIMIT)

        # ProofOp tag inside .chk or .reg record stream -> ERR_DECODE
        sb_bad_ops = StreamBuilder()
        t_c = sb_bad_ops.tm_true()
        sb_bad_ops.prove_true()  # emits ProofOp 0x20!
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_chk(sb_bad_ops.build_chk(chk_hash, 100, [], t_c, b"\x42"))
        self.assertEqual(ctx.exception.code, cr.ERR_DECODE)
        with self.assertRaises(cr.CoreError) as ctx:
            st.register_checker(sb_bad_ops.build_reg(code, d_sound, 100, [], t_c, b"\x42"))
        self.assertEqual(ctx.exception.code, cr.ERR_DECODE)

        # Odd-length (5-instruction) checker exercises unbalanced ProgTree shape (§3.7)
        odd_code = (
            enc_const(0, 1)
            + enc_const(1, 2)
            + enc_instr(cr.VM_OP_ADD, 2, 0, 1)
            + enc_instr(cr.VM_OP_MOV, 3, 2, 0)
            + enc_halt(cr.VM_ACCEPT)
        )
        d_odd_sound, _ = st.admit_holb(build_soundness_proof_holb(odd_code, ids, prov_def_digest))
        sb_odd_reg = StreamBuilder()
        odd_hash, _ = st.register_checker(
            sb_odd_reg.build_reg(odd_code, d_odd_sound, 100, [], sb_odd_reg.tm_true(), b"")
        )
        self.assertEqual(len(odd_hash), 128)

        # defgraph_digest sensitivity (Rule 3.5a): mutating C_PACK_ENV changes defgraph_digest!
        sb_mut = StreamBuilder()
        tb = sb_mut.ty_bool()
        t_tm = sb_mut.tm_true()
        s_t = sb_mut.prove_true()
        pred_t = sb_mut.abs(tb, t_tm)
        s_wit = sb_mut.op_eq_mp(sb_mut.prove_sym(tb, sb_mut.app(pred_t, t_tm), sb_mut.op_beta(pred_t, t_tm)), s_t)
        for name, ty_ext, abs_ext, rep_ext in [
            ("Bytes", 0x3016_0001, 0x3016_1001, 0x3016_2001),
            ("Prog", 0x3011_0100, 0x3011_1100, 0x3011_2100),
            ("Bv64", 0x3013_0001, 0x3013_1001, 0x3013_2001),
            ("VmRes", 0x3011_0101, 0x3011_1101, 0x3011_2101),
            ("Nat", 0x3016_0002, 0x3016_1002, 0x3016_2002),
            ("Word32", 0x3016_0003, 0x3016_1003, 0x3016_2003),
            ("Nib", 0x3016_0004, 0x3016_1004, 0x3016_2004),
        ]:
            sb_mut.op_def_type(ty_ext, 0, abs_ext, rep_ext, s_wit)
        ty_b = sb_mut.ty_app(0x3016_0001)
        ty_p = sb_mut.ty_app(0x3011_0100)
        ty_bv = sb_mut.ty_app(0x3013_0001)
        ty_vr = sb_mut.ty_app(0x3011_0101)
        ty_n = sb_mut.ty_app(0x3016_0002)
        ty_w = sb_mut.ty_app(0x3016_0003)
        ty_nb = sb_mut.ty_app(0x3016_0004)
        sb_mut.op_def_const(cr.C_PROV_HOLW, 0, sb_mut.abs(ty_b, t_tm))
        sb_mut.op_def_const(cr.C_VM_ACCEPT, 0, sb_mut.app(sb_mut.const(0x3011_1101), t_tm))
        sb_mut.op_def_const(cr.C_VM_RUN_SPEC, 0, sb_mut.abs(ty_p, sb_mut.abs(ty_b, sb_mut.abs(ty_bv, sb_mut.const(cr.C_VM_ACCEPT)))))
        # Mutate C_PACK_ENV from λh p c. h (BVar 2) to λh p c. p (BVar 1)!
        sb_mut.op_def_const(cr.C_PACK_ENV, 0, sb_mut.abs(ty_b, sb_mut.abs(ty_b, sb_mut.abs(ty_b, sb_mut.bvar(1, ty_b)))))
        sb_mut.op_def_const(cr.C_N128, 0, sb_mut.app(sb_mut.const(0x3016_1002), t_tm))
        sb_mut.op_def_const(cr.C_BYTES_LEN, 0, sb_mut.abs(ty_b, sb_mut.const(cr.C_N128)))
        sb_mut.op_def_const(cr.C_PROG_LEAF, 0, sb_mut.abs(ty_w, sb_mut.app(sb_mut.const(0x3011_1100), t_tm)))
        sb_mut.op_def_const(cr.C_PROG_NODE, 0, sb_mut.abs(ty_p, sb_mut.abs(ty_p, sb_mut.bvar(1, ty_p))))
        wb = sb_mut.app(sb_mut.const(0x3016_1003), t_tm)
        for _ in range(8):
            wb = sb_mut.abs(ty_nb, wb)
        sb_mut.op_def_const(cr.C_W32, 0, wb)
        for k in range(16):
            sb_mut.op_def_const(cr.C_NIB_BASE + k, 0, sb_mut.app(sb_mut.const(0x3016_1004), t_tm))
        st_mut = cr.HolState()
        st_mut.admit_holb(sb_mut.build_holb())
        self.assertNotEqual(st_mut.defgraph_digest(), dg)

    def test_encode_pkg_exact_layout(self) -> None:
        st, ids, _, _ = self._setup_state_with_roots()
        # Claim mentions non-builtin const C_N128 (0x3011_0004 : Nat) and C_BYTES_LEN (0x3011_0003 : Bytes -> Nat)
        # Signature must contain sorted non-builtin ctors (Nat, Bytes) and sorted non-builtin consts!
        c_n128 = st.intern_const(st._const_by_ext[cr.C_N128], ())
        c_blen = st.intern_const(st._const_by_ext[cr.C_BYTES_LEN], ())
        ty_bytes = st.intern_ty_app(st._ctor_by_ext[ids["Bytes"]], ())
        claim = st.mk_eq(st.intern_app(c_blen, st.intern_fvar(0, ty_bytes)), c_n128)
        ctx_t = st.mk_true()
        pkg = st.encode_pkg_bytes([ctx_t], claim)

        pos = 0
        n_tyc = struct.unpack_from("<I", pkg, pos)[0]
        pos += 4
        ctors_seen = []
        for _ in range(n_tyc):
            ext, ar = struct.unpack_from("<IH", pkg, pos)
            pos += 6
            ctors_seen.append((ext, ar))
        # Bytes (0x3016_0001) and Nat (0x3016_0002), strictly ascending
        self.assertEqual(ctors_seen, [(ids["Bytes"], 0), (ids["Nat"], 0)])

        n_const = struct.unpack_from("<I", pkg, pos)[0]
        pos += 4
        self.assertEqual(n_const, 2)
        # First const: C_BYTES_LEN (0x3011_0003) < C_N128 (0x3011_0004)
        ext0, ar0 = struct.unpack_from("<IH", pkg, pos)
        pos += 6
        self.assertEqual((ext0, ar0), (cr.C_BYTES_LEN, 0))
        blen_sig_canon = st.canon_type_bytes(st.consts[st._const_by_ext[cr.C_BYTES_LEN]].ty)
        self.assertEqual(pkg[pos : pos + len(blen_sig_canon)], blen_sig_canon)
        pos += len(blen_sig_canon)

        ext1, ar1 = struct.unpack_from("<IH", pkg, pos)
        pos += 6
        self.assertEqual((ext1, ar1), (cr.C_N128, 0))
        n128_sig_canon = st.canon_type_bytes(st.consts[st._const_by_ext[cr.C_N128]].ty)
        self.assertEqual(pkg[pos : pos + len(n128_sig_canon)], n128_sig_canon)
        pos += len(n128_sig_canon)

        n_ctx = struct.unpack_from("<I", pkg, pos)[0]
        pos += 4
        self.assertEqual(n_ctx, 1)
        ctx_canon = st.canon_term_bytes(ctx_t)
        self.assertEqual(pkg[pos : pos + len(ctx_canon)], ctx_canon)
        pos += len(ctx_canon)

        claim_canon = st.canon_term_bytes(claim)
        self.assertEqual(pkg[pos:], claim_canon)


# ============================================================================
# 5. Hostile 16 MiB Deep-Nesting & Billion-Laughs DoS Tests (<= 100 ms)
# ============================================================================


class TestHostileDosGuards(unittest.TestCase):
    def test_oversized_16mib_plus_1_rejected_fast(self) -> None:
        st = cr.HolState()
        blob = b"HOLB\x02\x02\x00\x00" + b"\x00" * (cr.MAX_HOLB_BYTES - 7)
        self.assertEqual(len(blob), cr.MAX_HOLB_BYTES + 1)
        t0 = time.perf_counter()
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_holb(blob)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(ctx.exception.code, cr.ERR_LIMIT)
        self.assertLessEqual(elapsed_ms, 100.0, f"oversized rejection took {elapsed_ms:.2f} ms")

    def test_hostile_16mib_deep_nesting_rejected_under_100ms(self) -> None:
        st = cr.HolState()
        # Construct a 16 MiB .holb blob whose prefix nests 1026 TY_FUN nodes (> MAX_AST_DEPTH=1024),
        # padded to exact 16 MiB! Eager interning aborts at depth 1025 in < 5 ms!
        sb = StreamBuilder()
        cur = sb.ty_bool()
        for _ in range(cr.MAX_AST_DEPTH + 2):
            cur = sb.ty_fun(cur, cur)
        # Compute how many 3-byte TY_VAR padding records bring total size to ~16 MiB
        prefix = bytearray(struct.pack("<4sBBH", cr.MAGIC_HOLB, cr.WIRE_VERSION, cr.WIRE_DIGEST_ALG, 0))
        body_prefix = b"".join(sb.records)
        target_bytes = cr.MAX_HOLB_BYTES
        pad_recs = (target_bytes - 12 - len(body_prefix)) // 3
        total_recs = len(sb.records) + pad_recs
        # Cap at MAX_RECORDS if needed, pad with 9-byte TM_FVAR records so total <= MAX_RECORDS & == 16 MiB
        if total_recs > cr.MAX_RECORDS:
            pad_rec = struct.pack("<BII", cr.TM_FVAR, 0, 0)  # 9 bytes
            pad_recs = (target_bytes - 12 - len(body_prefix)) // 9
            total_recs = len(sb.records) + pad_recs
        else:
            pad_rec = struct.pack("<BH", cr.TY_VAR, 0)  # 3 bytes
        blob = bytes(prefix) + struct.pack("<I", total_recs) + body_prefix + (pad_rec * pad_recs)
        self.assertLessEqual(len(blob), cr.MAX_HOLB_BYTES)
        self.assertGreater(len(blob), 15 * 1024 * 1024)

        t0 = time.perf_counter()
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_holb(blob)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(ctx.exception.code, cr.ERR_LIMIT)
        self.assertLessEqual(elapsed_ms, 100.0, f"16 MiB deep-nesting took {elapsed_ms:.2f} ms")

    def test_billion_laughs_dag_rejected_under_100ms(self) -> None:
        st = cr.HolState()
        # 30-level binary DAG of (f x x) -> 2^30 leaves (> 1 billion leaves), depth only 34 <= 1024!
        sb = StreamBuilder()
        tb = sb.ty_bool()
        op_ty = sb.ty_fun(tb, sb.ty_fun(tb, tb))
        op_f = sb.fvar(0, op_ty)
        cur = sb.fvar(1, tb)
        for _ in range(30):
            cur = sb.app(sb.app(op_f, cur), cur)
        sb.op_refl(cur)
        blob = sb.build_holb()
        self.assertLess(len(blob), 1024)  # tiny < 1 KiB bomb expanding to > 10 GiB!

        t0 = time.perf_counter()
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_holb(blob)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(ctx.exception.code, cr.ERR_LIMIT)
        self.assertLessEqual(elapsed_ms, 100.0, f"billion-laughs DAG took {elapsed_ms:.2f} ms")

        # Conversely, a huge unused DAG node in the pool that is NOT hashed in final concl MUST succeed!
        sb_unused = StreamBuilder()
        tb = sb_unused.ty_bool()
        op_ty = sb_unused.ty_fun(tb, sb_unused.ty_fun(tb, tb))
        op_f = sb_unused.fvar(0, op_ty)
        cur = sb_unused.fvar(1, tb)
        for _ in range(30):
            cur = sb_unused.app(sb_unused.app(op_f, cur), cur)
        sb_unused.prove_true()  # final concl is tiny `T`
        d, _ = st.admit_holb(sb_unused.build_holb())
        self.assertTrue(st.has_thm(d))


# ============================================================================
# 6. Simulated Hash-Collision Injection Tests (All 4 Guards in §4.6)
# ============================================================================


class TestHashCollisionGuards(unittest.TestCase):
    def test_all_four_collision_guards(self) -> None:
        # Weak colliding hash function: returns a constant 128-byte digest per tag!
        def colliding_hash(tag: bytes, payload: bytes) -> bytes:
            if tag == cr.TAG_THM:
                return b"\x11" * 128
            if tag == cr.TAG_PROG:
                return b"\x22" * 128
            return cr.hv2(tag, payload)

        # Guard 1: Theorem AST collision guard (.holb, DEF_CONST, DEF_TYPE, .chk)
        st = cr.HolState(hash_fn=colliding_hash)
        sb1 = StreamBuilder()
        sb1.op_refl(sb1.fvar(1, sb1.ty_bool()))
        d1, _ = st.admit_holb(sb1.build_holb())

        # Re-admitting IDENTICAL theorem succeeds idempotently
        d1_again, _ = st.admit_holb(sb1.build_holb())
        self.assertEqual(d1_again, d1)

        # Admitting DISTINCT theorem with same digest -> ERR_HASH_COLLISION
        sb2 = StreamBuilder()
        sb2.op_refl(sb2.fvar(2, sb2.ty_bool()))
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_holb(sb2.build_holb())
        self.assertEqual(ctx.exception.code, cr.ERR_HASH_COLLISION)

        # DEF_CONST colliding with existing theorem -> ERR_HASH_COLLISION + rollback
        sb_dc = StreamBuilder()
        sb_dc.op_def_const(0x6000_0001, 0, sb_dc.tm_true())
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_holb(sb_dc.build_holb())
        self.assertEqual(ctx.exception.code, cr.ERR_HASH_COLLISION)
        self.assertNotIn(0x6000_0001, st._const_by_ext)

        # DEF_TYPE colliding with existing theorem -> ERR_HASH_COLLISION + rollback
        sb_dt = StreamBuilder()
        tb = sb_dt.ty_bool()
        t_tm = sb_dt.tm_true()
        pred = sb_dt.abs(tb, t_tm)
        s_wit = sb_dt.op_eq_mp(sb_dt.prove_sym(tb, sb_dt.app(pred, t_tm), sb_dt.op_beta(pred, t_tm)), sb_dt.prove_true())
        sb_dt.op_def_type(0x6000_0010, 0, 0x6000_0011, 0x6000_0012, s_wit)
        with self.assertRaises(cr.CoreError) as ctx:
            st.admit_holb(sb_dt.build_holb())
        self.assertEqual(ctx.exception.code, cr.ERR_HASH_COLLISION)
        self.assertNotIn(0x6000_0010, st._ctor_by_ext)

        # .chk colliding with existing theorem -> ERR_HASH_COLLISION
        # Use a hash_fn that collides ONLY on two specific claims (leaves roots & sound_thm distinct)
        holbs_c, ids_c = build_reflection_env_holbs()
        st_probe_c = cr.HolState()
        for h in holbs_c:
            st_probe_c.admit_holb(h)
        dg_c = st_probe_c.defgraph_digest()
        c_claim_a = st_probe_c.canon_term_bytes(
            st_probe_c.mk_eq(st_probe_c.intern_fvar(501, st_probe_c.ty_bool), st_probe_c.intern_fvar(501, st_probe_c.ty_bool))
        )
        c_claim_b = st_probe_c.canon_term_bytes(
            st_probe_c.mk_eq(st_probe_c.intern_fvar(502, st_probe_c.ty_bool), st_probe_c.intern_fvar(502, st_probe_c.ty_bool))
        )
        def colliding_chk_thm_hash(tag: bytes, payload: bytes) -> bytes:
            if tag == cr.TAG_THM and payload in (c_claim_a, c_claim_b):
                return b"\x55" * 128
            return cr.hv2(tag, payload)

        st_chk_col = cr.HolState(pin_override=dg_c, hash_fn=colliding_chk_thm_hash)
        for h in holbs_c:
            st_chk_col.admit_holb(h)
        p_idx_c = st_chk_col._const_by_ext[cr.C_PROV_HOLW]
        p_def_c = st_chk_col.hash_thm_concl(
            st_chk_col.mk_eq(st_chk_col.intern_const(p_idx_c, ()), st_chk_col.consts[p_idx_c].rhs)
        )
        code_acc = enc_halt(cr.VM_ACCEPT)
        d_sc, _ = st_chk_col.admit_holb(build_soundness_proof_holb(code_acc, ids_c, p_def_c))
        sb_rc = StreamBuilder()
        h_acc, _ = st_chk_col.register_checker(sb_rc.build_reg(code_acc, d_sc, 100, [], sb_rc.tm_true(), b""))
        sb_ca = StreamBuilder()
        ca = sb_ca.eq(sb_ca.ty_bool(), sb_ca.fvar(501, sb_ca.ty_bool()), sb_ca.fvar(501, sb_ca.ty_bool()))
        st_chk_col.admit_chk(sb_ca.build_chk(h_acc, 100, [], ca, b""))
        sb_cb = StreamBuilder()
        cb = sb_cb.eq(sb_cb.ty_bool(), sb_cb.fvar(502, sb_cb.ty_bool()), sb_cb.fvar(502, sb_cb.ty_bool()))
        with self.assertRaises(cr.CoreError) as ctx:
            st_chk_col.admit_chk(sb_cb.build_chk(h_acc, 100, [], cb, b""))
        self.assertEqual(ctx.exception.code, cr.ERR_HASH_COLLISION)

        # Guard 2: Checker bytecode collision guard
        # Use real TAG_THM so roots/sound_thm work, but colliding TAG_PROG!
        def colliding_prog_hash(tag: bytes, payload: bytes) -> bytes:
            if tag == cr.TAG_PROG:
                return b"\x33" * 128
            return cr.hv2(tag, payload)

        holbs, ids = build_reflection_env_holbs()
        st_tmp = cr.HolState(hash_fn=colliding_prog_hash)
        for h in holbs:
            st_tmp.admit_holb(h)
        dg = st_tmp.defgraph_digest()
        st_chk = cr.HolState(pin_override=dg, hash_fn=colliding_prog_hash)
        for h in holbs:
            st_chk.admit_holb(h)
        prov_idx = st_chk._const_by_ext[cr.C_PROV_HOLW]
        prov_def_d = st_chk.hash_thm_concl(
            st_chk.mk_eq(st_chk.intern_const(prov_idx, ()), st_chk.consts[prov_idx].rhs)
        )

        code1 = enc_halt(cr.VM_ACCEPT)
        code2 = enc_const(0, 1) + enc_halt(cr.VM_ACCEPT)  # distinct bytecode, same colliding TAG_PROG!
        d_s1, _ = st_chk.admit_holb(build_soundness_proof_holb(code1, ids, prov_def_d))
        d_s2, _ = st_chk.admit_holb(build_soundness_proof_holb(code2, ids, prov_def_d))
        sb_w = StreamBuilder()
        w_c = sb_w.tm_true()
        st_chk.register_checker(sb_w.build_reg(code1, d_s1, 100, [], w_c, b""))
        with self.assertRaises(cr.CoreError) as ctx:
            st_chk.register_checker(sb_w.build_reg(code2, d_s2, 100, [], w_c, b""))
        self.assertEqual(ctx.exception.code, cr.ERR_HASH_COLLISION)

        # Guard 3: CAS blob byte guard (put & get)
        def colliding_holb_hash(tag: bytes, payload: bytes) -> bytes:
            if tag == cr.TAG_HOLB:
                return b"\x44" * 128
            return cr.hv2(tag, payload)

        with tempfile.TemporaryDirectory() as td:
            blob_a = sb1.build_holb()
            blob_b = sb2.build_holb()
            d_a = cr.cas_put_blob(td, cr.LEDGER_KIND_HOLB, blob_a, hash_fn=colliding_holb_hash)
            # Identical bytes put is idempotent
            self.assertEqual(cr.cas_put_blob(td, cr.LEDGER_KIND_HOLB, blob_a, hash_fn=colliding_holb_hash), d_a)
            # Distinct bytes at same CAS path -> ERR_HASH_COLLISION
            with self.assertRaises(cr.CoreError) as ctx:
                cr.cas_put_blob(td, cr.LEDGER_KIND_HOLB, blob_b, hash_fn=colliding_holb_hash)
            self.assertEqual(ctx.exception.code, cr.ERR_HASH_COLLISION)

            # Tampered blob on disk (real SHA-512+SHA3-512 hash) -> cas_get_blob raises ERR_HASH_COLLISION
            d_real = cr.cas_put_blob(td, cr.LEDGER_KIND_HOLB, blob_a)
            p_real = cr.cas_blob_path(td, cr.LEDGER_KIND_HOLB, d_real)
            with open(p_real, "wb") as f:
                f.write(blob_b)
            with self.assertRaises(cr.CoreError) as ctx:
                cr.cas_get_blob(td, cr.LEDGER_KIND_HOLB, d_real)
            self.assertEqual(ctx.exception.code, cr.ERR_HASH_COLLISION)

        # Guard 4: Ledger replay guard -> ERR_LEDGER (distinct from ERR_HASH_COLLISION)
        st_l = cr.HolState()
        d_ok, rec_ok = st_l.admit_holb(sb1.build_holb())

        # Wrong blob for record -> ERR_LEDGER
        st_r = cr.HolState()
        with self.assertRaises(cr.CoreError) as ctx:
            st_r.replay_record(rec_ok, sb2.build_holb())
        self.assertEqual(ctx.exception.code, cr.ERR_LEDGER)

        # Tampered result_digest in record -> ERR_LEDGER (and rolled back!)
        bad_rec = rec_ok[:144] + bytes((rec_ok[144] ^ 0xFF,)) + rec_ok[145:]
        with self.assertRaises(cr.CoreError) as ctx:
            st_r.replay_record(bad_rec, sb1.build_holb())
        self.assertEqual(ctx.exception.code, cr.ERR_LEDGER)
        self.assertFalse(st_r.has_thm(d_ok))
        self.assertEqual(st_r.n_ledger, 0)


# ============================================================================
# 7. End-to-End CAS Directory & Live CLI Tests
# ============================================================================


class TestCasAndCliEndToEnd(unittest.TestCase):
    def test_live_cli_replay_and_has_thm(self) -> None:
        script = os.path.join(os.path.dirname(os.path.abspath(__file__)), "holw_cleanroom.py")

        # 1. Pure .holb CAS works WITHOUT --pin-override
        with tempfile.TemporaryDirectory() as cas_dir:
            st = cr.HolState()
            sb1 = StreamBuilder()
            sb1.prove_true()
            b1 = sb1.build_holb()
            d1, r1 = st.admit_holb(b1)

            sb2 = StreamBuilder()
            sb2.op_axiom(0)
            b2 = sb2.build_holb()
            d2, r2 = st.admit_holb(b2)

            cr.cas_put_blob(cas_dir, cr.LEDGER_KIND_HOLB, b1)
            cr.cas_put_blob(cas_dir, cr.LEDGER_KIND_HOLB, b2)
            with open(os.path.join(cas_dir, "v2", "ledger.bin"), "wb") as f:
                f.write(r1 + r2)

            # Verify exact CAS layout: v2/<2hex>/<126hex>.holb (filename 131 bytes <= 255)
            p1 = cr.cas_blob_path(cas_dir, cr.LEDGER_KIND_HOLB, cr.hv2(cr.TAG_HOLB, b1))
            self.assertTrue(os.path.isfile(p1))
            self.assertEqual(len(os.path.basename(p1)), 126 + 5)

            exp_tip, exp_n = st.tip_info()
            proc = subprocess.run(
                [sys.executable, "-B", script, "replay", "--cas", cas_dir],
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(proc.stdout.strip(), f"tip {exp_tip.hex()} entries {exp_n}")

            # has-thm admitted -> exit 0
            p_yes = subprocess.run(
                [sys.executable, "-B", script, "has-thm", "--cas", cas_dir, d2.hex()],
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_yes.returncode, 0, p_yes.stderr)

            # has-thm absent -> exit 1
            p_no = subprocess.run(
                [sys.executable, "-B", script, "has-thm", "--cas", cas_dir, "00" * 128],
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_no.returncode, 1)

            # has-thm malformed digest -> exit 2
            p_bad = subprocess.run(
                [sys.executable, "-B", script, "has-thm", "--cas", cas_dir, "not-a-digest"],
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_bad.returncode, 2)

            # Tamper with 1 byte of CAS blob -> replay exits non-zero (ERR_HASH_COLLISION), has-thm exits 2
            with open(p1, "r+b") as f:
                f.seek(0)
                f.write(b"X")
            p_tamper = subprocess.run(
                [sys.executable, "-B", script, "replay", "--cas", cas_dir],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(p_tamper.returncode, 0)
            self.assertIn("ERR_HASH_COLLISION", p_tamper.stderr)

            p_tamper_has = subprocess.run(
                [sys.executable, "-B", script, "has-thm", "--cas", cas_dir, d1.hex()],
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_tamper_has.returncode, 2)

        # 2. Full .holb + .reg + .chk + .holb(REF_THM) CAS with --pin-override
        with tempfile.TemporaryDirectory() as cas_dir:
            holbs, ids = build_reflection_env_holbs()
            st_probe = cr.HolState()
            for h in holbs:
                st_probe.admit_holb(h)
            dg = st_probe.defgraph_digest()

            st = cr.HolState(pin_override=dg)
            ledger_recs: List[bytes] = []
            for h in holbs:
                _, rec = st.admit_holb(h)
                cr.cas_put_blob(cas_dir, cr.LEDGER_KIND_HOLB, h)
                ledger_recs.append(rec)

            prov_idx = st._const_by_ext[cr.C_PROV_HOLW]
            prov_def_d = st.hash_thm_concl(
                st.mk_eq(st.intern_const(prov_idx, ()), st.consts[prov_idx].rhs)
            )
            code = enc_halt(cr.VM_ACCEPT)
            sound_holb = build_soundness_proof_holb(code, ids, prov_def_d)
            d_sound, r_sound = st.admit_holb(sound_holb)
            cr.cas_put_blob(cas_dir, cr.LEDGER_KIND_HOLB, sound_holb)
            ledger_recs.append(r_sound)

            sb_reg = StreamBuilder()
            reg_blob = sb_reg.build_reg(code, d_sound, 100, [], sb_reg.tm_true(), b"")
            chk_hash, r_reg = st.register_checker(reg_blob)
            cr.cas_put_blob(cas_dir, cr.LEDGER_KIND_REG, reg_blob)
            ledger_recs.append(r_reg)

            sb_chk = StreamBuilder()
            tb = sb_chk.ty_bool()
            claim = sb_chk.eq(tb, sb_chk.fvar(123, tb), sb_chk.fvar(123, tb))
            chk_blob = sb_chk.build_chk(chk_hash, 100, [], claim, b"")
            d_chk, r_chk = st.admit_chk(chk_blob)
            cr.cas_put_blob(cas_dir, cr.LEDGER_KIND_CHK, chk_blob)
            ledger_recs.append(r_chk)

            with open(os.path.join(cas_dir, "v2", "ledger.bin"), "wb") as f:
                for rec in ledger_recs:
                    f.write(rec)

            # Without --pin-override -> MUST FAIL with ERR_PIN (default PIN_REFLECT_DEFGRAPH enforced!)
            p_nopin = subprocess.run(
                [sys.executable, "-B", script, "replay", "--cas", cas_dir],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(p_nopin.returncode, 0)
            self.assertIn("ERR_PIN", p_nopin.stderr)

            # With --pin-override -> MUST SUCCEED with exact tip & entries
            exp_tip, exp_n = st.tip_info()
            p_ok = subprocess.run(
                [sys.executable, "-B", script, "replay", "--cas", cas_dir, "--pin-override", dg.hex()],
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_ok.returncode, 0, p_ok.stderr)
            self.assertEqual(p_ok.stdout.strip(), f"tip {exp_tip.hex()} entries {exp_n}")

            # has-thm on reflected theorem -> exit 0
            p_has = subprocess.run(
                [sys.executable, "-B", script, "has-thm", "--cas", cas_dir, d_chk.hex(), "--pin-override", dg.hex()],
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_has.returncode, 0, p_has.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
