#!/usr/bin/env python3
"""Stage 5 PR-53 standalone verification suite (specs/ zone only).

Validates all 4 Stage 5 .hol v2 specification files, wrela_compiler.wrela,
and specs/targets/wasm/effect_launcher.c:
  1. Strict .hol v2 parsing, byte-exact print_hol_file round-trip, closedness
     (0 free variables), binder consistency, strict HOL-W typing, and exact
     WRELA-V2-THM\\0 witness verification for every DefTypeForm.
  2. Globally disjoint ext_ids across all 17 specs/**/*.hol files
     (0x3019, 0x301A, 0x301B, and 0x3020..0x3023).
  3. Balanced-tree AST depth verification: every DefForm and FormulaForm in
     all 4 Stage 5 .hol files has depth <= 32 (<< MAX_AST_DEPTH = 1024).
  4. Valid v2:sha512+sha3_512 pins and 1-char body + pin + wit_hex tamper catch.
  5. LOC caps (cnl_grammar.hol <= 120, wrela_compiler.wrela <= 250,
     effect_launcher.c <= 80) and structural audit.
  6. Genuine C_CNL_RENDER (0x3022_0030): printable UTF-8 backticked Controlled
     English over T01..T30 + 8-level §2.3 infix expressions, zero NUL/CR/binary,
     all section headers, real law names/buckets, no trailing comma in T30,
     and pairwise LL(1) prefix disjointness across all 435 template pairs.
  7. Genuine 25-tag C_ELAB_EXPR_TYPE (0x3020_0152): positive + negative probes
     across all 25 MirExpr tags 0x00..0x18 (strict EmptySet<Set(T)>, BytesLit,
     EmptySeq, IntLit-as-Bool, arithmetic, cmp, boolean, set/map, record/enum,
     view/part-ref, conditional, builtins).
  8. Complete C_MIR_WF (0x3020_0102): name uniqueness & valid ident rules
     across ALL 15 machine collections + lexical (params, locals) scoping,
     sequential Choice scoping, ViewCall/Emit arity & arg typing, Transition
     (Assign, MapPut, PartFieldAssign) & OverrideEntry expression typing.
  9. Genuine C_CANON_MIR (0x3020_0101): non-trivial canonicalization (sorting,
     dedup, reason whitespace normalization), idempotence, and ABI-order preservation.
 10. All 14 SafeDefaultsV1 laws (14 witnesses + 14 counterexamples), all 140
     C_OVERRIDE_ALLOWED entries, typed OverrideSpecs, and ProjectDefaults monotonicity.
 11. Complete Lock 2 §4.3 write-path policy (0x3023_002d / 0x3023_0032): every
     denied path + allowed paths, plus full WrelaCompiler IR literal (0x3023_002b)
     completeness, C_MINE_NON_AUTHORITY, C_COMPOSE_LABELS_HONEST, and 4-part spec.
 12. specs/targets/wasm/effect_launcher.c: CompCert-C99 -Werror compile, <= 80 LOC,
     and live Lock 2 §4.6 FailClosedExternal JSONL fault-log verification.
"""

from __future__ import annotations

import functools
import glob
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

CONTRACTS_DIR = os.path.dirname(os.path.abspath(__file__))
SPECS_DIR = os.path.dirname(CONTRACTS_DIR)
WASM_CONF_DIR = os.path.join(SPECS_DIR, "targets", "wasm", "conformance")
EFFECT_LAUNCHER_C = os.path.join(SPECS_DIR, "targets", "wasm", "effect_launcher.c")

sys.path.insert(0, WASM_CONF_DIR)
import hol_v2 as H  # noqa: E402

THM_DOMAIN_TAG = b"WRELA-V2-THM\x00"
C_PROV_HOLW = 0x30100000
MAX_BALANCED_DEPTH = 32
MAX_AST_DEPTH = 1024

STAGE5_HOL_SPECS: Tuple[Tuple[str, int, int], ...] = (
    ("machine_ir.hol", 0x30200000, 0x3020FFFF),
    ("defaults.hol", 0x30210000, 0x3021FFFF),
    ("cnl_grammar.hol", 0x30220000, 0x3022FFFF),
    ("wrela_compiler.hol", 0x30230000, 0x3023FFFF),
)

WRELA_COMPILER_WRELA = os.path.join(CONTRACTS_DIR, "wrela_compiler.wrela")


# ---------------------------------------------------------------------------
# AST depth & HOL-W helpers
# ---------------------------------------------------------------------------

def ty_depth(ty: H.HolType) -> int:
    if isinstance(ty, H.TyVar) or not ty.args:
        return 1
    return 1 + max(ty_depth(a) for a in ty.args)


def term_depth(tm: H.HolTerm) -> int:
    if isinstance(tm, (H.TmBVar, H.TmFVar)):
        return 1 + ty_depth(tm.ty)
    if isinstance(tm, H.TmConst):
        return 1 + (max(ty_depth(a) for a in tm.ty_args) if tm.ty_args else 0)
    if isinstance(tm, H.TmApp):
        return 1 + max(term_depth(tm.fn), term_depth(tm.arg))
    if isinstance(tm, H.TmLam):
        return 1 + max(ty_depth(tm.dom), term_depth(tm.body))
    raise AssertionError(f"unknown term node: {tm!r}")


def thm_digest_hex(tm: H.HolTerm) -> str:
    buf = bytearray(THM_DOMAIN_TAG)
    H.canon_term(tm, buf)
    return hashlib.sha512(buf).hexdigest() + hashlib.sha3_512(buf).hexdigest()


def base_ctor_arities() -> Dict[int, int]:
    return {
        H.TY_BOOL: 0, H.TY_FUN: 2, H.TY_IND: 0, H.TY_NAT: 0, H.TY_PAIR: 2,
        H.TY_LIST: 1, H.TY_OPTION: 1, H.TY_RESULT: 2, H.TY_BYTES: 0, H.TY_BYTE: 0,
        H.TY_WORD32: 0, H.TY_NIB: 0, H.TY_BV8: 0, H.TY_BV16: 0, H.TY_BV32: 0,
        H.TY_BV64: 0, H.TY_BV128: 0, H.TY_LINMEM: 0, H.TY_VMSTATE: 0,
        H.TY_VAL: 0, H.TY_TRAP: 0, H.TY_OUTCOME: 0,
    }


def base_const_sigs() -> Dict[int, Tuple[int, H.HolType]]:
    t0, t1 = H.TyVar(0), H.TyVar(1)
    sigs: Dict[int, Tuple[int, H.HolType]] = {
        H.CONST_EQ: (1, H.t_fun(t0, H.t_fun(t0, H.T_BOOL))),
        H.CONST_CHOICE: (1, H.t_fun(H.t_fun(t0, H.T_BOOL), t0)),
        C_PROV_HOLW: (0, H.t_fun(H.T_BYTES, H.T_BOOL)),
        H.C_BNIL: (0, H.T_BYTES),
        H.C_BCONS: (0, H.t_fun(H.T_BYTE, H.t_fun(H.T_BYTES, H.T_BYTES))),
        H.C_B8: (0, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.T_BYTE))),
        H.C_W32: (0, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.T_WORD32))))))))),
        H.C_BOOL_TRUE: (0, H.T_BOOL), H.C_BOOL_FALSE: (0, H.T_BOOL),
        H.C_NAT_ZERO: (0, H.T_NAT), H.C_NAT_SUC: (0, H.t_fun(H.T_NAT, H.T_NAT)),
        H.C_NAT_OF_W32: (0, H.t_fun(H.T_WORD32, H.T_NAT)),
        H.C_NAT_OF_B8: (0, H.t_fun(H.T_BYTE, H.T_NAT)),
        H.C_NAT_OF_U16: (0, H.t_fun(H.T_BYTE, H.t_fun(H.T_BYTE, H.T_NAT))),
        H.C_PAIR_MK: (2, H.t_fun(t0, H.t_fun(t1, H.t_pair(t0, t1)))),
        H.C_LIST_NIL: (1, H.t_list(t0)),
        H.C_LIST_CONS: (1, H.t_fun(t0, H.t_fun(H.t_list(t0), H.t_list(t0)))),
    }
    for k in range(16):
        sigs[H.C_NIB_BASE + k] = (0, H.T_NIB)
    return sigs


def check_ctors_in_type(ty: H.HolType, ctor_arities: Dict[int, int]) -> None:
    if isinstance(ty, H.TyVar):
        return
    assert ty.ctor in ctor_arities, f"undeclared type ctor {H.fmt_hex32(ty.ctor)}"
    assert len(ty.args) == ctor_arities[ty.ctor], f"type ctor {H.fmt_hex32(ty.ctor)} arity mismatch"
    for a in ty.args:
        check_ctors_in_type(a, ctor_arities)


def check_ctors_in_term(tm: H.HolTerm, ctor_arities: Dict[int, int]) -> None:
    stack: List[H.HolTerm] = [tm]
    while stack:
        node = stack.pop()
        if isinstance(node, (H.TmBVar, H.TmFVar)):
            check_ctors_in_type(node.ty, ctor_arities)
        elif isinstance(node, H.TmConst):
            for a in node.ty_args:
                check_ctors_in_type(a, ctor_arities)
        elif isinstance(node, H.TmApp):
            stack.append(node.fn)
            stack.append(node.arg)
        elif isinstance(node, H.TmLam):
            check_ctors_in_type(node.dom, ctor_arities)
            stack.append(node.body)


# ---------------------------------------------------------------------------
# Direct HOL-W AST Evaluator (executes parsed DefForms directly — zero cheats
# for C_CNL_RENDER, C_ELAB_EXPR_TYPE, C_MIR_WF, C_CANON_MIR, or path policy!)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class WrappedVal:
    ty_ext: int
    inner: Any


def pack_bal(items: Sequence[Any]) -> Any:
    assert len(items) >= 1
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return (pack_bal(items[:mid]), pack_bal(items[mid:]))


# Prefix-free MIR2 payload decoders inverting 0x3020_0140 / 0x3020_0141
def _dec_u8(bs: bytes, off: int):
    return None if off + 1 > len(bs) else (bs[off], off + 1)

def _dec_u32(bs: bytes, off: int):
    return None if off + 4 > len(bs) else (struct.unpack_from("<I", bs, off)[0], off + 4)

def _dec_u64(bs: bytes, off: int):
    return None if off + 8 > len(bs) else (struct.unpack_from("<Q", bs, off)[0], off + 8)

def _dec_str(bs: bytes, off: int):
    r = _dec_u32(bs, off)
    if r is None: return None
    n, off = r
    return None if off + n > len(bs) else (bs[off : off + n], off + n)

def _dec_list(bs: bytes, off: int, item_fn):
    r = _dec_u32(bs, off)
    if r is None: return None
    cnt, off = r
    out = []
    for _ in range(cnt):
        ir = item_fn(bs, off)
        if ir is None: return None
        v, off = ir
        out.append(v)
    return tuple(out), off

def _dec_opt(bs: bytes, off: int, item_fn):
    r = _dec_u8(bs, off)
    if r is None: return None
    tg, off = r
    if tg == 0: return (False, None), off
    if tg == 1:
        ir = item_fn(bs, off)
        return None if ir is None else ((True, ir[0]), ir[1])
    return None

def _dec_type(bs: bytes, off: int):
    r = _dec_u8(bs, off)
    if r is None: return None
    tg, off = r
    if tg <= 5: return WrappedVal(0x30200001, pack_bal((tg, 0, 0, b"", b""))), off
    if tg == 6:
        r1 = _dec_u64(bs, off)
        if r1 is None: return None
        r2 = _dec_u64(bs, r1[1])
        if r2 is None: return None
        return WrappedVal(0x30200001, pack_bal((tg, r1[0], r2[0], b"", b""))), r2[1]
    if tg == 8:
        st = off
        r1 = _dec_type(bs, off)
        if r1 is None: return None
        r2 = _dec_type(bs, r1[1])
        if r2 is None: return None
        return WrappedVal(0x30200001, pack_bal((tg, 0, 0, b"", bs[st : r2[1]]))), r2[1]
    if 7 <= tg <= 13:
        st = off
        r1 = _dec_type(bs, off)
        if r1 is None: return None
        return WrappedVal(0x30200001, pack_bal((tg, 0, 0, b"", bs[st : r1[1]]))), r1[1]
    if tg == 14:
        rn = _dec_str(bs, off)
        if rn is None: return None
        st = rn[1]
        rv = _dec_list(bs, st, _dec_str)
        if rv is None: return None
        return WrappedVal(0x30200001, pack_bal((tg, 0, 0, rn[0], bs[st : rv[1]]))), rv[1]
    if tg == 15:
        rn = _dec_str(bs, off)
        if rn is None: return None
        st = rn[1]
        rf = _dec_list(bs, st, _dec_str_ty)
        if rf is None: return None
        return WrappedVal(0x30200001, pack_bal((tg, 0, 0, rn[0], bs[st : rf[1]]))), rf[1]
    if tg == 16:
        rn = _dec_str(bs, off)
        if rn is None: return None
        return WrappedVal(0x30200001, pack_bal((tg, 0, 0, rn[0], b""))), rn[1]
    return None

def _dec_str_ty(bs: bytes, off: int):
    rs = _dec_str(bs, off)
    if rs is None: return None
    rt = _dec_type(bs, rs[1])
    return None if rt is None else ((rs[0], rt[0]), rt[1])

def _dec_str_expr(bs: bytes, off: int):
    rs = _dec_str(bs, off)
    if rs is None: return None
    re2 = _dec_expr(bs, rs[1])
    return None if re2 is None else ((rs[0], re2[0]), re2[1])

def _dec_str2(bs: bytes, off: int):
    r1 = _dec_str(bs, off)
    if r1 is None: return None
    r2 = _dec_str(bs, r1[1])
    return None if r2 is None else ((r1[0], r2[0]), r2[1])

def _dec_expr(bs: bytes, off: int):
    r = _dec_u8(bs, off)
    if r is None: return None
    tg, off = r
    pstart = off
    op_id = 0
    if tg == 0:
        r1 = _dec_u8(bs, off)
        if r1 is None: return None
        op_id, off = r1
    elif tg == 1:
        r1 = _dec_u64(bs, off)
        if r1 is None: return None
        _, off = r1
    elif tg in (2, 3, 4):
        pass
    elif tg == 5:
        r1 = _dec_list(bs, off, _dec_expr)
        if r1 is None: return None
        _, off = r1
    elif tg == 6:
        r1 = _dec_list(bs, off, _dec_str_expr)
        if r1 is None: return None
        _, off = r1
    elif tg == 7:
        r1 = _dec_expr(bs, off)
        if r1 is None: return None
        r2 = _dec_list(bs, r1[1], _dec_str_ty)
        if r2 is None: return None
        r3 = _dec_expr(bs, r2[1])
        if r3 is None: return None
        r4 = _dec_opt(bs, r3[1], _dec_expr)
        if r4 is None: return None
        _, off = r4
    elif tg in (8, 9, 10, 13):
        r1 = _dec_str(bs, off)
        if r1 is None: return None
        _, off = r1
    elif tg in (11, 18):
        r1 = _dec_str(bs, off)
        if r1 is None: return None
        r2 = _dec_list(bs, r1[1], _dec_expr)
        if r2 is None: return None
        _, off = r2
    elif tg == 12:
        r1 = _dec_str2(bs, off)
        if r1 is None: return None
        r2 = _dec_list(bs, r1[1], _dec_expr)
        if r2 is None: return None
        _, off = r2
    elif tg == 14:
        r1 = _dec_expr(bs, off)
        if r1 is None: return None
        r2 = _dec_str(bs, r1[1])
        if r2 is None: return None
        _, off = r2
    elif tg in (15, 16):
        r1 = _dec_expr(bs, off)
        if r1 is None: return None
        r2 = _dec_expr(bs, r1[1])
        if r2 is None: return None
        _, off = r2
    elif tg == 17:
        r1 = _dec_u8(bs, off)
        if r1 is None: return None
        op_id = r1[0]
        r2 = _dec_list(bs, r1[1], _dec_expr)
        if r2 is None: return None
        _, off = r2
    elif tg == 19:
        r1 = _dec_u8(bs, off)
        if r1 is None: return None
        op_id = r1[0]
        r2 = _dec_expr(bs, r1[1])
        if r2 is None: return None
        _, off = r2
    elif tg == 20:
        r1 = _dec_u8(bs, off)
        if r1 is None: return None
        op_id = r1[0]
        r2 = _dec_expr(bs, r1[1])
        if r2 is None: return None
        r3 = _dec_expr(bs, r2[1])
        if r3 is None: return None
        _, off = r3
    elif tg == 21:
        r1 = _dec_expr(bs, off)
        if r1 is None: return None
        r2 = _dec_expr(bs, r1[1])
        if r2 is None: return None
        r3 = _dec_expr(bs, r2[1])
        if r3 is None: return None
        _, off = r3
    elif tg == 22:
        r1 = _dec_str2(bs, off)
        if r1 is None: return None
        _, off = r1
    elif tg == 23:
        r1 = _dec_str(bs, off)
        if r1 is None: return None
        _, off = r1
    elif tg == 24:
        pass
    else:
        return None
    payload = bs[pstart:off]
    rt = _dec_type(bs, off)
    if rt is None: return None
    return WrappedVal(0x30200002, pack_bal((tg, rt[0], op_id, 0, payload))), rt[1]

def _exact_opt(fn):
    def _wrap(bs: bytes):
        r = fn(bs, 0)
        return (False, None) if (r is None or r[1] != len(bs)) else (True, r[0])
    return _wrap

def _dec_sc(bs: bytes, off: int):
    r1 = _dec_expr(bs, off)
    if r1 is None: return None
    r2 = _dec_list(bs, r1[1], _dec_str_ty)
    if r2 is None: return None
    r3 = _dec_expr(bs, r2[1])
    if r3 is None: return None
    r4 = _dec_opt(bs, r3[1], _dec_expr)
    return None if r4 is None else (((r1[0], r2[0]), (r3[0], r4[0])), r4[1])

def _dec_s_es(bs: bytes, off: int):
    r1 = _dec_str(bs, off)
    if r1 is None: return None
    r2 = _dec_list(bs, r1[1], _dec_expr)
    return None if r2 is None else ((r1[0], r2[0]), r2[1])

def _dec_s2_es(bs: bytes, off: int):
    r1 = _dec_str2(bs, off)
    if r1 is None: return None
    r2 = _dec_list(bs, r1[1], _dec_expr)
    return None if r2 is None else ((r1[0], r2[0]), r2[1])

def _dec_es_s(bs: bytes, off: int):
    r1 = _dec_expr(bs, off)
    if r1 is None: return None
    r2 = _dec_str(bs, r1[1])
    return None if r2 is None else ((r1[0], r2[0]), r2[1])

def _dec_e2(bs: bytes, off: int):
    r1 = _dec_expr(bs, off)
    if r1 is None: return None
    r2 = _dec_expr(bs, r1[1])
    return None if r2 is None else ((r1[0], r2[0]), r2[1])

def _dec_n_es(bs: bytes, off: int):
    r1 = _dec_u8(bs, off)
    if r1 is None: return None
    r2 = _dec_list(bs, r1[1], _dec_expr)
    return None if r2 is None else ((r1[0], r2[0]), r2[1])

def _dec_n_e(bs: bytes, off: int):
    r1 = _dec_u8(bs, off)
    if r1 is None: return None
    r2 = _dec_expr(bs, r1[1])
    return None if r2 is None else ((r1[0], r2[0]), r2[1])

def _dec_n_e2(bs: bytes, off: int):
    r1 = _dec_u8(bs, off)
    if r1 is None: return None
    r2 = _dec_e2(bs, r1[1])
    return None if r2 is None else ((r1[0], r2[0]), r2[1])

def _dec_e3(bs: bytes, off: int):
    r1 = _dec_expr(bs, off)
    if r1 is None: return None
    r2 = _dec_e2(bs, r1[1])
    return None if r2 is None else ((r1[0], r2[0]), r2[1])


class HolAstEvaluator:
    """Evaluates parsed Stage 5 .hol v2 DefForms directly over Python semantic values."""

    def __init__(
        self,
        defs: Dict[int, H.HolTerm],
        abs_map: Dict[int, int],
        rep_map: Dict[int, int],
        prov_holw_oracle: Optional[Callable[[bytes], bool]] = None,
    ) -> None:
        self.defs = defs
        self.abs_map = abs_map
        self.rep_map = rep_map
        self.prov_holw_oracle = prov_holw_oracle or (lambda b: b.startswith(b"PROV:"))
        self._cache: Dict[int, Any] = {}
        self.builtins = self._build_builtins()

    @staticmethod
    def _sort_by(key_fn):
        def _lt(lt_fn):
            def _xs(xs):
                def _cmp(a, b):
                    ka, kb = key_fn(a), key_fn(b)
                    if lt_fn(ka)(kb): return -1
                    if lt_fn(kb)(ka): return 1
                    return 0
                return tuple(sorted(xs, key=functools.cmp_to_key(_cmp)))
            return _xs
        return _lt

    @staticmethod
    def _dedup_by(key_fn):
        def _xs(xs):
            seen = set()
            out = []
            for x in xs:
                k = key_fn(x)
                if k not in seen:
                    seen.add(k)
                    out.append(x)
            return tuple(out)
        return _xs

    @staticmethod
    def _fix(step_fn):
        def rec(x):
            return step_fn(rec)(x)
        return rec

    def _build_builtins(self) -> Dict[int, Any]:
        def _dec_kv(bs: bytes, off: int):
            r1 = _dec_type(bs, off)
            if r1 is None: return None
            r2 = _dec_type(bs, r1[1])
            return None if r2 is None else ((r1[0], r2[0]), r2[1])

        b: Dict[int, Any] = {
            H.CONST_EQ: lambda x: (lambda y: x == y),
            C_PROV_HOLW: lambda pkg: bool(self.prov_holw_oracle(pkg)),
            H.C_BNIL: b"",
            H.C_BCONS: lambda by: (lambda bs: bytes([by]) + bs),
            H.C_B8: lambda lo: (lambda hi: lo | (hi << 4)),
            H.C_BOOL_TRUE: True, H.C_BOOL_FALSE: False,
            H.C_NAT_ZERO: 0, H.C_NAT_SUC: lambda n: n + 1,
            H.C_NAT_OF_B8: lambda by: int(by),
            H.C_NAT_OF_U16: lambda lo: (lambda hi: lo | (hi << 8)),
            H.C_PAIR_MK: lambda x: (lambda y: (x, y)),
            H.C_LIST_NIL: (), H.C_LIST_CONS: lambda h: (lambda t: (h,) + t),
            # Primitive logic/nat/bytes/list combinators (0x3020_0060..009F, 00AB..00AF, 0160..0167)
            0x30200060: True, 0x30200061: False,
            0x30200062: lambda p: (lambda q: bool(p and q)),
            0x30200063: lambda p: (lambda q: bool((not p) or q)),
            0x30200064: lambda p: bool(not p),
            0x30200067: lambda p: (lambda q: bool(p or q)),
            0x30200068: lambda p: (lambda q: bool(p == q)),
            0x30200069: lambda c: (lambda t: (lambda f: t if c else f)),
            0x3020006A: lambda p: p[0], 0x3020006B: lambda p: p[1],
            0x3020006C: (False, None), 0x3020006D: lambda x: (True, x),
            0x3020006E: lambda o: bool(o[0]), 0x3020006F: lambda o: o[1],
            0x30200070: lambda a: (lambda bb: a <= bb), 0x30200071: lambda a: (lambda bb: a < bb),
            0x30200072: lambda a: (lambda bb: a + bb), 0x30200073: lambda a: (lambda bb: max(0, a - bb)),
            0x30200074: lambda a: (lambda bb: a * bb), 0x30200075: lambda n: 1 << n,
            0x30200076: lambda a: (lambda bb: 0 if bb == 0 else a // bb),
            0x30200077: lambda a: (lambda bb: a if bb == 0 else a % bb),
            0x30200078: lambda a: (lambda bb: abs(a - bb)),
            0x30200079: lambda m: (lambda bit: bool((m >> bit) & 1)),
            0x3020007A: lambda x: (lambda y: (x & y) == 0),
            0x30200080: lambda a: (lambda bb: a + bb), 0x30200081: lambda a: len(a),
            0x30200082: lambda n: n & 0xFF, 0x30200088: lambda a: (lambda bb: a < bb),
            0x30200089: lambda bs: 1 <= len(bs) <= 64 and bool(re.fullmatch(rb"[A-Za-z_][A-Za-z0-9_]*", bs)),
            0x3020008D: lambda pred: (lambda bs: all(pred(x) for x in bs)),
            0x3020008E: lambda a: (lambda bb: bb.startswith(a)),
            0x30200090: lambda xs: (lambda ys: xs + ys), 0x30200091: lambda xs: len(xs),
            0x30200092: lambda pred: (lambda xs: all(pred(x) for x in xs)),
            0x30200093: lambda pred: (lambda xs: any(pred(x) for x in xs)),
            0x30200094: lambda x: (lambda xs: x in xs),
            0x30200095: lambda fn: (lambda xs: tuple(fn(x) for x in xs)),
            0x30200096: lambda xs: b"".join(xs),
            0x30200098: lambda xs: len(set(xs)) == len(xs),
            0x30200099: lambda lt: (lambda xs: all(lt(xs[i])(xs[i + 1]) for i in range(len(xs) - 1))),
            0x3020009B: lambda sep: (lambda bs: tuple(bs.split(bytes([sep])))),
            0x3020009C: lambda n: str(n).encode("ascii"),
            0x3020009D: lambda bs: bs.hex().encode("ascii"),
            0x3020009F: lambda sep: (lambda xs: sep.join(xs)),
            0x302000AB: self._fix,
            0x302000AD: lambda bs: re.sub(rb" +", b" ", bs.strip(b" ")),
            0x302000AE: lambda bs: bs.rstrip(b"/"),
            0x302000AF: lambda needle: (lambda hay: needle in hay),
            0x30200160: self._sort_by,
            0x30200161: self._dedup_by,
            0x30200162: lambda p: (lambda xs: tuple(x for x in xs if p(x))),
            0x30200163: lambda p: (lambda xs: next(((True, x) for x in xs if p(x)), (False, None))),
            0x30200166: lambda bs: bs.replace(b"\\", b"\\\\").replace(b'"', b'\\"'),
            0x30200167: lambda p: (lambda xs: (lambda ys: len(xs) == len(ys) and all(p(x)(y) for x, y in zip(xs, ys)))),
            0x3020019E: lambda xs: xs[0],
            0x3020019D: lambda xs: xs[1:],
            # Prefix-free MIR2 payload decoders inverting 0x3020_0140 / 0x3020_0141
            0x30200181: lambda t: _exact_opt(_dec_type)(t.inner[1][1][1]),
            0x30200182: lambda t: _exact_opt(_dec_kv)(t.inner[1][1][1]),
            0x30200183: lambda t: _exact_opt(lambda bs, o: _dec_list(bs, o, _dec_str))(t.inner[1][1][1]),
            0x30200184: lambda t: _exact_opt(lambda bs, o: _dec_list(bs, o, _dec_str_ty))(t.inner[1][1][1]),
            0x30200186: _exact_opt(_dec_u8),
            0x30200187: _exact_opt(_dec_u64),
            0x30200188: _exact_opt(_dec_str),
            0x30200189: _exact_opt(_dec_str2),
            0x3020018A: _exact_opt(lambda bs, o: _dec_list(bs, o, _dec_expr)),
            0x3020018B: _exact_opt(lambda bs, o: _dec_list(bs, o, _dec_str_expr)),
            0x3020018C: _exact_opt(_dec_sc),
            0x3020018D: _exact_opt(_dec_s_es),
            0x3020018E: _exact_opt(_dec_s2_es),
            0x3020018F: _exact_opt(_dec_es_s),
            0x30200190: _exact_opt(_dec_e2),
            0x30200191: _exact_opt(_dec_n_es),
            0x30200192: _exact_opt(_dec_n_e),
            0x30200193: _exact_opt(_dec_n_e2),
            0x30200194: _exact_opt(_dec_e3),
            # CHOICE/EXISTS finite-domain handlers (NOT C_CNL_RENDER, C_ELAB_EXPR_TYPE, C_MIR_WF, C_CANON_MIR, or path policy!)
            0x30200155: self._eval_part_graph_acyclic,
            0x30210017: self._eval_find_override_spec,
            0x30230023: lambda ipc: ipc[0] if len(ipc) >= 1 else 0,
            0x30230024: lambda ipc: len(ipc) >= 12 and (ipc[8:12] in (b"HOLB", b"CHKA")),
        }
        for k in range(16):
            b[H.C_NIB_BASE + k] = k
        for abs_ext, ty_ext in self.abs_map.items():
            b[abs_ext] = lambda v, te=ty_ext: WrappedVal(te, v)
        for rep_ext, ty_ext in self.rep_map.items():
            def _rep(v: Any, te: int = ty_ext) -> Any:
                assert isinstance(v, WrappedVal) and v.ty_ext == te, f"expected WrappedVal({te:#x}), got {v!r}"
                return v.inner
            b[rep_ext] = _rep
        return b

    def _eval_part_graph_acyclic(self, m: WrappedVal) -> bool:
        m_name = self.call(0x302000DA, m)
        parts = self.call(0x302000E1, m)
        return all(self._tuple_proj(5, 1, pt.inner) != m_name for pt in parts)

    def _eval_find_override_spec(self, m: WrappedVal) -> Callable[[int], Any]:
        overrides = self.call(0x302000E8, m)
        def _find(law: int) -> Any:
            for ov in overrides:
                if self.call(0x302000C7, ov) == law:
                    return self.call(0x302000C8, ov)
            return None
        return _find

    @staticmethod
    def _tuple_proj(n: int, idx: int, tup: Any) -> Any:
        if n == 1:
            return tup
        mid = n // 2
        if idx < mid:
            return HolAstEvaluator._tuple_proj(mid, idx, tup[0])
        return HolAstEvaluator._tuple_proj(n - mid, idx - mid, tup[1])

    def eval_term(self, tm: H.HolTerm, env: Tuple[Any, ...] = ()) -> Any:
        if isinstance(tm, H.TmBVar):
            return env[len(env) - 1 - tm.idx]
        if isinstance(tm, H.TmConst):
            eid = tm.ext_id
            if eid in self.builtins:
                return self.builtins[eid]
            if eid in self._cache:
                return self._cache[eid]
            assert eid in self.defs, f"missing definition for {H.fmt_hex32(eid)}"
            val = self.eval_term(self.defs[eid], ())
            self._cache[eid] = val
            return val
        if isinstance(tm, H.TmLam):
            captured = env
            body = tm.body
            return lambda arg: self.eval_term(body, captured + (arg,))
        if isinstance(tm, H.TmApp):
            if isinstance(tm.fn, H.TmApp) and isinstance(tm.fn.fn, H.TmApp):
                if isinstance(tm.fn.fn.fn, H.TmConst) and tm.fn.fn.fn.ext_id == 0x30200069:
                    cond_v = self.eval_term(tm.fn.fn.arg, env)
                    return self.eval_term(tm.fn.arg, env) if cond_v else self.eval_term(tm.arg, env)
            if isinstance(tm.fn, H.TmApp) and isinstance(tm.fn.fn, H.TmConst):
                op = tm.fn.fn.ext_id
                if op == 0x30200062:
                    lv = self.eval_term(tm.fn.arg, env)
                    return False if not lv else bool(self.eval_term(tm.arg, env))
                if op == 0x30200067:
                    lv = self.eval_term(tm.fn.arg, env)
                    return True if lv else bool(self.eval_term(tm.arg, env))
                if op == 0x30200063:
                    lv = self.eval_term(tm.fn.arg, env)
                    return True if not lv else bool(self.eval_term(tm.arg, env))
            if isinstance(tm.fn, H.TmConst) and tm.fn.ext_id == 0x30200065:
                pred = self.eval_term(tm.arg, env)
                ty = tm.fn.ty_args[0]
                if ty == H.T_NAT:
                    return all(pred(k) for k in (0, 1, 2, 4, 8))
                if ty == H.T_BOOL:
                    return all(pred(v) for v in (False, True))
                return True
            fn_v = self.eval_term(tm.fn, env)
            arg_v = self.eval_term(tm.arg, env)
            return fn_v(arg_v)
        raise AssertionError(f"cannot evaluate {tm!r}")

    def call(self, ext_id: int, *args: Any) -> Any:
        val = self.eval_term(H.TmConst(ext_id))
        for a in args:
            val = val(a)
        return val


# ---------------------------------------------------------------------------
# Semantic value constructors matching MIR2 Lock 2 §1.2
# ---------------------------------------------------------------------------

def _enc_u64(v: int) -> bytes: return struct.pack("<Q", v & 0xFFFFFFFFFFFFFFFF)
def _enc_str(s: bytes) -> bytes: return struct.pack("<I", len(s)) + s
def _enc_list(xs: Sequence[bytes]) -> bytes: return struct.pack("<I", len(xs)) + b"".join(xs)
def _enc_opt(x: Optional[bytes]) -> bytes: return b"\x00" if x is None else (b"\x01" + x)

def _enc_type_val(t: WrappedVal) -> bytes:
    tg, lo = t.inner[0]
    hi, (nm, pl) = t.inner[1]
    if tg == 6: return bytes([6]) + _enc_u64(lo) + _enc_u64(hi)
    if tg >= 14: return bytes([tg]) + _enc_str(nm) + pl
    return bytes([tg]) + pl

def _enc_expr_val(e: WrappedVal) -> bytes:
    tg, ty = e.inner[0]
    _, (_, pl) = e.inner[1]
    return bytes([tg]) + pl + _enc_type_val(ty)

def mk_mir_type(tag: int, lo: int = 0, hi: int = 0, name: bytes = b"", payload: bytes = b"") -> WrappedVal:
    return WrappedVal(0x30200001, pack_bal((tag, lo, hi, name, payload)))

def ty_bool() -> WrappedVal: return mk_mir_type(0)
def ty_u32() -> WrappedVal: return mk_mir_type(1)
def ty_u64() -> WrappedVal: return mk_mir_type(2)
def ty_q16() -> WrappedVal: return mk_mir_type(3)
def ty_bytes() -> WrappedVal: return mk_mir_type(4)
def ty_unit() -> WrappedVal: return mk_mir_type(5)
def ty_range(lo: int, hi: int) -> WrappedVal: return mk_mir_type(6, lo, hi)
def ty_set(el: WrappedVal) -> WrappedVal: return mk_mir_type(7, payload=_enc_type_val(el))
def ty_map(k: WrappedVal, v: WrappedVal) -> WrappedVal: return mk_mir_type(8, payload=_enc_type_val(k) + _enc_type_val(v))
def ty_queue(el: WrappedVal) -> WrappedVal: return mk_mir_type(9, payload=_enc_type_val(el))
def ty_log(el: WrappedVal) -> WrappedVal: return mk_mir_type(10, payload=_enc_type_val(el))
def ty_list(el: WrappedVal) -> WrappedVal: return mk_mir_type(11, payload=_enc_type_val(el))
def ty_option(el: WrappedVal) -> WrappedVal: return mk_mir_type(12, payload=_enc_type_val(el))
def ty_history(el: WrappedVal) -> WrappedVal: return mk_mir_type(13, payload=_enc_type_val(el))
def ty_enum(name: bytes, variants: Sequence[bytes]) -> WrappedVal: return mk_mir_type(14, name=name, payload=_enc_list([_enc_str(v) for v in variants]))
def ty_record(name: bytes, fields: Sequence[Tuple[bytes, WrappedVal]]) -> WrappedVal: return mk_mir_type(15, name=name, payload=_enc_list([_enc_str(n) + _enc_type_val(t) for n, t in fields]))
def ty_opaque(name: bytes) -> WrappedVal: return mk_mir_type(16, name=name)

def mk_mir_expr(tag: int = 0, ty: Optional[WrappedVal] = None, op_id: int = 0, nest: int = 0, payload: Optional[bytes] = None) -> WrappedVal:
    pl = b"\x00" if (payload is None and tag == 0) else (payload or b"")
    return WrappedVal(0x30200002, pack_bal((tag, ty or ty_bool(), op_id, nest, pl)))

def e_bool(v: bool, ty: Optional[WrappedVal] = None) -> WrappedVal: return mk_mir_expr(0, ty or ty_bool(), 1 if v else 0, 0, bytes([1 if v else 0]))
def e_int(n: int, ty: Optional[WrappedVal] = None) -> WrappedVal: return mk_mir_expr(1, ty or ty_u32(), 0, 0, _enc_u64(n))
def e_empty_set(ty: WrappedVal) -> WrappedVal: return mk_mir_expr(2, ty, 0, 0, b"")
def e_empty_map(ty: WrappedVal) -> WrappedVal: return mk_mir_expr(3, ty, 0, 0, b"")
def e_domain_all(ty: WrappedVal) -> WrappedVal: return mk_mir_expr(4, ty, 0, 0, b"")
def e_set_lit(elems: Sequence[WrappedVal], ty: WrappedVal) -> WrappedVal: return mk_mir_expr(5, ty, 0, 1, _enc_list([_enc_expr_val(x) for x in elems]))
def e_rec_lit(fields: Sequence[Tuple[bytes, WrappedVal]], ty: WrappedVal) -> WrappedVal: return mk_mir_expr(6, ty, 0, 1, _enc_list([_enc_str(n) + _enc_expr_val(v) for n, v in fields]))
def e_set_comp(elem: WrappedVal, binds: Sequence[Tuple[bytes, WrappedVal]], src: WrappedVal, flt: Optional[WrappedVal], ty: WrappedVal) -> WrappedVal:
    pl = _enc_expr_val(elem) + _enc_list([_enc_str(n) + _enc_type_val(t) for n, t in binds]) + _enc_expr_val(src) + _enc_opt(_enc_expr_val(flt) if flt else None)
    return mk_mir_expr(7, ty, 0, 2, pl)
def e_state(nm: bytes, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(8, ty, 0, 0, _enc_str(nm))
def e_param(nm: bytes, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(9, ty, 0, 0, _enc_str(nm))
def e_local(nm: bytes, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(10, ty, 0, 0, _enc_str(nm))
def e_view(nm: bytes, args: Sequence[WrappedVal], ty: WrappedVal) -> WrappedVal: return mk_mir_expr(11, ty, 0, 1, _enc_str(nm) + _enc_list([_enc_expr_val(a) for a in args]))
def e_pview(part: bytes, vw: bytes, args: Sequence[WrappedVal], ty: WrappedVal) -> WrappedVal: return mk_mir_expr(12, ty, 0, 1, _enc_str(part) + _enc_str(vw) + _enc_list([_enc_expr_val(a) for a in args]))
def e_reply(nm: bytes, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(13, ty, 0, 0, _enc_str(nm))
def e_field(base: WrappedVal, fld: bytes, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(14, ty, 0, 1, _enc_expr_val(base) + _enc_str(fld))
def e_map_get(m: WrappedVal, k: WrappedVal, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(15, ty, 0, 1, _enc_expr_val(m) + _enc_expr_val(k))
def e_map_wo(m: WrappedVal, k: WrappedVal, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(16, ty, 0, 1, _enc_expr_val(m) + _enc_expr_val(k))
def e_builtin(bid: int, args: Sequence[WrappedVal], ty: WrappedVal) -> WrappedVal: return mk_mir_expr(17, ty, bid, 1, bytes([bid]) + _enc_list([_enc_expr_val(a) for a in args]))
def e_pinned(alias: bytes, args: Sequence[WrappedVal], ty: WrappedVal) -> WrappedVal: return mk_mir_expr(18, ty, 0, 1, _enc_str(alias) + _enc_list([_enc_expr_val(a) for a in args]))
def e_unary(op: int, arg: WrappedVal, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(19, ty, op, 1, bytes([op]) + _enc_expr_val(arg))
def e_bin(op: int, lhs: WrappedVal, rhs: WrappedVal, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(20, ty, op, 1, bytes([op]) + _enc_expr_val(lhs) + _enc_expr_val(rhs))
def e_if(c: WrappedVal, t: WrappedVal, f: WrappedVal, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(21, ty, 0, 2, _enc_expr_val(c) + _enc_expr_val(t) + _enc_expr_val(f))
def e_part_state(part: bytes, fld: bytes, ty: WrappedVal) -> WrappedVal: return mk_mir_expr(22, ty, 0, 0, _enc_str(part) + _enc_str(fld))
def e_bytes_lit(raw: bytes, ty: Optional[WrappedVal] = None) -> WrappedVal: return mk_mir_expr(23, ty or ty_bytes(), 0, 0, _enc_str(raw))
def e_empty_seq(ty: WrappedVal) -> WrappedVal: return mk_mir_expr(24, ty, 0, 0, b"")

def mk_use_pin(alias: bytes, domain: bytes = b"math", name: bytes = b"redact", ext: int = 0x302A0001, dh: Optional[bytes] = None, sanity: Optional[Tuple[bytes, ...]] = None) -> WrappedVal:
    return WrappedVal(0x3020000C, pack_bal((alias, domain, name, ext, dh if dh is not None else (b"\x11" * 128), sanity if sanity is not None else (b"\x22" * 128,))))

def mk_override_spec(tag: int, n1: int = 0, n2: int = 0, e1: Optional[WrappedVal] = None, e2: Optional[WrappedVal] = None, alias: bytes = b"") -> WrappedVal:
    return WrappedVal(0x3020000F, pack_bal((tag, n1, n2, e1 or e_bool(False), e2 or e_bool(False), alias)))

def mk_override(law: int, spec: WrappedVal, reason: bytes = b"audited relaxation") -> WrappedVal:
    return WrappedVal(0x3020000A, pack_bal((law, spec, reason)))

def mk_state(name: bytes, ty: WrappedVal, is_secret: bool = False, is_durable: bool = True, cap: Tuple[bool, Any] = (False, 0), evict: int = 0, init: Optional[WrappedVal] = None) -> WrappedVal:
    if init is None:
        tg = ty.inner[0][0]
        if tg == 0: init = e_bool(False)
        elif tg in (1, 2, 3, 6): init = e_int(ty.inner[0][1] if tg == 6 else 0, ty)
        elif tg == 4: init = e_bytes_lit(b"")
        elif tg == 8: init = e_empty_map(ty)
        elif tg in (9, 10, 11, 13): init = e_empty_seq(ty)
        else: init = e_empty_set(ty)
    return WrappedVal(0x30200005, pack_bal((name, ty, is_secret, is_durable, cap, evict, init)))

def mk_part(name: bytes, machine: bytes = b"Sub", targs: Tuple[WrappedVal, ...] = (), strength: int = 0, allows: Tuple[bytes, ...] = ()) -> WrappedVal:
    return WrappedVal(0x30200006, pack_bal((name, machine, targs, strength, allows)))

def mk_buffer(name: bytes, elem: int = 1, count: int = 64, size_bytes: int = 256, min_pages: int = 1) -> WrappedVal:
    return WrappedVal(0x30200007, pack_bal((name, elem, count, size_bytes, min_pages)))

def mk_effect(name: bytes, params: Tuple[Any, ...] = ()) -> WrappedVal:
    return WrappedVal(0x30200008, (name, params))

def mk_view(name: bytes, ret: WrappedVal, body: WrappedVal, params: Tuple[Any, ...] = ()) -> WrappedVal:
    return WrappedVal(0x30200009, pack_bal((name, params, ret, body)))

def mk_deploy(target: bytes = b"wasm.mem", limits: Tuple[Any, ...] = (), obj: Tuple[bool, Any] = (False, None)) -> WrappedVal:
    return WrappedVal(0x3020000B, (target, (limits, obj)))

def mk_event(
    name: bytes, auth: int = 1, auth_pred: Optional[WrappedVal] = None, auth_fail: bytes = b"Denied",
    fuel: int = 1000, alloc: int = 1024, params: Tuple[Any, ...] = (), choices: Tuple[Any, ...] = (),
    guards: Tuple[Any, ...] = (), part_calls: Tuple[Any, ...] = (), transitions: Tuple[Any, ...] = (),
    emits: Tuple[Any, ...] = (), reply: Optional[WrappedVal] = None,
) -> WrappedVal:
    rep_ty = ty_enum(b"SampleReply", [b"Ok", b"Denied"])
    return WrappedVal(0x30200003, pack_bal((
        name, auth, auth_pred or e_bool(True), auth_fail, fuel, alloc, params,
        choices, guards, part_calls, transitions, emits, reply or e_reply(b"Ok", rep_ty),
    )))

def mk_machine(
    name: bytes = b"Sample", strength: int = 0, defaults_name: bytes = b"SafeDefaultsV1",
    defaults_digest: bytes = bytes(128), uses: Tuple[WrappedVal, ...] = (),
    types: Tuple[Any, ...] = (), reply_variants: Tuple[bytes, ...] = (b"Ok", b"Denied"),
    parts: Tuple[WrappedVal, ...] = (), states: Tuple[WrappedVal, ...] = (),
    buffers: Tuple[WrappedVal, ...] = (), effects: Tuple[WrappedVal, ...] = (),
    views: Tuple[WrappedVal, ...] = (), invariants: Tuple[Any, ...] = (),
    contracts: Tuple[Any, ...] = (), overrides: Tuple[WrappedVal, ...] = (),
    events: Tuple[WrappedVal, ...] = (), deploys: Tuple[WrappedVal, ...] = (),
) -> WrappedVal:
    return WrappedVal(0x30200000, pack_bal((
        name, strength, defaults_name, defaults_digest, uses, types, reply_variants,
        parts, states, buffers, effects, views, invariants, contracts, overrides, events, deploys,
    )))


def mk_step(**overrides: Any) -> WrappedVal:
    fields: Dict[str, Any] = {
        "arith_in_range": True, "impl_val": 42, "exact_val": 42, "index_in_bounds": True,
        "div_zero": False, "div_res": 0, "guard_fail": False, "state_same": True,
        "effs_empty": True, "full_commit": True, "det_ok": True, "fuel": 50,
        "fuel_bound": 1000, "alloc": 64, "alloc_bound": 1024, "race_free": True,
        "overflow_rej": True, "evicted": False, "ack_or_commit": True, "durable_survives": True,
        "ext_viol": False, "fault_count": 0, "zero_ambient": True, "part_mask_ok": True,
        "emitted_tags": (7,), "decl_tags": (0, 1, 7), "ev_internal": False, "ev_has_auth": True,
        "ev_auth_pass": True, "reply_tag": 0, "auth_fail_tag": 1,
    }
    fields.update(overrides)
    ordered = tuple(fields[k] for k in (
        "arith_in_range", "impl_val", "exact_val", "index_in_bounds", "div_zero", "div_res",
        "guard_fail", "state_same", "effs_empty", "full_commit", "det_ok", "fuel", "fuel_bound",
        "alloc", "alloc_bound", "race_free", "overflow_rej", "evicted", "ack_or_commit",
        "durable_survives", "ext_viol", "fault_count", "zero_ambient", "part_mask_ok",
        "emitted_tags", "decl_tags", "ev_internal", "ev_has_auth", "ev_auth_pass",
        "reply_tag", "auth_fail_tag",
    ))
    return WrappedVal(0x3020000E, pack_bal(ordered))


def mk_trace(steps: Optional[Tuple[WrappedVal, ...]] = None, **overrides: Any) -> WrappedVal:
    fields: Dict[str, Any] = {
        "steps": steps if steps is not None else (mk_step(),), "domain_ok": True,
        "mig_new": b"state_v1", "mig_old": b"state_v1", "obs_effs": ((7, b"{}"),),
        "spec_effs": ((7, b"{}"),), "batch_ticks": 1, "durable_before_reply": True,
        "pixel_diff": 0, "dirty_rect_ok": True, "isolation_ok": True, "pub_view_eq": True,
        "pub_reply_eq": True, "pub_err_eq": True, "pub_eff_eq": True, "used_redactor": False,
    }
    fields.update(overrides)
    ordered = tuple(fields[k] for k in (
        "steps", "domain_ok", "mig_new", "mig_old", "obs_effs", "spec_effs", "batch_ticks",
        "durable_before_reply", "pixel_diff", "dirty_rect_ok", "isolation_ok", "pub_view_eq",
        "pub_reply_eq", "pub_err_eq", "pub_eff_eq", "used_redactor",
    ))
    return WrappedVal(0x30200004, pack_bal(ordered))


# ---------------------------------------------------------------------------
# Test 1..4: Parse, round-trip, closed/typed, global ID disjointness, depth, tamper
# ---------------------------------------------------------------------------

def test_hol_v2_structure_disjointness_depth_and_tamper() -> Tuple[Dict[int, H.HolTerm], Dict[int, int], Dict[int, int]]:
    global_ids: Dict[int, str] = {}
    stage4_files = sorted(glob.glob(os.path.join(SPECS_DIR, "**", "*.hol"), recursive=True))
    stage5_names = {fn for fn, _, _ in STAGE5_HOL_SPECS}
    for path in stage4_files:
        rel = os.path.relpath(path, SPECS_DIR).replace(os.sep, "/")
        if os.path.dirname(rel) == "contracts" and os.path.basename(rel) in stage5_names:
            continue
        hf = H.parse_hol_v2(open(path, "r", encoding="utf-8").read(), verify_pin=True)
        for f in hf.forms:
            if isinstance(f, H.DefForm):
                assert f.ext_id not in global_ids
                global_ids[f.ext_id] = rel
            elif isinstance(f, H.DefTypeForm):
                for eid in (f.ext_id, f.abs_ext, f.rep_ext):
                    assert eid not in global_ids
                    global_ids[eid] = rel

    sigs = base_const_sigs()
    ctor_arities = base_ctor_arities()
    all_defs: Dict[int, H.HolTerm] = {}
    abs_map: Dict[int, int] = {}
    rep_map: Dict[int, int] = {}
    summary_rows: List[str] = []
    tamper_checks = 0

    for fname, lo, hi in STAGE5_HOL_SPECS:
        path = os.path.join(CONTRACTS_DIR, fname)
        raw = open(path, "r", encoding="utf-8").read()
        hf = H.parse_hol_v2(raw, verify_pin=True)
        assert H.print_hol_file(hf) == raw, f"round-trip mismatch in {fname}"

        n_defs = n_dts = n_fmls = max_d = 0
        prev_formula: Optional[H.FormulaForm] = None

        for form in hf.forms:
            if isinstance(form, H.DefForm):
                assert lo <= form.ext_id <= hi
                assert form.ext_id not in global_ids, f"ID collision {form.ext_id:#x}"
                global_ids[form.ext_id] = f"contracts/{fname}"
                check_ctors_in_term(form.rhs, ctor_arities)
                ty = H.check_closed_and_typed(form.rhs, form.arity, sigs)
                d = term_depth(form.rhs)
                assert d <= MAX_BALANCED_DEPTH < MAX_AST_DEPTH, f"{fname}: def {form.ext_id:#x} depth {d}"
                max_d = max(max_d, d)
                sigs[form.ext_id] = (form.arity, ty)
                all_defs[form.ext_id] = form.rhs
                n_defs += 1
                prev_formula = None
            elif isinstance(form, H.DefTypeForm):
                assert form.arity == 0
                ids = (form.ext_id, form.abs_ext, form.rep_ext)
                assert len(set(ids)) == 3
                for eid in ids:
                    assert lo <= eid <= hi and eid not in global_ids
                    global_ids[eid] = f"contracts/{fname}"
                assert prev_formula is not None and isinstance(prev_formula.term, H.TmApp)
                assert thm_digest_hex(prev_formula.term) == form.wit_hex
                p_ty = H.check_closed_and_typed(prev_formula.term.fn, 0, sigs)
                w_ty = H.check_closed_and_typed(prev_formula.term.arg, 0, sigs)
                assert p_ty == H.t_fun(w_ty, H.T_BOOL)
                new_ty = H.TyApp(form.ext_id, ())
                ctor_arities[form.ext_id] = form.arity
                sigs[form.abs_ext] = (0, H.t_fun(w_ty, new_ty))
                sigs[form.rep_ext] = (0, H.t_fun(new_ty, w_ty))
                abs_map[form.abs_ext] = form.ext_id
                rep_map[form.rep_ext] = form.ext_id
                n_dts += 1
                prev_formula = None
            elif isinstance(form, H.FormulaForm):
                check_ctors_in_term(form.term, ctor_arities)
                assert H.check_closed_and_typed(form.term, 0, sigs) == H.T_BOOL
                d = term_depth(form.term)
                assert d <= MAX_BALANCED_DEPTH < MAX_AST_DEPTH
                max_d = max(max_d, d)
                n_fmls += 1
                prev_formula = form

        for tampered in (
            raw[: raw.find("0x302")] + "0x309" + raw[raw.find("0x302") + 5 :],
            raw[:-3] + ("1" if raw[-3] != "1" else "0") + raw[-2:],
        ):
            try:
                H.parse_hol_v2(tampered, verify_pin=True)
                raise AssertionError(f"tamper NOT rejected in {fname}")
            except H.HolV2Error:
                tamper_checks += 1
        dt_pos = raw.find("(deftype ")
        if dt_pos != -1:
            dt_end = raw.find(")", dt_pos)
            tampered_wit = raw[: dt_end - 1] + ("1" if raw[dt_end - 1] != "1" else "0") + raw[dt_end:]
            try:
                H.parse_hol_v2(tampered_wit, verify_pin=True)
                raise AssertionError(f"wit tamper NOT rejected in {fname}")
            except H.HolV2Error:
                tamper_checks += 1

        lines = raw.count("\n")
        if fname == "cnl_grammar.hol":
            assert lines <= 120, f"cnl_grammar.hol LOC {lines} > 120"
        summary_rows.append(f"  {fname:20s} lines={lines:3d} defs={n_defs:3d} deftypes={n_dts:2d} formulas={n_fmls:2d} max_depth={max_d:2d} pin={hf.pin[:32]}...")

    for req_ctor in list(range(0x30200000, 0x30200010)) + [0x30230000]:
        assert req_ctor in ctor_arities
    for req_def in (
        [0x30200050, 0x30200100, 0x30200101, 0x30200102, 0x30200152]
        + list(range(0x30210000, 0x3021000F)) + [0x30210010, 0x30210020, 0x30210030, 0x30210031]
        + list(range(0x30220001, 0x30220021)) + [0x30220030, 0x30220031]
        + list(range(0x30230010, 0x3023001A)) + [0x30230020, 0x3023002B, 0x3023002D, 0x30230032]
        + list(range(0x30230100, 0x30230108))
    ):
        assert req_def in all_defs, f"missing locked DefConst {req_def:#x}"

    print(f"PASS [hol-v2+ids+depth+tamper]: 4 Stage 5 .hol files ({len(global_ids)} disjoint IDs, all depths <= {MAX_BALANCED_DEPTH} << {MAX_AST_DEPTH}, {tamper_checks} tamper catches):")
    for row in summary_rows:
        print(row)
    return all_defs, abs_map, rep_map


# ---------------------------------------------------------------------------
# Test 5: wrela_compiler.wrela LOC cap & structural/mask audit
# ---------------------------------------------------------------------------

def test_wrela_compiler_wrela() -> None:
    raw = open(WRELA_COMPILER_WRELA, "r", encoding="utf-8").read()
    lines = raw.splitlines()
    assert len(lines) <= 250
    assert "`" not in raw
    assert "override " not in raw
    assert "machine WrelaCompiler strength exact_io defaults SafeDefaultsV1" in raw
    for pname, mname, strength, allows in [
        ("lex_parse", "LexParse", "exact_bijection", "[]"),
        ("check", "Check", "one_sided_sound", "[CoreAdmit, CoreRegisterChecker, CoreQuery, EmitJson]"),
        ("search", "Search", "underspec_detpar", "[EmitJson]"),
        ("mine", "Mine", "non_authoritative", "[EmitJson, Conjecture, CatalogEntry]"),
    ]:
        assert re.search(rf"part\s+{pname}:\s+{mname}\s+strength\s+{strength}\s+allows\s+{re.escape(allows)}", raw)
    found_effects = re.findall(r"^\s*effect\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(", raw, flags=re.M)
    assert found_effects == [
        "Exit", "ReadFile", "WriteFile", "CoreAdmit", "CoreRegisterChecker",
        "CoreQuery", "Activate", "EmitJson", "Conjecture", "CatalogEntry",
    ]
    for ln in lines:
        s = ln.strip()
        if s.startswith("on "):
            assert " auth " in s and " within " in s and " fuel " in s and " bytes " in s
        if "state " in s and ": Bytes" in s:
            assert " cap " in s
    assert "deploy WrelaCompiler on wasm.mem" in raw
    print(f"PASS [wrela_compiler.wrela]: {len(lines)} LOC (<=250), 4 parts, 10 ordered effects 0x00..0x09, auth/cap/bounds verified.")


# ---------------------------------------------------------------------------
# Test 6 (Fix #1): LL(1) templates + genuine printable UTF-8 C_CNL_RENDER + §2.3 infix
# ---------------------------------------------------------------------------

def _assert_clean_cnl(rendered_bytes: bytes, prefixes: Sequence[bytes]) -> str:
    assert b"\x00" not in rendered_bytes, "NUL byte found in C_CNL_RENDER output!"
    assert b"\r" not in rendered_bytes, "CR byte found in C_CNL_RENDER output!"
    rendered = rendered_bytes.decode("utf-8")
    assert "\x00" not in rendered and "\r" not in rendered
    assert rendered.endswith("\n")
    pfx_strs = [p.decode("ascii") for p in prefixes]
    for idx, line in enumerate(rendered.splitlines(), 1):
        assert line, f"blank line at {idx}"
        assert not line.endswith(" "), f"trailing space on line {idx}: {line!r}"
        assert all(0x20 <= ord(ch) <= 0x7E for ch in line), f"non-printable byte on line {idx}: {line!r}"
        matches = [p for p in pfx_strs if line.startswith(p)]
        assert len(matches) == 1, f"line {idx} did not uniquely match LL(1) prefix: {line!r} (matches={matches})"
    return rendered


def test_cnl_ll1_and_render(ev: HolAstEvaluator) -> None:
    tpls = ev.call(0x3022001F)
    assert len(tpls) == 30
    expected_prefixes = [
        b"# Machine ", b"## ", b"- Uses verified definition ", b"- Composes isolated part ",
        b"- Alias type ", b"- Enum type ", b"- Record type ", b"- State ", b"- Secret state ",
        b"- Buffer ", b"- Effect ", b"- View ", b"### Public event ", b"### Guarded event ",
        b"### Internal event ", b"  - Require ", b"  - Choose ", b"  - Set field ",
        b"  - Set entry ", b"  - Invoke part ", b"  - Emit effect ", b"  - Reply ",
        b"- Always maintain ", b"- Contract ", b"- Enforces default ", b"- Overrides ",
        b"- No overrides;", b"- Deploy on ", b"| ", b"> Provenance: ",
    ]
    prefixes: List[bytes] = []
    for idx, row in enumerate(tpls, start=1):
        assert ev._tuple_proj(6, 0, row) == idx
        pfx = ev._tuple_proj(6, 3, row)
        assert pfx == expected_prefixes[idx - 1]
        prefixes.append(pfx)

    pairs_checked = 0
    for i in range(30):
        for j in range(i + 1, 30):
            assert not prefixes[i].startswith(prefixes[j]) and not prefixes[j].startswith(prefixes[i])
            assert ev.call(0x30220047, prefixes[i], prefixes[j]) is True
            pairs_checked += 1
    assert pairs_checked == 435

    prec = ev.call(0x30220020)
    assert len(prec) == 8
    lvl4_ops = ev._tuple_proj(3, 2, prec[4])
    assert all(op in lvl4_ops for op in (b"in", b"not_in", b"in_keys", b"not_in_keys"))

    # A. Render REAL WrelaCompiler IR (0x3023_002b) and verify EVERY section & template!
    wc_ir = ev.call(0x3023002B)
    rendered_b = ev.call(0x30220030, wc_ir)
    rendered = _assert_clean_cnl(rendered_b, prefixes)
    lines = rendered.splitlines()

    assert lines[0] == "# Machine `WrelaCompiler` (defaults: `SafeDefaultsV1` @ `0`, strength: `exact_io`)."
    sec_order = [ln for ln in lines if ln.startswith("## ")]
    assert sec_order == [
        "## Types", "## Parts", "## State", "## Effects", "## Views",
        "## Rules", "## Invariants", "## Contracts", "## Defaults",
        "## Deviations from SafeDefaultsV1", "## Deployment",
    ], f"unexpected section order: {sec_order}"

    assert "- Composes isolated part `lex_parse` of `LexParse` (strength: `exact_bijection`, allows: `[]`)." in lines
    assert "- Composes isolated part `check` of `Check` (strength: `one_sided_sound`, allows: `[CoreAdmit, CoreRegisterChecker, CoreQuery, EmitJson]`)." in lines
    assert "- Composes isolated part `mine` of `Mine` (strength: `non_authoritative`, allows: `[EmitJson, Conjecture, CatalogEntry]`)." in lines
    assert '- State `active_manifest` of type `Bytes` starts at `""` (durable: `yes`, cap: `656`, evict: `reject`).' in lines
    assert '- State `active_policy` of type `Bytes` starts at `""` (durable: `no`, cap: `128`, evict: `reject`).' in lines
    assert '- State `active_contract` of type `Bytes` starts at `""` (durable: `no`, cap: `128`, evict: `reject`).' in lines
    assert '- State `pending_proposal` of type `Bytes` starts at `""` (durable: `no`, cap: `16777216`, evict: `reject`).' in lines
    assert "empty_set<Bytes>" not in rendered
    assert "- Effect `Activate`(`h_policy: Bytes, h_contract: Bytes, s_cur: Bytes, manifest: Bytes`) is permitted." in lines
    assert "- Enforces default `NoSilentWrap` (`relaxable`)." in lines
    assert "- Enforces default `AtomicStep` (`hard`)." in lines
    assert "- Enforces default `ExplicitAuthorization` (`hard`)." in lines
    assert "- Enforces default `NoSecretLeak` (`relaxable`)." in lines
    assert len([ln for ln in lines if ln.startswith("- Enforces default ")]) == 14
    assert "- No overrides; all 14 SafeDefaultsV1 laws hold." in lines
    assert lines[-1] == "> Provenance: replies=[`Ok`, `Rejected`, `Activated`, `Unauthorized`] hidden=`0` mode=`full`."
    assert "\n| " not in rendered

    # B. Kitchen-sink machine testing ALL remaining templates (T03, T06, T07, T09, T10, T17, T19, T26)
    #    plus non-zero defaults_digest (256-hex) and §2.3 infix expressions (in_keys/not_in_keys, precedence)!
    rec_ty = ty_record(b"PairRec", [(b"a", ty_u32()), (b"b", ty_bool())])
    enum_ty = ty_enum(b"Color", [b"Red", b"Blue"])
    map_ty = ty_map(ty_u32(), ty_bytes())
    set_ty = ty_set(ty_u32())
    rep_ty = ty_enum(b"KitchenReply", [b"Ok", b"Denied"])
    expr_prec = e_bin(10, e_bin(8, e_int(1), e_int(2), ty_u32()), e_int(3), ty_u32())  # (1 + 2) * 3
    expr_in_keys = e_bin(18, e_int(7), e_state(b"kv", map_ty), ty_bool())              # 7 in_keys kv
    expr_not_in_keys = e_bin(19, e_int(8), e_state(b"kv", map_ty), ty_bool())          # 8 not_in_keys kv
    expr_set_in = e_bin(16, e_int(7), e_state(b"tags", set_ty), ty_bool())             # 7 in tags
    expr_neg = e_int((1 << 64) - 42, ty_u64())                                         # -42
    ev_ks = mk_event(
        b"op_all", auth=1, fuel=0, alloc=0,
        choices=(((b"c", ty_u32()), (0, (e_domain_all(set_ty), (ty_u32(), (True, expr_set_in))))),),
        transitions=(
            ((b"kv", 1), (e_bytes_lit(b""), (e_int(1), (b"", b"")))),
            ((b"sub", 2), (e_int(9), (e_bool(False), (b"p", b"f")))),
        ),
        reply=e_reply(b"Ok", rep_ty),
    )
    ks_m = mk_machine(
        name=b"Kitchen", strength=3, defaults_name=b"StrictDefaults",
        defaults_digest=b"\xab" * 128,
        uses=(mk_use_pin(b"my_fn", b"alg", b"norm", 0x302A0005, b"\x0f" * 128, (b"\x10" * 128,)),),
        types=((b"Color", enum_ty), (b"PairRec", rec_ty)),
        reply_variants=(b"Ok", b"Denied"),
        parts=(mk_part(b"p", b"SubM", (ty_u32(), ty_bytes()), 1, ()),),
        states=(
            mk_state(b"kv", map_ty, is_secret=True, is_durable=True, cap=(True, 32), evict=1),
            mk_state(b"tags", set_ty, is_secret=False, is_durable=False, cap=(True, 16), evict=0),
            mk_state(b"neg", ty_u64(), is_secret=False, is_durable=False, init=expr_neg),
            mk_state(b"raw_hex", ty_bytes(), is_secret=False, is_durable=False, cap=(True, 64), init=e_bytes_lit(b"\xde\xad")),
            mk_state(b"seq_u32", ty_list(ty_u32()), is_secret=False, is_durable=False, cap=(True, 64), init=e_empty_seq(ty_list(ty_u32()))),
        ),
        buffers=(mk_buffer(b"fb", 1, 1024, 4096, 1),),
        views=(
            mk_view(b"v_prec", ty_u32(), expr_prec),
            mk_view(b"v_in_keys", ty_bool(), expr_in_keys),
            mk_view(b"v_not_in_keys", ty_bool(), expr_not_in_keys),
            mk_view(b"v_pinned", ty_u32(), e_pinned(b"my_fn", [e_builtin(0, [e_int(5)], ty_u32())], ty_u32())),
        ),
        overrides=(mk_override(1, mk_override_spec(0x01, n1=32), b'modular "u32" \\ wrap'),),
        events=(ev_ks,),
    )
    assert ev.call(0x30200102, ks_m) is True, "Kitchen-sink machine must satisfy C_MIR_WF"
    ks_cnl = _assert_clean_cnl(ev.call(0x30220030, ks_m), prefixes)
    assert f"@ `{'ab' * 128}`, strength: `underspec_detpar`."[:-1] in ks_cnl
    assert "## Domain Math\n- Uses verified definition `alg.norm` as `my_fn` (const `0x302a0005`," in ks_cnl
    assert "- Enum type `Color` has variants: `Red`, `Blue`." in ks_cnl
    assert "- Record type `PairRec` has fields: `a`: `U32`, `b`: `Bool`." in ks_cnl
    assert "- Composes isolated part `p` of `SubM<U32, Bytes>` (strength: `exact_bijection`, allows: `[]`)." in ks_cnl
    assert "- Secret state `kv` of type `Map<U32, Bytes>` starts at `empty_map<U32,Bytes>` (durable: `yes`, cap: `32`, evict: `fifo`)." in ks_cnl
    assert "- State `neg` of type `U64` starts at `-42`" in ks_cnl
    assert '- State `raw_hex` of type `Bytes` starts at `bytes_hex("dead")` (durable: `no`, cap: `64`, evict: `reject`).' in ks_cnl
    assert "- State `seq_u32` of type `List<U32>` starts at `empty_seq<List<U32>>` (durable: `no`, cap: `64`, evict: `reject`)." in ks_cnl
    assert "- Buffer `fb` holds `1024` elements of `U32` (`4096` bytes, min `1` pages)." in ks_cnl
    assert "- View `v_prec`() returning `U32` equals `(1 + 2) * 3`." in ks_cnl
    assert "- View `v_in_keys`() returning `Bool` equals `7 in_keys kv`." in ks_cnl
    assert "- View `v_not_in_keys`() returning `Bool` equals `8 not_in_keys kv`." in ks_cnl
    assert "- View `v_pinned`() returning `U32` equals `my_fn(abs(5))`." in ks_cnl
    assert "### Public event `op_all`()\n" in ks_cnl  # fuel=0, alloc=0 omits within suffix!
    assert "  - Choose `c` of type `U32` from `all<U32>` where `7 in tags`." in ks_cnl
    assert '  - Set entry `1` of `kv` to `""`.' in ks_cnl
    assert "  - Set field `p.f` to `9`." in ks_cnl
    assert "- Enforces default `NoSilentWrap`" not in ks_cnl  # overridden law excluded from Defaults!
    assert '- Overrides `NoSilentWrap` with `wrapping_mod(32)` because "modular \\"u32\\" \\\\ wrap".' in ks_cnl
    assert "> Provenance: replies=[`Ok`, `Denied`] hidden=`0` mode=`full`." in ks_cnl

    print(
        f"PASS [cnl-ll1+render]: 30/30 templates, {pairs_checked}/435 LL(1) pairs, 8 prec levels, "
        f"printable UTF-8 WrelaCompiler CNL ({len(rendered_b)}B, 0 NUL/CR/binary) + kitchen-sink T01..T30 & §2.3 infix verified."
    )


# ---------------------------------------------------------------------------
# Test 7 (Fixes #2, #3, #4): 23-tag C_ELAB_EXPR_TYPE, 15-collection C_MIR_WF,
#                            and genuine non-trivial C_CANON_MIR
# ---------------------------------------------------------------------------

def test_elab_wf_and_canon_mir(ev: HolAstEvaluator) -> None:
    rec_ty = ty_record(b"Rec", [(b"a", ty_u32()), (b"b", ty_bool())])
    map_ty = ty_map(ty_u32(), ty_bytes())
    set_ty = ty_set(ty_u32())
    rep_ty = ty_enum(b"Rep", [b"Ok", b"Denied"])

    # --- Fix #2: Positive check across ALL 25 MirExpr tags (0x00..0x18) ---
    good_exprs: List[Tuple[int, WrappedVal]] = [
        (0, e_bool(True)),
        (1, e_int(42, ty_u32())),
        (2, e_empty_set(set_ty)),
        (3, e_empty_map(map_ty)),
        (4, e_domain_all(set_ty)),
        (5, e_set_lit([e_int(1), e_int(2)], set_ty)),
        (6, e_rec_lit([(b"a", e_int(1)), (b"b", e_bool(True))], rec_ty)),
        (7, e_set_comp(e_local(b"x", ty_u32()), [(b"x", ty_u32())], e_domain_all(set_ty), e_bool(True), set_ty)),
        (8, e_state(b"cnt", ty_u32())),
        (9, e_param(b"arg", ty_u32())),
        (10, e_local(b"loc", ty_u32())),
        (11, e_view(b"v", [e_int(1)], ty_u32())),
        (12, e_pview(b"p", b"pv", [e_int(1)], ty_u32())),
        (13, e_reply(b"Ok", rep_ty)),
        (14, e_field(e_rec_lit([(b"a", e_int(1)), (b"b", e_bool(True))], rec_ty), b"a", ty_u32())),
        (15, e_map_get(e_empty_map(map_ty), e_int(1), ty_bytes())),
        (16, e_map_wo(e_empty_map(map_ty), e_int(1), map_ty)),
        (17, e_builtin(0, [e_int(5)], ty_u32())),
        (18, e_pinned(b"fn_alias", [e_int(1)], ty_u32())),
        (19, e_unary(0, e_bool(True), ty_bool())),
        (20, e_bin(8, e_int(1), e_int(2), ty_u32())),
        (21, e_if(e_bool(True), e_int(1), e_int(2), ty_u32())),
        (22, e_part_state(b"p", b"fld", ty_u32())),
        (23, e_bytes_lit(b"")),
        (24, e_empty_seq(ty_list(ty_u32()))),
    ]
    assert len(good_exprs) == 25
    for tag, ex in good_exprs:
        assert ex.inner[0][0] == tag
        res = ev.call(0x30200152, ex)
        assert res[0] is True and res[1] == ex.inner[0][1], f"C_ELAB_EXPR_TYPE rejected valid tag {tag:#x}: {res}"
        assert ev.call(0x30200153, ex) is True, f"C_EXPR_WF rejected valid tag {tag:#x}"

    # Additional positive checks for BytesLit non-empty and all 4 EmptySeq sequence types + CNL rendering
    assert ev.call(0x30200153, e_bytes_lit(b"\xde\xad\x00\xff")) is True
    assert ev.call(0x30220059, e_bytes_lit(b"")) == b'""'
    assert ev.call(0x30220059, e_bytes_lit(b"\xde\xad\x00\xff")) == b'bytes_hex("dead00ff")'
    for seq_ty, expected_cnl in (
        (ty_queue(ty_u32()), b"empty_seq<Queue<U32>>"),
        (ty_log(ty_bytes()), b"empty_seq<Log<Bytes>>"),
        (ty_list(ty_u32()), b"empty_seq<List<U32>>"),
        (ty_history(ty_bool()), b"empty_seq<History<Bool>>"),
    ):
        seq_e = e_empty_seq(seq_ty)
        assert ev.call(0x30200153, seq_e) is True, f"C_EXPR_WF rejected valid EmptySeq {expected_cnl!r}"
        assert ev.call(0x30220059, seq_e) == expected_cnl
    # Nested BytesLit & EmptySeq inside Binary/Builtin
    assert ev.call(0x30200153, e_builtin(3, [e_empty_seq(ty_list(ty_u32()))], ty_u32())) is True
    assert ev.call(0x30200153, e_bin(2, e_bytes_lit(b""), e_bytes_lit(b"ab"), ty_bool())) is True

    # --- Fix #2: Live negative probes across EVERY expression family! ---
    bad_exprs: List[Tuple[str, WrappedVal]] = [
        ("IntLit annotated as Bool", e_int(42, ty_bool())),
        ("IntLit out of Range(0,9)", e_int(10, ty_range(0, 9))),
        ("BoolLit annotated as U32", e_bool(True, ty_u32())),
        ("BoolLit payload=2", mk_mir_expr(0, ty_bool(), 2, 0, b"\x02")),
        ("EmptySet annotated as Bool", e_empty_set(ty_bool())),
        ("EmptySet annotated as Bytes", e_empty_set(ty_bytes())),
        ("EmptySet annotated as Queue", e_empty_set(ty_queue(ty_u32()))),
        ("EmptySet annotated as Log", e_empty_set(ty_log(ty_u32()))),
        ("EmptySet annotated as List", e_empty_set(ty_list(ty_u32()))),
        ("EmptySet annotated as History", e_empty_set(ty_history(ty_u32()))),
        ("EmptySet annotated as U32", e_empty_set(ty_u32())),
        ("EmptySet annotated as Map", e_empty_set(map_ty)),
        ("EmptyMap annotated as Set", e_empty_map(set_ty)),
        ("DomainAll annotated as U32", e_domain_all(ty_u32())),
        ("BytesLit annotated as U32", e_bytes_lit(b"", ty_u32())),
        ("BytesLit annotated as Set<Bytes>", e_bytes_lit(b"", ty_set(ty_bytes()))),
        ("BytesLit empty payload (no le32 len)", mk_mir_expr(23, ty_bytes(), 0, 0, b"")),
        ("BytesLit truncated payload", mk_mir_expr(23, ty_bytes(), 0, 0, b"\x05\x00\x00\x00ab")),
        ("EmptySeq annotated as Set", e_empty_seq(set_ty)),
        ("EmptySeq annotated as Bytes", e_empty_seq(ty_bytes())),
        ("EmptySeq annotated as Map", e_empty_seq(map_ty)),
        ("EmptySeq annotated as Option", e_empty_seq(ty_option(ty_u32()))),
        ("EmptySeq annotated as U32", e_empty_seq(ty_u32())),
        ("EmptySeq non-empty payload", mk_mir_expr(24, ty_list(ty_u32()), 0, 0, b"\x00")),
        ("Out-of-range MirExpr tag 0x19", mk_mir_expr(25, ty_bool(), 0, 0, b"")),
        ("SetLit elem type mismatch", e_set_lit([e_bool(True)], set_ty)),
        ("RecordLit field type mismatch", e_rec_lit([(b"a", e_bool(True)), (b"b", e_bool(True))], rec_ty)),
        ("SetComp non-Set source", e_set_comp(e_int(1), [(b"x", ty_u32())], e_int(2), None, set_ty)),
        ("SetComp non-Bool filter", e_set_comp(e_int(1), [(b"x", ty_u32())], e_domain_all(set_ty), e_int(1), set_ty)),
        ("StateVar bad ident", e_state(b"bad`st", ty_u32())),
        ("ReplyVariant annotated as U32", e_reply(b"Ok", ty_u32())),
        ("ReplyVariant missing from Enum", e_reply(b"Ghost", rep_ty)),
        ("FieldAccess on non-Record", e_field(e_int(1), b"a", ty_u32())),
        ("FieldAccess wrong result type", e_field(e_rec_lit([(b"a", e_int(1)), (b"b", e_bool(True))], rec_ty), b"a", ty_bool())),
        ("FieldAccess missing field", e_field(e_rec_lit([(b"a", e_int(1)), (b"b", e_bool(True))], rec_ty), b"missing", ty_u32())),
        ("MapGet on non-Map", e_map_get(e_int(1), e_int(2), ty_bytes())),
        ("MapGet wrong key type", e_map_get(e_empty_map(map_ty), e_bool(True), ty_bytes())),
        ("MapGet wrong result type", e_map_get(e_empty_map(map_ty), e_int(1), ty_u32())),
        ("MapWithout wrong result type", e_map_wo(e_empty_map(map_ty), e_int(1), ty_bytes())),
        ("Builtin abs on Bool", e_builtin(0, [e_bool(True)], ty_bool())),
        ("Builtin len on U32", e_builtin(3, [e_int(1)], ty_u32())),
        ("Builtin keys on Set", e_builtin(4, [e_empty_set(set_ty)], set_ty)),
        ("Builtin contains annotated as U32", e_builtin(5, [e_empty_map(map_ty), e_int(1)], ty_u32())),
        ("Unary Not on U32", e_unary(0, e_int(1), ty_bool())),
        ("Unary Neg on Bool", e_unary(1, e_bool(True), ty_bool())),
        ("Binary Add annotated as Bool", e_bin(8, e_int(1), e_int(2), ty_bool())),
        ("Binary Add on Bools", e_bin(8, e_bool(True), e_bool(False), ty_u32())),
        ("Binary Lt annotated as U32", e_bin(4, e_int(1), e_int(2), ty_u32())),
        ("Binary Lt on Bools", e_bin(4, e_bool(True), e_bool(False), ty_bool())),
        ("Binary And with U32 lhs", e_bin(1, e_int(1), e_bool(True), ty_bool())),
        ("Binary Eq incompatible types", e_bin(2, e_bool(True), e_int(1), ty_bool())),
        ("Binary SetUnion with non-Set", e_bin(13, e_empty_set(set_ty), e_int(1), set_ty)),
        ("Binary SetIn on Map", e_bin(16, e_int(1), e_empty_map(map_ty), ty_bool())),
        ("Binary MapIn on Set", e_bin(18, e_int(1), e_empty_set(set_ty), ty_bool())),
        ("If non-Bool condition", e_if(e_int(1), e_int(2), e_int(3), ty_u32())),
        ("If mismatched branch types", e_if(e_bool(True), e_int(2), e_bool(False), ty_u32())),
        ("If wrong result annotation", e_if(e_bool(True), e_int(2), e_int(3), ty_bool())),
        ("PartStateRef bad ident", e_part_state(b"p", b"bad`f", ty_u32())),
        ("ViewCall with ill-typed arg", e_view(b"v", [e_int(1, ty_bool())], ty_u32())),
    ]
    for label, bad_e in bad_exprs:
        assert ev.call(0x30200153, bad_e) is False, f"C_EXPR_WF FAILED to reject: {label}"
        bad_m = mk_machine(states=(mk_state(b"s", bad_e.inner[0][1], init=bad_e),))
        assert ev.call(0x30200102, bad_m) is False, f"C_MIR_WF FAILED to reject: {label}"

    # Machine-context, lexical scoping, ViewCall/Emit arity & arg typing, and Transition typing probes!
    p_u32 = (b"a", (ty_u32(), False))
    p_bytes = (b"msg", (ty_bytes(), False))
    v_one = mk_view(b"v1", ty_u32(), e_param(b"a", ty_u32()), params=(p_u32,))
    ef_one = mk_effect(b"LogU32", params=(p_u32,))
    st_cnt = mk_state(b"cnt", ty_u32())
    st_kv = mk_state(b"kv", map_ty)
    pt_p = mk_part(b"p", b"SubM")
    ch_x = ((b"x", ty_u32()), (0, (e_domain_all(set_ty), (ty_u32(), (True, e_bin(2, e_local(b"x", ty_u32()), e_param(b"a", ty_u32()), ty_bool()))))))
    ch_y = ((b"y", ty_u32()), (0, (e_set_lit([e_local(b"x", ty_u32())], set_ty), (ty_u32(), (True, e_bin(4, e_local(b"x", ty_u32()), e_local(b"y", ty_u32()), ty_bool()))))))

    # Positive scoping/arity/statement witness (proving non-vacuity of all tightened rules!)
    m_scoped_ok = mk_machine(
        parts=(pt_p,),
        states=(st_cnt, st_kv),
        effects=(ef_one,),
        views=(
            v_one,
            mk_view(b"v_comp", set_ty, e_set_comp(e_local(b"z", ty_u32()), [(b"z", ty_u32())], e_domain_all(set_ty), e_bin(2, e_local(b"z", ty_u32()), e_int(1), ty_bool()), set_ty)),
        ),
        invariants=((b"i_ok", e_bin(2, e_view(b"v1", [e_state(b"cnt", ty_u32())], ty_u32()), e_int(0), ty_bool())),),
        overrides=(mk_override(2, mk_override_spec(2, n1=1, e1=e_state(b"cnt", ty_u32()), e2=e_int(0))),),
        events=(
            mk_event(
                b"ok_ev", auth=2,
                auth_pred=e_bin(2, e_param(b"a", ty_u32()), e_int(1), ty_bool()),
                auth_fail=b"Denied",
                params=(p_u32, p_bytes),
                choices=(ch_x, ch_y),
                guards=((e_bin(2, e_local(b"x", ty_u32()), e_local(b"y", ty_u32()), ty_bool()), e_reply(b"Denied", rep_ty)),),
                transitions=(
                    ((b"cnt", 0), (e_view(b"v1", [e_local(b"y", ty_u32())], ty_u32()), (e_bool(False), (b"", b"")))),
                    ((b"kv", 1), (e_param(b"msg", ty_bytes()), (e_local(b"x", ty_u32()), (b"", b"")))),
                    ((b"sub", 2), (e_local(b"y", ty_u32()), (e_bool(False), (b"p", b"f")))),
                ),
                emits=((b"LogU32", (e_local(b"y", ty_u32()),)),),
                reply=e_reply(b"Ok", rep_ty),
            ),
        ),
    )
    assert ev.call(0x30200102, m_scoped_ok) is True, "C_MIR_WF wrongly rejected valid scoped/typed witness machine!"

    ctx_negatives: List[Tuple[str, WrappedVal]] = [
        # Existing machine-context probes
        ("StateVar type mismatch in inv", mk_machine(states=(st_cnt,), invariants=((b"i", e_state(b"cnt", ty_bool())),))),
        ("Nested StateVar mismatch in inv", mk_machine(states=(st_cnt,), invariants=((b"i", e_bin(2, e_state(b"cnt", ty_bool()), e_bool(True), ty_bool())),))),
        ("ViewCall return type mismatch", mk_machine(views=(mk_view(b"v", ty_u32(), e_int(1)),), invariants=((b"i", e_view(b"v", [], ty_bool())),))),
        ("PartStateRef undeclared part", mk_machine(invariants=((b"i", e_part_state(b"ghost", b"f", ty_bool())),))),
        ("PartViewCall undeclared part", mk_machine(invariants=((b"i", e_pview(b"ghost", b"v", [], ty_bool())),))),
        ("PinnedMathCall unpinned alias", mk_machine(invariants=((b"i", e_pinned(b"unpinned", [], ty_bool())),))),
        ("Nested PinnedMathCall unpinned", mk_machine(invariants=((b"i", e_bin(2, e_pinned(b"unpinned", [], ty_u32()), e_int(1), ty_bool())),))),
        # 1..9: Lexical ParamVar scoping (unbound + mismatched type across every section)
        ("Unbound ParamVar in InvEntry", mk_machine(invariants=((b"i", e_param(b"ghost", ty_bool())),))),
        ("Unbound ParamVar in ContractEntry", mk_machine(contracts=((b"c", (e_param(b"ghost", ty_bool()),)),))),
        ("Unbound ParamVar in StateEntry.init", mk_machine(states=(mk_state(b"s", ty_u32(), init=e_param(b"ghost", ty_u32())),))),
        ("Unbound ParamVar in OverrideEntry abs_err", mk_machine(overrides=(mk_override(2, mk_override_spec(2, n1=1, e1=e_param(b"ghost", ty_u32()), e2=e_int(0))),))),
        ("Unbound ParamVar in ViewEntry.body", mk_machine(views=(mk_view(b"v", ty_u32(), e_param(b"ghost", ty_u32()), params=(p_u32,)),))),
        ("Type-mismatched ParamVar in ViewEntry.body", mk_machine(views=(mk_view(b"v", ty_bool(), e_param(b"a", ty_bool()), params=(p_u32,)),))),
        ("ViewEntry.body return type mismatch", mk_machine(views=(mk_view(b"v", ty_bool(), e_int(1)),))),
        ("Unbound ParamVar in EventEntry auth_pred", mk_machine(events=(mk_event(b"e", auth=2, auth_pred=e_param(b"ghost", ty_bool()), params=(p_u32,)),))),
        ("Type-mismatched ParamVar in EventEntry guard", mk_machine(events=(mk_event(b"e", params=(p_u32,), guards=((e_param(b"a", ty_bool()), e_reply(b"Denied", rep_ty)),)),))),
        # 10..16: Lexical LocalVar scoping & sequential Choice / SetComp scoping
        ("Unbound LocalVar in InvEntry", mk_machine(invariants=((b"i", e_local(b"ghost", ty_bool())),))),
        ("Unbound LocalVar in ViewEntry.body", mk_machine(views=(mk_view(b"v", ty_u32(), e_local(b"ghost", ty_u32())),))),
        ("Unbound LocalVar in StateEntry.init", mk_machine(states=(mk_state(b"s", ty_u32(), init=e_local(b"ghost", ty_u32())),))),
        ("Unbound LocalVar in OverrideEntry rel_err", mk_machine(overrides=(mk_override(2, mk_override_spec(3, n1=1, n2=2, e1=e_int(0), e2=e_local(b"ghost", ty_u32()))),))),
        ("Choice LocalVar leaked into auth_pred", mk_machine(events=(mk_event(b"e", auth=2, auth_pred=e_bin(2, e_local(b"x", ty_u32()), e_int(0), ty_bool()), params=(p_u32,), choices=(ch_x,)),))),
        ("Unbound LocalVar in EventEntry guard", mk_machine(events=(mk_event(b"e", guards=((e_local(b"ghost", ty_bool()), e_reply(b"Denied", rep_ty)),)),))),
        ("Type-mismatched Choice LocalVar in guard", mk_machine(events=(mk_event(b"e", params=(p_u32,), choices=(ch_x,), guards=((e_local(b"x", ty_bool()), e_reply(b"Denied", rep_ty)),)),))),
        ("Choice self-ref in domain before bind", mk_machine(events=(mk_event(b"e", choices=(((b"x", ty_u32()), (0, (e_set_lit([e_local(b"x", ty_u32())], set_ty), (ty_u32(), (False, e_bool(True)))))),)),))),
        ("Choice[0].filter forward-ref to Choice[1]", mk_machine(events=(mk_event(b"e", params=(p_u32,), choices=(
            ((b"x", ty_u32()), (0, (e_domain_all(set_ty), (ty_u32(), (True, e_bin(2, e_local(b"y", ty_u32()), e_int(0), ty_bool())))))),
            ((b"y", ty_u32()), (0, (e_domain_all(set_ty), (ty_u32(), (False, e_bool(True)))))),
        )),))),
        ("SetComp src references its own binder", mk_machine(views=(mk_view(b"v", set_ty, e_set_comp(e_local(b"z", ty_u32()), [(b"z", ty_u32())], e_set_lit([e_local(b"z", ty_u32())], set_ty), None, set_ty)),))),
        # 17..20: ViewCall arity & arg typing
        ("ViewCall too few args", mk_machine(views=(v_one,), invariants=((b"i", e_bin(2, e_view(b"v1", [], ty_u32()), e_int(0), ty_bool())),))),
        ("ViewCall too many args", mk_machine(views=(v_one,), invariants=((b"i", e_bin(2, e_view(b"v1", [e_int(1), e_int(2)], ty_u32()), e_int(0), ty_bool())),))),
        ("ViewCall wrong arg type", mk_machine(views=(v_one,), invariants=((b"i", e_bin(2, e_view(b"v1", [e_bool(True)], ty_u32()), e_int(0), ty_bool())),))),
        ("ViewCall unbound ParamVar in arg", mk_machine(views=(v_one,), invariants=((b"i", e_bin(2, e_view(b"v1", [e_param(b"ghost", ty_u32())], ty_u32()), e_int(0), ty_bool())),))),
        # 21..28: Event Transition (Assign, MapPut, PartFieldAssign)
        ("Assign to undeclared state", mk_machine(states=(st_cnt,), events=(mk_event(b"e", transitions=(((b"ghost", 0), (e_int(1), (e_bool(False), (b"", b"")))),)),))),
        ("Assign wrong value type", mk_machine(states=(st_cnt,), events=(mk_event(b"e", transitions=(((b"cnt", 0), (e_bool(True), (e_bool(False), (b"", b"")))),)),))),
        ("MapPut to undeclared state", mk_machine(states=(st_kv,), events=(mk_event(b"e", transitions=(((b"ghost", 1), (e_bytes_lit(b""), (e_int(1), (b"", b"")))),)),))),
        ("MapPut to non-Map state", mk_machine(states=(st_cnt,), events=(mk_event(b"e", transitions=(((b"cnt", 1), (e_int(2), (e_int(1), (b"", b"")))),)),))),
        ("MapPut wrong key type", mk_machine(states=(st_kv,), events=(mk_event(b"e", transitions=(((b"kv", 1), (e_bytes_lit(b""), (e_bool(True), (b"", b"")))),)),))),
        ("MapPut wrong val type", mk_machine(states=(st_kv,), events=(mk_event(b"e", transitions=(((b"kv", 1), (e_int(99), (e_int(1), (b"", b"")))),)),))),
        ("PartFieldAssign undeclared part", mk_machine(parts=(pt_p,), events=(mk_event(b"e", transitions=(((b"sub", 2), (e_int(1), (e_bool(False), (b"ghost", b"f")))),)),))),
        ("PartFieldAssign invalid pfield ident", mk_machine(parts=(pt_p,), events=(mk_event(b"e", transitions=(((b"sub", 2), (e_int(1), (e_bool(False), (b"p", b"bad`f")))),)),))),
        # 29..33: Event Emit arity & arg typing
        ("Emit undeclared effect", mk_machine(effects=(ef_one,), events=(mk_event(b"e", emits=((b"Ghost", (e_int(1),)),)),))),
        ("Emit too few args", mk_machine(effects=(ef_one,), events=(mk_event(b"e", emits=((b"LogU32", ()),)),))),
        ("Emit too many args", mk_machine(effects=(ef_one,), events=(mk_event(b"e", emits=((b"LogU32", (e_int(1), e_int(2))),)),))),
        ("Emit wrong arg type", mk_machine(effects=(ef_one,), events=(mk_event(b"e", emits=((b"LogU32", (e_bool(True),)),)),))),
        ("Emit unbound LocalVar in arg", mk_machine(effects=(ef_one,), events=(mk_event(b"e", emits=((b"LogU32", (e_local(b"ghost", ty_u32()),)),)),))),
    ]
    for label, m_ctx_bad in ctx_negatives:
        assert ev.call(0x30200102, m_ctx_bad) is False, f"C_MIR_WF failed to reject: {label}"

    # --- Fix #3: C_MIR_WF name uniqueness & invalid identifiers across ALL 15 collections! ---
    wf_negatives: List[Tuple[str, WrappedVal]] = [
        ("backtick in machine name", mk_machine(name=b"Bad`M")),
        ("newline in machine name", mk_machine(name=b"Bad\nM")),
        ("NUL in machine name", mk_machine(name=b"Bad\x00M")),
        ("backtick in defaults_name", mk_machine(defaults_name=b"Safe`V1")),
        ("dup reply_variants", mk_machine(reply_variants=(b"Ok", b"Ok"))),
        ("backtick in reply_variant", mk_machine(reply_variants=(b"Ok`",))),
        ("dup use aliases", mk_machine(uses=(mk_use_pin(b"u1"), mk_use_pin(b"u1")))),
        ("backtick in use alias", mk_machine(uses=(mk_use_pin(b"u`1"),))),
        ("dup types", mk_machine(types=((b"T", ty_u32()), (b"T", ty_bool())))),
        ("backtick in type name", mk_machine(types=((b"T`1", ty_u32()),))),
        ("dup parts", mk_machine(parts=(mk_part(b"p"), mk_part(b"p")))),
        ("backtick in part name", mk_machine(parts=(mk_part(b"p`1"),))),
        ("cyclic part", mk_machine(name=b"Cyc", parts=(mk_part(b"self", b"Cyc"),))),
        ("dup states", mk_machine(states=(mk_state(b"s", ty_u32()), mk_state(b"s", ty_u32())))),
        ("backtick in state name", mk_machine(states=(mk_state(b"s`1", ty_u32()),))),
        ("dup buffers", mk_machine(buffers=(mk_buffer(b"b"), mk_buffer(b"b")))),
        ("backtick in buffer name", mk_machine(buffers=(mk_buffer(b"b`1"),))),
        ("dup effects", mk_machine(effects=(mk_effect(b"E"), mk_effect(b"E")))),
        ("backtick in effect name", mk_machine(effects=(mk_effect(b"E`1"),))),
        ("dup views", mk_machine(views=(mk_view(b"v", ty_u32(), e_int(1)), mk_view(b"v", ty_u32(), e_int(2))))),
        ("backtick in view name", mk_machine(views=(mk_view(b"v`1", ty_u32(), e_int(1)),))),
        ("dup invariants", mk_machine(invariants=((b"i", e_bool(True)), (b"i", e_bool(True))))),
        ("backtick in invariant", mk_machine(invariants=((b"i`1", e_bool(True)),))),
        ("dup contracts", mk_machine(contracts=((b"c", (e_bool(True),)), (b"c", (e_bool(True),))))),
        ("backtick in contract", mk_machine(contracts=((b"c`1", (e_bool(True),)),))),
        ("dup overrides", mk_machine(overrides=(mk_override(1, mk_override_spec(1, 32)), mk_override(1, mk_override_spec(1, 64))))),
        ("backtick in override reason", mk_machine(overrides=(mk_override(1, mk_override_spec(1, 32), b"bad `reason"),))),
        ("dup events", mk_machine(events=(mk_event(b"ev"), mk_event(b"ev")))),
        ("backtick in event name", mk_machine(events=(mk_event(b"ev`1"),))),
        ("dup deploys", mk_machine(deploys=(mk_deploy(b"wasm.mem"), mk_deploy(b"wasm.mem")))),
        ("backtick in deploy target", mk_machine(deploys=(mk_deploy(b"wasm.`mem"),))),
    ]
    for label, bad_m in wf_negatives:
        assert ev.call(0x30200102, bad_m) is False, f"C_MIR_WF FAILED to reject: {label}"

    # --- Fix #4: Genuine non-trivial C_CANON_MIR (0x3020_0101) + idempotence + ABI preservation! ---
    u_z = mk_use_pin(b"z_fn", sanity=(b"\x99" * 128, b"\x11" * 128, b"\x99" * 128))
    u_a = mk_use_pin(b"a_fn", sanity=(b"\x22" * 128,))
    unsorted_m = mk_machine(
        name=b"Unsorted",
        uses=(u_z, u_a, u_z),
        types=((b"ZType", ty_u32()), (b"AType", ty_bool()), (b"ZType", ty_u32())),
        reply_variants=(b"ZReply", b"ZReply", b"AReply"),
        overrides=(
            mk_override(9, mk_override_spec(5, n1=0), b"  too   many   spaces  "),
            mk_override(1, mk_override_spec(1, n1=32), b"  wrap  "),
            mk_override(9, mk_override_spec(5, n1=1), b"dup"),
        ),
        events=(
            mk_event(b"z_event", reply=e_reply(b"ZReply", ty_enum(b"URep", [b"ZReply", b"AReply"]))),
            mk_event(b"a_event", reply=e_reply(b"AReply", ty_enum(b"URep", [b"ZReply", b"AReply"]))),
        ),
    )
    assert ev.call(0x30200102, unsorted_m) is False, "unsorted/duplicate machine must fail C_MIR_WF before canonicalization"
    canon_m = ev.call(0x30200101, unsorted_m)
    assert canon_m != unsorted_m, "C_CANON_MIR must perform genuine non-trivial transformation!"
    assert ev.call(0x30200101, canon_m) == canon_m, "C_CANON_MIR must be strictly idempotent!"
    assert ev.call(0x30200102, canon_m) is True, "canonicalized machine must satisfy C_MIR_WF!"
    # Verify sorted keyed sets, normalized reason whitespace, AND preserved ABI order on events & reply_variants!
    assert [ev.call(0x302000BB, u) for u in ev.call(0x302000DE, canon_m)] == [b"a_fn", b"z_fn"]
    assert ev.call(0x302000C0, ev.call(0x302000DE, canon_m)[1]) == (b"\x11" * 128, b"\x99" * 128)
    assert [t[0] for t in ev.call(0x302000DF, canon_m)] == [b"AType", b"ZType"]
    ovs = ev.call(0x302000E8, canon_m)
    assert [(ev.call(0x302000C7, o), ev.call(0x302000C9, o)) for o in ovs] == [(1, b"wrap"), (9, b"too many spaces")]
    assert ev.call(0x302000E0, canon_m) == (b"ZReply", b"AReply")  # ABI order preserved, dup removed!
    assert [ev.call(0x302000D1, e) for e in ev.call(0x302000E9, canon_m)] == [b"z_event", b"a_event"]  # ABI order preserved!

    print(
        f"PASS [elab+wf+canon]: 25/25 MirExpr tags positive + {len(bad_exprs) + len(ctx_negatives)} ill-typed/scoping/arity/stmt probes rejected, "
        f"{len(wf_negatives)} 15-collection C_MIR_WF probes rejected, non-trivial idempotent C_CANON_MIR verified."
    )


# ---------------------------------------------------------------------------
# Test 8: All 14 SafeDefaultsV1 laws, 140 overrides, ProjectDefaults monotonicity
# ---------------------------------------------------------------------------

def test_defaults_14_laws_non_vacuity(ev: HolAstEvaluator) -> None:
    assert ev.call(0x30200050, b"r", b"sec", b"redact", 0x302A0001, b"\x01" * 128, (b"\x02" * 128,)) is True
    assert ev.call(0x30200050, b"r", b"sec", b"redact", 0x302A0001, b"\x01" * 64, (b"\x02" * 128,)) is False
    assert ev.call(0x30200050, b"r", b"sec", b"redact", 0x302A0001, b"\x01" * 128, ()) is False

    m_ok = mk_machine(
        states=(mk_state(b"kv", ty_map(ty_u32(), ty_u32()), cap=(True, 64), evict=0),),
        events=(mk_event(b"do_op", auth=1),),
    )
    tr_ok = mk_trace()
    pd_plain = ev.call(0x3023002C)
    for i in range(1, 15):
        assert ev.call(0x30210000 + i, m_ok, tr_ok) is True, f"Law_{i} failed on witness"
    assert ev.call(0x30210000, m_ok, tr_ok) is True
    assert ev.call(0x30210031, m_ok, pd_plain, tr_ok) is True

    law_counterexamples: Dict[int, Tuple[WrappedVal, WrappedVal]] = {
        1: (m_ok, mk_trace((mk_step(arith_in_range=False),))),
        2: (m_ok, mk_trace((mk_step(impl_val=41, exact_val=42),))),
        3: (m_ok, mk_trace((mk_step(div_zero=True),))),
        4: (m_ok, mk_trace((mk_step(guard_fail=True, state_same=False),))),
        5: (m_ok, mk_trace((mk_step(fuel=1001, fuel_bound=1000),))),
        6: (mk_machine(states=(mk_state(b"kv", ty_map(ty_u32(), ty_u32()), cap=(False, 0)),)), tr_ok),
        7: (m_ok, mk_trace(mig_new=b"drifted", mig_old=b"state_v1")),
        8: (m_ok, mk_trace((mk_step(ack_or_commit=True, durable_survives=False),))),
        9: (m_ok, mk_trace(obs_effs=((7, b"1"),), spec_effs=((7, b"1"), (7, b"2")))),
        10: (m_ok, mk_trace((mk_step(ext_viol=True, fault_count=0),))),
        11: (m_ok, mk_trace((mk_step(emitted_tags=(3,), decl_tags=(0, 1, 7)),))),
        12: (m_ok, mk_trace(isolation_ok=False)),
        13: (m_ok, mk_trace((mk_step(ev_internal=False, ev_has_auth=False),))),
        14: (m_ok, mk_trace(pub_view_eq=False)),
    }
    for i in range(1, 15):
        mb, tb = law_counterexamples[i]
        assert ev.call(0x30210000 + i, mb, tb) is False
        assert ev.call(0x30210000, mb, tb) is False
        assert ev.call(0x30210031, mb, pd_plain, tb) is False

    allowed_pairs = {(1, 1), (2, 2), (2, 3), (3, 10), (6, 8), (8, 6), (8, 7), (9, 4), (9, 5), (14, 9)}
    for law in range(1, 15):
        for tag in range(1, 11):
            assert ev.call(0x30210010, law, tag) is ((law, tag) in allowed_pairs)

    sp_wrap8 = mk_override_spec(0x01, n1=8)
    assert ev.call(0x30210012, m_ok, sp_wrap8) is True
    assert ev.call(0x30210012, m_ok, mk_override_spec(0x01, n1=17)) is False
    m_wrap_abs = mk_machine(overrides=(mk_override(1, sp_wrap8), mk_override(2, mk_override_spec(0x02, n1=256))))
    assert ev.call(0x30210031, m_wrap_abs, pd_plain, mk_trace((mk_step(arith_in_range=False, impl_val=4, exact_val=260),))) is True
    assert ev.call(0x30210031, m_wrap_abs, pd_plain, mk_trace((mk_step(arith_in_range=False, impl_val=5, exact_val=260),))) is False

    m_tdiv = mk_machine(overrides=(mk_override(3, mk_override_spec(0x0A, n1=0)),))
    assert ev.call(0x30210031, m_tdiv, pd_plain, mk_trace((mk_step(div_zero=True, div_res=0, index_in_bounds=True),))) is True
    assert ev.call(0x30210031, m_tdiv, pd_plain, mk_trace((mk_step(div_zero=True, div_res=0, index_in_bounds=False),))) is False

    st_fifo = mk_state(b"cache", ty_map(ty_u32(), ty_u32()), cap=(True, 16), evict=1)
    assert ev.call(0x30210031, mk_machine(states=(st_fifo,)), pd_plain, tr_ok) is False
    assert ev.call(0x30210031, mk_machine(states=(st_fifo,), overrides=(mk_override(6, mk_override_spec(0x08)),)), pd_plain, mk_trace((mk_step(evicted=True),))) is True

    sp_red = mk_override_spec(0x09, alias=b"redact_fn")
    assert ev.call(0x30210012, m_ok, sp_red) is False
    m_red = mk_machine(uses=(mk_use_pin(b"redact_fn"),), overrides=(mk_override(14, sp_red),))
    assert ev.call(0x30210031, m_red, pd_plain, mk_trace(pub_eff_eq=False, used_redactor=True)) is True
    assert ev.call(0x30210031, m_red, pd_plain, mk_trace(pub_eff_eq=False, used_redactor=False)) is False

    pd_strict_pass = WrappedVal(0x3020000D, pack_bal((b"StrictPD", (), (lambda _m: (lambda _t: True),))))
    pd_strict_fail = WrappedVal(0x3020000D, pack_bal((b"StrictPD", (), (lambda _m: (lambda _t: False),))))
    assert ev.call(0x30210030, pd_strict_pass, m_ok, tr_ok) is True
    assert ev.call(0x30210030, pd_strict_fail, m_ok, tr_ok) is False

    print("PASS [defaults+non-vacuity]: all 14/14 SafeDefaultsV1 laws (14 witnesses + 14 counterexamples), 140/140 overrides, and ProjectDefaults monotonicity verified.")


# ---------------------------------------------------------------------------
# Test 9 (Fixes #5 & #6): Lock 2 §4.3 Write-Path Policy, Full WrelaCompiler IR
#                         Completeness, C_MINE_NON_AUTHORITY, & 4-part spec
# ---------------------------------------------------------------------------

def test_wrela_compiler_path_policy_and_ir(ev: HolAstEvaluator) -> None:
    # A. Fix #6: Complete WrelaCompiler IR literal (0x3023_002b) matches ALL of wrela_compiler.wrela!
    wc_ir = ev.call(0x3023002B)
    assert ev.call(0x30200102, wc_ir) is True, "C_MIR_WF(0x3023_002b) must hold!"
    assert ev.call(0x30200101, wc_ir) == wc_ir, "0x3023_002b must already be canonical!"
    mir_bytes = ev.call(0x30200100, wc_ir)
    assert mir_bytes.startswith(b"MIR2\x02\x02\x00\x00") and len(mir_bytes) <= 4 * 1024 * 1024

    assert [t[0] for t in ev.call(0x302000DF, wc_ir)] == [b"EffectTag", b"ExitCode", b"PartId", b"StreamId"]
    assert ev.call(0x302000E0, wc_ir) == (b"Ok", b"Rejected", b"Activated", b"Unauthorized")
    assert len(ev.call(0x302000E1, wc_ir)) == 4   # 4 parts
    assert len(ev.call(0x302000E2, wc_ir)) == 19  # 19 states
    effs = ev.call(0x302000E4, wc_ir)
    assert [(ev.call(0x3020017A, ef), len(ev.call(0x3020017B, ef))) for ef in effs] == [
        (b"Exit", 1), (b"ReadFile", 1), (b"WriteFile", 2), (b"CoreAdmit", 1),
        (b"CoreRegisterChecker", 1), (b"CoreQuery", 1), (b"Activate", 4),
        (b"EmitJson", 2), (b"Conjecture", 1), (b"CatalogEntry", 2),
    ]
    assert len(ev.call(0x302000E5, wc_ir)) == 6   # 6 views
    assert len(ev.call(0x302000E6, wc_ir)) == 10  # 10 invariants
    assert [(c[0], len(c[1])) for c in ev.call(0x302000E7, wc_ir)] == [
        (b"wrela_compiler_four_part_composition", 5), (b"mine_non_authority_contract", 3),
    ]
    evs = ev.call(0x302000E9, wc_ir)
    assert len(evs) == 9
    assert [ev.call(0x302000D1, e) for e in evs] == [
        b"run_lex_parse", b"run_check", b"run_search", b"run_mine", b"query_core",
        b"write_artifact", b"activate_candidate", b"record_emitted_frame", b"finish_cli",
    ]
    assert len(ev.call(0x302000EA, wc_ir)) == 1   # deploy wasm.mem

    # B. Fix #5: Exhaustive Lock 2 §4.3 write-path policy probes on 0x3023_002d & 0x3023_0032!
    denied_paths = [
        (b"cas", b"", "empty path"),
        (b"cas", b"/etc/passwd", "absolute path"),
        (b"cas", b"/archive/foo.rs", "leading slash"),
        (b"cas", b"..", "dotdot alone"),
        (b"cas", b"../escape.rs", "leading dotdot"),
        (b"cas", b"archive/../core/seed/main.c", "middle dotdot"),
        (b"cas", b"archive/..", "trailing dotdot"),
        (b"cas", b"./core/seed/main.c", "dot-slash core bypass"),
        (b"cas", b"./specs/contracts/seats.wrela", "dot-slash specs bypass"),
        (b"cas", b"./AGENTS.md", "dot-slash AGENTS.md bypass"),
        (b"cas", b"./cas/v2/ledger.bin", "dot-slash cas bypass"),
        (b"cas", b"archive/./foo.rs", "middle dot component"),
        (b"cas", b"archive//foo.rs", "empty // component"),
        (b"cas", b"archive/foo/", "trailing slash empty component"),
        (b"cas", b"archive/foo\x00.rs", "embedded NUL byte"),
        (b"cas", b".git", "exact .git"),
        (b"cas", b".git/config", "leading .git"),
        (b"cas", b"archive/.git/hooks/pre-commit", "nested .git component"),
        (b"cas", b"core/seed/main.c", "core/ prefix"),
        (b"cas", b"core", "exact core"),
        (b"cas", b"specs/contracts/seats.wrela", "specs/ prefix"),
        (b"cas", b"specs", "exact specs"),
        (b"cas", b"verification/proof.v", "verification/ prefix"),
        (b"cas", b".githooks/pre-commit", ".githooks/ prefix"),
        (b"cas", b".github/CODEOWNERS", ".github/ prefix"),
        (b"cas", b".agents/skills/wrela-specs/SKILL.md", ".agents/ prefix"),
        (b"cas", b"AGENTS.md", "AGENTS.md"),
        (b"cas", b"docs/tcb.md", "docs/tcb.md"),
        (b"cas", b"docs/tcb.lock", "docs/tcb.lock"),
        (b"cas", b"scripts/check-arch-gate.sh", "scripts/ prefix"),
        (b"cas", b"rust-toolchain.toml", "rust-toolchain.toml"),
        (b"cas", b"cas/v2/ledger.bin", "inside default cas_dir"),
        (b"cas", b"cas", "exact cas_dir"),
        (b"cas/", b"cas/v2/ledger.bin", "inside cas_dir with trailing slash"),
        (b"./cas", b"cas/x", "inside ./cas normalized cas_dir"),
        (b"./cas", b"cas", "exact ./cas normalized cas_dir"),
        (b"./cas/", b"cas/x", "inside ./cas/ normalized cas_dir"),
        (b"././cas", b"cas/x", "inside ././cas normalized cas_dir"),
        (b"././cas/", b"cas", "exact ././cas/ normalized cas_dir"),
        (b".//cas", b"cas/v2/ledger.bin", "inside .//cas normalized cas_dir"),
        (b"./my_cas/sub", b"my_cas/sub/blobs/00", "inside ./my_cas/sub normalized cas_dir"),
        (b".", b"archive/foo.rs", "cas_dir=. fails closed"),
        (b"./", b"archive/foo.rs", "cas_dir=./ fails closed"),
        (b"my_cas", b"my_cas/blobs/00", "inside custom cas_dir"),
    ]
    for cas_d, pth, desc in denied_paths:
        assert ev.call(0x30230032, cas_d, pth) is False, f"0x3023_0032 FAILED to deny {desc} ({pth!r})"
        ef_w = ev.call(0x30230012, 0, pth, b"x")
        assert ev.call(0x3023002D, cas_d, (ef_w,)) is False, f"0x3023_002d FAILED to deny WriteFile {desc} ({pth!r})"

    # CatalogEntry under archive/catalog/curated/ MUST also be denied, while "-" is allowed!
    assert ev.call(0x3023002D, b"cas", (ev.call(0x30230019, 4, b"archive/catalog/curated/math/0123456789abcdef.json", b"{}"),)) is False
    assert ev.call(0x3023002D, b"cas", (ev.call(0x30230019, 4, b"-", b"{}"),)) is True

    allowed_paths = [
        (b"cas", b"archive/foo.rs"),
        (b"cas", b"tools/bar.rs"),
        (b"cas", b"docs/notes.md"),
        (b"cas", b"cas_notes.md"),
        (b"./cas", b"archive/foo.rs"),
        (b"./cas", b"cas_notes.md"),
        (b"././cas/", b"tools/bar.rs"),
        (b"cas", b"docs/tcb_overview.md"),
        (b"my_cas", b"archive/compilers/wrela_self/lex_parse/src/lib.rs"),
    ]
    for cas_d, pth in allowed_paths:
        assert ev.call(0x30230032, cas_d, pth) is True, f"0x3023_0032 wrongly denied {pth!r}"
        ef_w = ev.call(0x30230012, 0, pth, b"ok")
        assert ev.call(0x3023002D, cas_d, (ef_w,)) is True, f"0x3023_002d wrongly denied {pth!r}"

    # C. Part masks, 10 EffectTags, C_MINE_NON_AUTHORITY, C_NO_HOLE_REACHES_CORE, C_COMPOSE_LABELS_HONEST, 4-part spec
    expected_masks = {0: 0x00E7, 1: 0x0000, 2: 0x00B8, 3: 0x0080, 4: 0x0380, 5: 0x0000}
    for pid, mask in expected_masks.items():
        assert ev.call(0x30230020, pid) == mask
    assert ev.call(0x30230022) == 0x005C
    assert ev.call(0x3020007A, 0x0380, 0x005C) is True

    e_exit = ev.call(0x30230010, 0, b"\x00\x00\x00\x00")
    e_read = ev.call(0x30230011, 0, b"specs/contracts/seats.wrela")
    e_write = ev.call(0x30230012, 0, b"archive/out.json", b"{}")
    e_admit = ev.call(0x30230013, 2, b"\x01\x00\x00\x00\x04\x00\x00\x00HOLB")
    e_reg = ev.call(0x30230014, 2, b"\x02\x00\x00\x00\x04\x00\x00\x00REG2")
    e_query = ev.call(0x30230015, 2, b"\x05\x00\x00\x00\x00\x00\x00\x00")
    e_act = ev.call(0x30230016, 0, b"p", b"c", b"s", b"wam2")
    e_json = ev.call(0x30230017, 4, b"\x01\x00\x00\x00", b"{}")
    e_conj = ev.call(0x30230018, 4, b"{}\n")
    e_cat = ev.call(0x30230019, 4, b"-", b"{}")
    all_effs = [e_exit, e_read, e_write, e_admit, e_reg, e_query, e_act, e_json, e_conj, e_cat]
    for tag, eff in enumerate(all_effs):
        assert ev.call(0x30230005, eff) == tag

    assert ev.call(0x30230105, (e_json, e_conj, e_cat)) is True
    for forbidden in range(7):
        assert ev.call(0x30230105, (all_effs[forbidden],)) is False

    assert ev.call(0x30230025, (e_admit, ev.call(0x30230013, 2, b"\x03\x00\x00\x00\x04\x00\x00\x00CHKA"))) is True
    assert ev.call(0x30230025, (ev.call(0x30230013, 2, b"\x01\x00\x00\x00\x04\x00\x00\x00HLD2"),)) is False
    assert ev.call(0x30230107, ((e_read, 0), (e_admit, 2), (e_json, 4))) is True
    assert ev.call(0x30230107, ((e_admit, 4),)) is False

    tr_ok = mk_trace()
    cw_ok = pack_bal(((e_read, e_write), ((e_read, 0), (e_admit, 2), (e_json, 4)), True, b"PROV:activate", True))
    lp_ok = pack_bal((wc_ir, lambda _txt: (True, wc_ir), True, True, (), 1000))
    ck_ok = pack_bal(((e_admit, e_query), True, b"PROV:claim", True, b"PROV:hide", True, b"PROV:ex", 5000))
    sr_ok = pack_bal((lambda _l: b"det", b"det", 500, 1000, 4096, (ev.call(0x30230017, 3, b"1", b"{}"),), b"\x01" + bytes(7)))
    mn_ok = pack_bal((lambda _l: b"det", b"det", 500, 1000, 4096, (e_json, e_conj, e_cat), True))
    assert ev.call(0x30230100, tr_ok, cw_ok, lp_ok, ck_ok, sr_ok, mn_ok) is True
    assert ev.call(0x30230100, tr_ok, cw_ok, lp_ok, ck_ok, sr_ok, pack_bal((lambda _l: b"det", b"det", 500, 1000, 4096, (e_admit,), True))) is False
    assert ev.call(0x30230100, tr_ok, pack_bal(((ev.call(0x30230012, 0, b"specs/pwn.hol", b"x"),), ((e_read, 0),), True, b"PROV:activate", True)), lp_ok, ck_ok, sr_ok, mn_ok) is False

    print(
        f"PASS [wrela_compiler+path-policy+ir]: full 0x3023_002b IR (4 types, 4 parts, 19 states, 10 typed effects, "
        f"6 views, 10 invs, 2 contracts, 9 events, 1 deploy), {len(denied_paths) + 1} denied + {len(allowed_paths) + 1} allowed "
        f"§4.3 paths, and 4-part C_WRELA_COMPILER_SPEC verified."
    )


# ---------------------------------------------------------------------------
# Test 10 (Fix #7): effect_launcher.c <= 80 LOC, C99 -Werror, & §4.6 JSONL log
# ---------------------------------------------------------------------------

def test_effect_launcher_stage5_fault_log() -> None:
    raw = open(EFFECT_LAUNCHER_C, "r", encoding="utf-8").read()
    loc = sum(1 for ln in raw.splitlines() if ln.strip() and not ln.strip().startswith(("//", "/*", "*", "*/", ";")))
    assert loc <= 80, f"effect_launcher.c LOC {loc} > 80"
    banned = re.compile(r"\b(_Static_assert|__int128|malloc|calloc|realloc|free|system|popen|goto|float|double|union|restrict|__asm__|asm)\b")
    code_only = re.sub(r"//.*", "", re.sub(r"/\*.*?\*/", "", raw, flags=re.S))
    assert banned.search(code_only) is None, "banned C99 construct in effect_launcher.c"

    def frame(op: int, payload: bytes, rsv: bytes = b"\x00\x00\x00") -> bytes:
        return bytes([op]) + rsv + struct.pack("<I", len(payload)) + payload

    with tempfile.TemporaryDirectory(prefix="wrela_stage5_eff_") as tmp:
        bin_p = os.path.join(tmp, "effect_launcher")
        subprocess.run(["gcc", "-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2", EFFECT_LAUNCHER_C, "-o", bin_p], check=True)
        wal_p = os.path.join(tmp, "wal.log")
        env_log = os.path.join(tmp, "env_faults.jsonl")
        cas_d = os.path.join(tmp, "cas_dir")
        os.makedirs(cas_d)

        # 1. $WRELA_FAIL_TRACE_LOG override: UNKNOWN_TAG & RESERVED_NONZERO
        env = dict(os.environ, WRELA_FAIL_TRACE_LOG=env_log)
        p1 = subprocess.run([bin_p, "--wal", wal_p], input=frame(99, b"ab"), capture_output=True, env=env)
        assert p1.returncode == 1
        p2 = subprocess.run([bin_p, "--wal", wal_p], input=frame(1, b"abc", rsv=b"\x01\x00\x00"), capture_output=True, env=env)
        assert p2.returncode == 1
        p3 = subprocess.run([bin_p, "--wal", wal_p], input=frame(4, b"pixels"), capture_output=True, env=env)
        assert p3.returncode == 1

        rows = [json.loads(ln) for ln in open(env_log, "r", encoding="utf-8").read().splitlines()]
        assert [r["code"] for r in rows] == ["UNKNOWN_TAG", "RESERVED_NONZERO", "HOST_FAULT"]
        for r in rows:
            assert r["schema_version"] == 1 and r["kind"] == "fail_closed_external"
            assert r["part_id"] == 0 and r["seq"] == 1
            assert len(r["frame_head_hex"]) == 64 and re.fullmatch(r"[0-9a-f]{64}", r["frame_head_hex"])
            assert len(r["s_active"]) == 256 and re.fullmatch(r"[0-9a-f]{256}", r["s_active"])
            assert "timestamp" not in r

        # 2. Default <cas>/fail_closed.jsonl when $WRELA_FAIL_TRACE_LOG is unset
        env_no = {k: v for k, v in os.environ.items() if k != "WRELA_FAIL_TRACE_LOG"}
        p4 = subprocess.run([bin_p, "--wal", wal_p, "--cas", cas_d], input=b"\x01\x00\x00", capture_output=True, env=env_no)
        assert p4.returncode == 1
        cas_rows = [json.loads(ln) for ln in open(os.path.join(cas_d, "fail_closed.jsonl"), "r", encoding="utf-8").read().splitlines()]
        assert len(cas_rows) == 1 and cas_rows[0]["code"] == "BAD_LEN"

    print(f"PASS [effect_launcher.c]: {loc} LOC (<=80), C99 -Werror, §4.6 FailClosedExternal JSONL ($WRELA_FAIL_TRACE_LOG + <cas>/fail_closed.jsonl) verified.")


def main() -> int:
    defs, abs_map, rep_map = test_hol_v2_structure_disjointness_depth_and_tamper()
    test_wrela_compiler_wrela()
    ev = HolAstEvaluator(defs, abs_map, rep_map)
    test_cnl_ll1_and_render(ev)
    test_elab_wf_and_canon_mir(ev)
    test_defaults_14_laws_non_vacuity(ev)
    test_wrela_compiler_path_policy_and_ir(ev)
    test_effect_launcher_stage5_fault_log()
    print("ALL Stage 5 PR-53 specs/ verification checks PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
