#!/usr/bin/env python3
"""4-Engine Differential Fuzzer for specs/targets/wasm/*.hol (DetWasm).

Generates N (default 10,000) deterministic, independent, valid binary DetWasm modules
covering:
  - i32 arithmetic/div/rem/shifts/rotates/clz/ctz/popcnt/extend/comparisons + edge traps
  - i64 arithmetic/div/rem/shifts/rotates/conversions/comparisons + edge traps
  - linear memory loads/stores (all widths/offsets/alignments), grow, size, fill, copy + OOB traps
  - structured control flow (block/loop/if/else/br/br_if/br_table/select/return/unreachable), locals, globals
  - direct calls & indirect calls (including undef/uninit/type-mismatch traps)
  - deterministic v128 integer SIMD (i8x16/i16x8/i32x4/i64x2 arith/cmp/shift/min/max/sat/lane/swizzle/shuffle/bitwise/load/store)

Executes EVERY SINGLE ONE of the N modules across ALL 4 REAL ENGINES:
  1. Engine 1: specs/targets/wasm/ (table-driven .hol executor)
  2. Engine 2: W3C OCaml reference interpreter (/home/ryanwible/.local/bin/wasm)
  3. Engine 3: Wasmtime (/home/ryanwible/.local/bin/wasmtime)
  4. Engine 4: Node V8 (node)

Verifies 0 divergences across all N modules (exact value or exact trap class) AND
runs a live negative-control self-check mutating exec_wasm_op.hol in memory to prove
all 3 external engines catch semantic mutations immediately.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from collections import Counter
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
WASM_DIR = os.path.dirname(SCRIPT_DIR)

sys.path.insert(0, SCRIPT_DIR)
import hol_engine as E  # noqa: E402

# Default host engine paths
DEFAULT_WASM_BIN = "/home/ryanwible/.local/bin/wasm"
DEFAULT_WASMTIME_BIN = "/home/ryanwible/.local/bin/wasmtime"
DEFAULT_NODE_BIN = "/home/ryanwible/.nvm/versions/node/v26.10.0/bin/node"


def _resolve_bin(preferred: str, fallback_name: str) -> str:
    if os.path.isfile(preferred) and os.access(preferred, os.X_OK):
        return preferred
    found = shutil.which(fallback_name)
    if found:
        return found
    raise FileNotFoundError(f"cannot locate required engine binary {fallback_name!r} (checked {preferred})")


# ---------------------------------------------------------------------------
# Fast raw Wasm binary encoder (zero wat2wasm overhead for 10k modules)
# ---------------------------------------------------------------------------

def uleb(n: int) -> bytes:
    assert n >= 0
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def sleb(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if (n == 0 and (b & 0x40) == 0) or (n == -1 and (b & 0x40) != 0):
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)


def s32(x: int) -> int:
    x &= 0xFFFFFFFF
    return x - 0x100000000 if x & 0x80000000 else x


def s64(x: int) -> int:
    x &= 0xFFFFFFFFFFFFFFFF
    return x - 0x10000000000000000 if x & 0x8000000000000000 else x


def op_i32_const(v: int) -> bytes:
    return b"\x41" + sleb(s32(v))


def op_i64_const(v: int) -> bytes:
    return b"\x42" + sleb(s64(v))


def op_v128_const(raw16: bytes) -> bytes:
    assert len(raw16) == 16
    return b"\xfd\x0c" + raw16


def op_simd(sub: int) -> bytes:
    return b"\xfd" + uleb(sub)


def sec(sid: int, payload: bytes) -> bytes:
    return bytes([sid]) + uleb(len(payload)) + payload


def encode_module(
    *,
    types: Sequence[Tuple[bytes, bytes]],
    func_type_idxs: Sequence[int],
    func_bodies: Sequence[Tuple[Sequence[Tuple[int, int]], bytes]],
    export_main_idx: int = 0,
    has_memory: bool = False,
    mem_min: int = 1,
    mem_max: Optional[int] = None,
    data_segs: Sequence[Tuple[int, bytes]] = (),
    globals_list: Sequence[Tuple[int, bool, bytes]] = (),
    table_elems: Optional[Tuple[int, Sequence[int]]] = None,
) -> bytes:
    out = bytearray(b"\x00asm\x01\x00\x00\x00")

    # Section 1: Type
    tp = bytearray(uleb(len(types)))
    for params, results in types:
        tp.append(0x60)
        tp.extend(uleb(len(params)))
        tp.extend(params)
        tp.extend(uleb(len(results)))
        tp.extend(results)
    out.extend(sec(1, bytes(tp)))

    # Section 3: Function
    fp = bytearray(uleb(len(func_type_idxs)))
    for tidx in func_type_idxs:
        fp.extend(uleb(tidx))
    out.extend(sec(3, bytes(fp)))

    # Section 4: Table (optional)
    if table_elems is not None:
        tmin, _ = table_elems
        out.extend(sec(4, bytes([1, 0x70, 0x00]) + uleb(tmin)))

    # Section 5: Memory (optional)
    if has_memory:
        if mem_max is None:
            out.extend(sec(5, bytes([1, 0x00]) + uleb(mem_min)))
        else:
            out.extend(sec(5, bytes([1, 0x01]) + uleb(mem_min) + uleb(mem_max)))

    # Section 6: Global (optional)
    if globals_list:
        gp = bytearray(uleb(len(globals_list)))
        for vt, mut, init_expr in globals_list:
            gp.append(vt)
            gp.append(1 if mut else 0)
            gp.extend(init_expr)
            gp.append(0x0B)
        out.extend(sec(6, bytes(gp)))

    # Section 7: Export "main"
    ep = bytearray(b"\x01\x04main\x00")
    ep.extend(uleb(export_main_idx))
    out.extend(sec(7, bytes(ep)))

    # Section 9: Element (optional)
    if table_elems is not None:
        _, fidxs = table_elems
        el = bytearray(b"\x01\x00") + op_i32_const(0) + b"\x0b" + uleb(len(fidxs))
        for fi in fidxs:
            el.extend(uleb(fi))
        out.extend(sec(9, bytes(el)))

    # Section 10: Code
    cp = bytearray(uleb(len(func_bodies)))
    for loc_decls, code in func_bodies:
        body = bytearray(uleb(len(loc_decls)))
        for cnt, vt in loc_decls:
            body.extend(uleb(cnt))
            body.append(vt)
        body.extend(code)
        body.append(0x0B)
        cp.extend(uleb(len(body)))
        cp.extend(body)
    out.extend(sec(10, bytes(cp)))

    # Section 11: Data (optional)
    if data_segs:
        dp = bytearray(uleb(len(data_segs)))
        for off, raw in data_segs:
            dp.append(0x00)
            dp.extend(op_i32_const(off))
            dp.append(0x0B)
            dp.extend(uleb(len(raw)))
            dp.extend(raw)
        out.extend(sec(11, bytes(dp)))

    return bytes(out)


# ---------------------------------------------------------------------------
# Edge-case value samplers & 8 randomized valid DetWasm module generators
# ---------------------------------------------------------------------------

EDGE_I32 = (
    0, 1, 2, 3, 7, 15, 16, 31, 32, 33, 63, 64, 127, 128, 255, 256,
    0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFE, 0x7FFFFFFF, 0x80000000, 0x80000001,
    0xFFFFFFFE, 0xFFFFFFFF, 0x55555555, 0xAAAAAAAA, 0x12345678, 0xDEADBEEF,
)

EDGE_I64 = (
    0, 1, 2, 3, 7, 31, 32, 33, 63, 64, 65, 127, 128, 255, 0x7FFFFFFF, 0x80000000,
    0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFE, 0x7FFFFFFFFFFFFFFF,
    0x8000000000000000, 0x8000000000000001, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF,
    0x5555555555555555, 0xAAAAAAAAAAAAAAAA, 0x0123456789ABCDEF,
)

I32_BINOPS = (
    0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D, 0x4E, 0x4F,
    0x6A, 0x6B, 0x6C, 0x6D, 0x6E, 0x6F, 0x70,
    0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78,
)
I32_SAFE_BINOPS = tuple(op for op in I32_BINOPS if op not in (0x6D, 0x6E, 0x6F, 0x70))
I32_UNOPS = (0x45, 0x67, 0x68, 0x69, 0xC0, 0xC1)

I64_BINOPS = (
    0x7C, 0x7D, 0x7E, 0x7F, 0x80, 0x81, 0x82,
    0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8A,
)
I64_SAFE_BINOPS = tuple(op for op in I64_BINOPS if op not in (0x7F, 0x80, 0x81, 0x82))
I64_UNOPS = (0x79, 0x7A, 0x7B, 0xC2, 0xC3, 0xC4)
I64_CMPS = (0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5A)


def rand_i32(rng: random.Random) -> int:
    if rng.random() < 0.45:
        return rng.choice(EDGE_I32)
    return rng.getrandbits(32)


def rand_i64(rng: random.Random) -> int:
    if rng.random() < 0.45:
        return rng.choice(EDGE_I64)
    return rng.getrandbits(64)


def rand_v128(rng: random.Random) -> bytes:
    mode = rng.randrange(5)
    if mode == 0:
        return b"\x00" * 16
    if mode == 1:
        return b"\xff" * 16
    if mode == 2:
        return struct.pack("<4I", *(rand_i32(rng) for _ in range(4)))
    if mode == 3:
        return struct.pack("<2Q", *(rand_i64(rng) for _ in range(2)))
    return bytes(rng.getrandbits(8) for _ in range(16))


@dataclass(frozen=True)
class FuzzCase:
    idx: int
    family: str
    ret_type: str  # "i32" or "i64"
    wasm: bytes


def _gen_i32_module(idx: int, rng: random.Random) -> FuzzCase:
    code = bytearray()
    # Explicit trap edge cases ~10% of the time
    r = rng.random()
    if r < 0.03:
        code.extend(op_i32_const(0x80000000))
        code.extend(op_i32_const(0xFFFFFFFF))
        code.append(0x6D)  # INT32_MIN / -1 -> IntOverflow
    elif r < 0.06:
        code.extend(op_i32_const(rand_i32(rng)))
        code.extend(op_i32_const(0))
        code.append(rng.choice((0x6D, 0x6E, 0x6F, 0x70)))  # /0 or %0 -> DivByZero
    else:
        # Build expression using 3 i32 locals + random ops
        for li in range(3):
            code.extend(op_i32_const(rand_i32(rng)))
            code.extend(bytes([0x21, li]))
        code.extend(bytes([0x20, 0]))
        steps = rng.randint(5, 16)
        for _ in range(steps):
            kind = rng.randrange(5)
            if kind == 0:
                code.append(rng.choice(I32_UNOPS))
            elif kind in (1, 2, 3):
                # Operand 2 from local or const
                if rng.random() < 0.5:
                    code.extend(bytes([0x20, rng.randrange(3)]))
                else:
                    code.extend(op_i32_const(rand_i32(rng)))
                op = rng.choice(I32_BINOPS if rng.random() < 0.12 else I32_SAFE_BINOPS)
                code.append(op)
                if rng.random() < 0.35:
                    code.extend(bytes([0x22, rng.randrange(3)]))  # local.tee
            else:
                # select
                code.extend(bytes([0x20, rng.randrange(3)]))
                code.extend(op_i32_const(rng.choice((0, 1, -1, rand_i32(rng)))))
                code.append(0x1B)
    wasm = encode_module(
        types=[(b"", b"\x7f")],
        func_type_idxs=[0],
        func_bodies=[([(3, 0x7F)], bytes(code))],
    )
    return FuzzCase(idx, "i32_alu", "i32", wasm)


def _gen_i64_module(idx: int, rng: random.Random) -> FuzzCase:
    code = bytearray()
    r = rng.random()
    if r < 0.03:
        code.extend(op_i64_const(0x8000000000000000))
        code.extend(op_i64_const(0xFFFFFFFFFFFFFFFF))
        code.append(0x7F)  # INT64_MIN / -1 -> IntOverflow
    elif r < 0.06:
        code.extend(op_i64_const(rand_i64(rng)))
        code.extend(op_i64_const(0))
        code.append(rng.choice((0x7F, 0x80, 0x81, 0x82)))  # DivByZero
    else:
        for li in range(3):
            code.extend(op_i64_const(rand_i64(rng)))
            code.extend(bytes([0x21, li]))
        code.extend(bytes([0x20, 0]))
        steps = rng.randint(5, 14)
        for _ in range(steps):
            kind = rng.randrange(6)
            if kind == 0:
                code.append(rng.choice(I64_UNOPS))
            elif kind in (1, 2, 3):
                if rng.random() < 0.5:
                    code.extend(bytes([0x20, rng.randrange(3)]))
                else:
                    code.extend(op_i64_const(rand_i64(rng)))
                op = rng.choice(I64_BINOPS if rng.random() < 0.12 else I64_SAFE_BINOPS)
                code.append(op)
                if rng.random() < 0.35:
                    code.extend(bytes([0x22, rng.randrange(3)]))
            elif kind == 4:
                # i64 comparison -> extend back to i64
                code.extend(bytes([0x20, rng.randrange(3)]))
                code.append(rng.choice(I64_CMPS))
                code.append(rng.choice((0xAC, 0xAD)))  # extend_i32_s/u
            else:
                # wrap to i32, bit-tweak, extend back to i64
                code.append(0xA7)  # i32.wrap_i64
                code.extend(op_i32_const(rand_i32(rng)))
                code.append(rng.choice((0x6A, 0x73, 0x77)))
                code.append(rng.choice((0xAC, 0xAD)))
    wasm = encode_module(
        types=[(b"", b"\x7e")],
        func_type_idxs=[0],
        func_bodies=[([(3, 0x7E)], bytes(code))],
    )
    return FuzzCase(idx, "i64_alu", "i64", wasm)


def _gen_memory_module(idx: int, rng: random.Random) -> FuzzCase:
    code = bytearray()
    mem_max = rng.choice((1, 2, 4, None))
    init_bytes = bytes(rng.getrandbits(8) for _ in range(64))
    init_off = rng.choice((0, 16, 128, 65472))

    # Optional memory.grow
    if rng.random() < 0.35:
        delta = rng.choice((0, 1, 2, 5, 65536))
        code.extend(op_i32_const(delta))
        code.extend(b"\x40\x00")  # memory.grow
        code.extend(bytes([0x21, 0]))  # store grow result in local 0
    else:
        code.extend(b"\x3f\x00")  # memory.size
        code.extend(bytes([0x21, 0]))

    # Random stores & bulk memory ops
    for _ in range(rng.randint(2, 6)):
        act = rng.randrange(6)
        if act == 0:  # i32 store variant
            op, max_al, w = rng.choice(((0x36, 2, 4), (0x3A, 0, 1), (0x3B, 1, 2)))
            off = rng.choice((0, 1, 4, 16))
            addr = rng.randint(0, 256)
            code.extend(op_i32_const(addr))
            code.extend(op_i32_const(rand_i32(rng)))
            code.extend(bytes([op]) + uleb(rng.randint(0, max_al)) + uleb(off))
        elif act == 1:  # i64 store variant
            op, max_al, w = rng.choice(((0x37, 3, 8), (0x3C, 0, 1), (0x3D, 1, 2), (0x3E, 2, 4)))
            off = rng.choice((0, 3, 8, 24))
            addr = rng.randint(0, 256)
            code.extend(op_i32_const(addr))
            code.extend(op_i64_const(rand_i64(rng)))
            code.extend(bytes([op]) + uleb(rng.randint(0, max_al)) + uleb(off))
        elif act == 2:  # v128.store + v128.load + extract
            addr = rng.randint(0, 200)
            code.extend(op_i32_const(addr))
            code.extend(op_v128_const(rand_v128(rng)))
            code.extend(op_simd(0x0B) + uleb(rng.randint(0, 4)) + uleb(rng.choice((0, 8))))
        elif act == 3:  # memory.fill
            d = rng.randint(0, 200)
            n = rng.randint(0, 32)
            code.extend(op_i32_const(d) + op_i32_const(rng.getrandbits(8)) + op_i32_const(n))
            code.extend(b"\xfc\x0b\x00")
        elif act == 4:  # memory.copy (possibly overlapping)
            s = rng.randint(0, 200)
            d = max(0, s + rng.randint(-12, 12))
            n = rng.randint(0, 24)
            code.extend(op_i32_const(d) + op_i32_const(s) + op_i32_const(n))
            code.extend(b"\xfc\x0a\x00\x00")
        else:  # deliberate OOB / EA overflow probe (~15% chance overall)
            if rng.random() < 0.25:
                oob_kind = rng.randrange(3)
                if oob_kind == 0:
                    # addr + offset wraps past 2^32!
                    code.extend(op_i32_const(0xFFFFFFF8))
                    code.extend(b"\x28\x02" + uleb(16))  # i32.load offset=16 -> OobMemory
                    code.append(0x1A)
                elif oob_kind == 1:
                    # 1 byte past page boundary
                    code.extend(b"\x3f\x00")  # memory.size
                    code.extend(op_i32_const(65536))
                    code.append(0x6C)  # mul
                    code.extend(op_i32_const(3))
                    code.append(0x6B)  # sub -> mem_bytes - 3
                    code.extend(b"\x28\x00\x00")  # 4-byte i32.load -> OobMemory
                    code.append(0x1A)
                else:
                    # OOB store
                    code.extend(b"\x3f\x00" + op_i32_const(65536) + b"\x6c" + op_i32_const(1))
                    code.extend(b"\x3a\x00\x00")  # i32.store8 at mem_bytes -> OobMemory

    # Final loads combining into i64 result
    code.extend(bytes([0x20, 0]))
    code.append(0xAD)  # i64.extend_i32_u
    for _ in range(3):
        load_kind = rng.randrange(3)
        if load_kind == 0:
            op, max_al = rng.choice(((0x28, 2), (0x2C, 0), (0x2D, 0), (0x2E, 1), (0x2F, 1)))
            addr = rng.choice((0, 4, 16, rng.randint(0, 240), init_off))
            code.extend(op_i32_const(addr) + bytes([op]) + uleb(rng.randint(0, max_al)) + uleb(0))
            code.append(0xAC)  # extend to i64
        elif load_kind == 1:
            op, max_al = rng.choice(((0x29, 3), (0x30, 0), (0x31, 0), (0x32, 1), (0x33, 1), (0x34, 2), (0x35, 2)))
            addr = rng.choice((0, 8, rng.randint(0, 240), init_off))
            code.extend(op_i32_const(addr) + bytes([op]) + uleb(rng.randint(0, max_al)) + uleb(0))
        else:
            addr = rng.randint(0, 220)
            code.extend(op_i32_const(addr) + op_simd(0x00) + uleb(rng.randint(0, 4)) + uleb(0))
            code.extend(op_simd(0x1D) + b"\x00")  # i64x2.extract_lane 0
        code.append(0x85)  # i64.xor

    wasm = encode_module(
        types=[(b"", b"\x7e")],
        func_type_idxs=[0],
        func_bodies=[([(1, 0x7F)], bytes(code))],
        has_memory=True,
        mem_min=1,
        mem_max=mem_max,
        data_segs=[(init_off, init_bytes)],
    )
    return FuzzCase(idx, "memory_oob", "i64", wasm)


def _gen_control_module(idx: int, rng: random.Random) -> FuzzCase:
    code = bytearray()
    # Locals: 0=acc(i32), 1=counter(i32), 2=tmp(i32)
    # Globals: 0=immutable i32, 1=mutable i32
    init_acc = rand_i32(rng)
    iters = rng.randint(1, 10)
    code.extend(op_i32_const(init_acc) + b"\x21\x00")
    code.extend(op_i32_const(iters) + b"\x21\x01")

    # Bounded loop with nested if/else, br_if, br_table, select_t, global.get/set
    # block (void)
    #   loop (void)
    #     br_if 1 (counter <= 0)
    #     block $b2 (result i32)
    #       block $b1 (result i32)
    #         block $b0 (result i32)
    #           push val; br_table 0 1 2 (selector)
    #         end ; $b0 -> branch body
    #         ... br $b2
    #       end ; $b1
    #       ... br $b2
    #     end ; $b2 -> mix into acc
    #     counter -= 1; br 0
    #   end
    # end
    code.extend(b"\x02\x40")  # block
    code.extend(b"\x03\x40")  # loop
    code.extend(b"\x20\x01" + op_i32_const(0) + b"\x4c\x0d\x01")  # br_if 1 (counter <= 0)

    # Nested 3-way br_table returning i32
    code.extend(b"\x02\x7f\x02\x7f\x02\x7f")
    code.extend(b"\x20\x00" + op_i32_const(rand_i32(rng)) + bytes([rng.choice((0x6A, 0x6B, 0x73))]))
    code.extend(b"\x20\x01" + op_i32_const(3) + b"\x70")  # counter % 3
    code.extend(b"\x0e\x02\x00\x01\x02")  # br_table [0, 1] default=2
    code.append(0x0B)  # end $b0
    # case 0: if/else + optional unreachable (~4%)
    code.extend(b"\x22\x02")  # local.tee 2
    code.extend(b"\x20\x02" + op_i32_const(1) + b"\x71")  # bit 0
    code.extend(b"\x04\x7f")  # if (result i32)
    if rng.random() < 0.04:
        code.append(0x00)  # unreachable trap
    else:
        code.extend(b"\x20\x02\x23\x00\x6a")  # tmp + global0
    code.append(0x05)  # else
    code.extend(b"\x20\x02\x23\x01\x73")  # tmp ^ global1
    code.append(0x0B)  # end if
    code.extend(b"\x1a")  # drop outer stack? Wait: block $b0 left 1 value, local.tee kept it; wait fix stack!
    # Cleanly replace above so stack height is exact:
    code = bytearray()
    code.extend(op_i32_const(init_acc) + b"\x21\x00")
    code.extend(op_i32_const(iters) + b"\x21\x01")
    code.extend(b"\x02\x40\x03\x40")
    code.extend(b"\x20\x01" + op_i32_const(0) + b"\x4c\x0d\x01")  # if counter <= 0 break
    code.extend(b"\x02\x7f\x02\x7f\x02\x7f")
    code.extend(b"\x20\x00" + op_i32_const(rand_i32(rng)) + bytes([rng.choice((0x6A, 0x6B, 0x73))]))
    code.extend(b"\x20\x01" + op_i32_const(rng.randint(0, 3)) + b"\x6a" + op_i32_const(4) + b"\x70")  # (counter + off) % 4 -> hits 0, 1, 2, default
    code.extend(b"\x0e\x02\x00\x01\x02")  # br_table [0, 1] default=2
    code.append(0x0B)  # end $b0 (1 i32 on stack)
    code.extend(b"\x21\x02")  # local.set 2 (0 on stack)
    code.extend(b"\x20\x02" + op_i32_const(1) + b"\x71\x04\x7f")  # if (tmp & 1) -> i32
    if rng.random() < 0.05:
        code.append(0x00)  # unreachable
    else:
        code.extend(b"\x20\x02\x23\x00\x6a")  # tmp + g0
    code.append(0x05)  # else
    code.extend(b"\x20\x02\x23\x01\x73")  # tmp ^ g1
    code.append(0x0B)  # end if (1 i32)
    code.extend(b"\x0c\x01")  # br $b2
    code.append(0x0B)  # end $b1 (1 i32)
    code.extend(op_i32_const(rand_i32(rng)) + b"\x20\x01\x1c\x01\x7f")  # typed select (result i32)
    code.extend(b"\x0c\x00")  # br $b2
    code.append(0x0B)  # end $b2 (1 i32)

    # Update mutable global 1 and acc
    code.extend(b"\x22\x02\x20\x00\x73\x21\x00")  # acc ^= tmp
    code.extend(b"\x23\x01\x20\x02\x6a\x24\x01")  # g1 += tmp
    code.extend(b"\x20\x01" + op_i32_const(1) + b"\x6b\x21\x01")  # counter -= 1
    code.extend(b"\x01\x0c\x00")  # nop; br 0 (loop)
    code.append(0x0B)  # end loop
    code.append(0x0B)  # end block

    if rng.random() < 0.35:
        # early return path
        code.extend(b"\x20\x00\x23\x01\x6a\x0f")
    code.extend(b"\x20\x00\x23\x01\x73")

    wasm = encode_module(
        types=[(b"", b"\x7f")],
        func_type_idxs=[0],
        func_bodies=[([(3, 0x7F)], bytes(code))],
        globals_list=[
            (0x7F, False, op_i32_const(rand_i32(rng))),
            (0x7F, True, op_i32_const(rand_i32(rng))),
        ],
    )
    return FuzzCase(idx, "control_flow", "i32", wasm)


def _gen_calls_module(idx: int, rng: random.Random) -> FuzzCase:
    # Types: 0: ()->i32, 1: (i32,i32)->i32, 2: (i32)->i32
    # Funcs: 0=main, 1=helper_bin_a, 2=helper_bin_b, 3=helper_un
    op_a = rng.choice(I32_SAFE_BINOPS)
    op_b = rng.choice(I32_SAFE_BINOPS)
    op_u = rng.choice(I32_UNOPS)
    f1 = b"\x20\x00\x20\x01" + bytes([op_a])
    f2 = b"\x20\x00\x20\x01" + bytes([op_b]) + op_i32_const(rand_i32(rng)) + b"\x73"
    f3 = b"\x20\x00" + bytes([op_u])

    # Table of size 4 with elem [1, 2, 3] (slot 3 uninitialized!)
    code = bytearray()
    a = rand_i32(rng)
    b = rand_i32(rng)
    # Direct call to f1 and f3
    code.extend(op_i32_const(a) + op_i32_const(b) + b"\x10\x01")
    code.extend(b"\x10\x03")
    # Indirect call: pick valid slot (0 or 1), type-mismatch slot (2), uninit slot (3), or OOB slot (5)
    r = rng.random()
    if r < 0.04:
        slot = 5  # UndefTableElem (OOB)
    elif r < 0.08:
        slot = 3  # UndefTableElem (uninitialized)
    elif r < 0.12:
        slot = 2  # IndirectCallMismatch (f3 is unary, calling as binary type 1)
    else:
        slot = rng.choice((0, 1))
    code.extend(op_i32_const(rand_i32(rng)) + op_i32_const(slot) + b"\x11\x01\x00")
    wasm = encode_module(
        types=[(b"", b"\x7f"), (b"\x7f\x7f", b"\x7f"), (b"\x7f", b"\x7f")],
        func_type_idxs=[0, 1, 1, 2],
        func_bodies=[([], bytes(code)), ([], f1), ([], f2), ([], f3)],
        export_main_idx=0,
        table_elems=(4, [1, 2, 3]),
    )
    return FuzzCase(idx, "calls_indirect", "i32", wasm)


SIMD_I32_I64_BINOPS = (
    # i32x4 cmp & arith & min/max
    0x37, 0x38, 0x39, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E, 0x3F, 0x40,
    0xAE, 0xB1, 0xB5, 0xB6, 0xB7, 0xB8, 0xB9,
    # i64x2 arith & cmp
    0xCE, 0xD1, 0xD5, 0xD6, 0xD7, 0xD8, 0xD9, 0xDA, 0xDB,
    # v128 bitwise
    0x4E, 0x4F, 0x50, 0x51,
)
SIMD_I32_I64_UNOPS = (0x4D, 0xA0, 0xA1, 0xC0, 0xC1)
SIMD_I32_I64_SHIFTS = (0xAB, 0xAC, 0xAD, 0xCB, 0xCC, 0xCD)

SIMD_I8_I16_BINOPS = (
    # i8x16 cmp, arith, sat, min/max, avgr, swizzle
    0x0E,
    0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B, 0x2C,
    0x6E, 0x6F, 0x70, 0x71, 0x72, 0x73, 0x76, 0x77, 0x78, 0x79, 0x7B,
    # i16x8 cmp, arith, sat, mul, min/max, avgr
    0x2D, 0x2E, 0x2F, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36,
    0x8E, 0x8F, 0x90, 0x91, 0x92, 0x93, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9B,
)
SIMD_I8_I16_UNOPS = (0x60, 0x61, 0x62, 0x80, 0x81)
SIMD_I8_I16_SHIFTS = (0x6B, 0x6C, 0x6D, 0x8B, 0x8C, 0x8D)


def _emit_v128_mix_to_i64(code: bytearray, local_v: int) -> None:
    """Losslessly fold all 128 bits of local_v into an i64 result (for V8 JS boundary parity)."""
    code.extend(bytes([0x20, local_v]) + op_simd(0x1D) + b"\x00")  # i64x2.extract_lane 0
    code.extend(bytes([0x20, local_v]) + op_simd(0x1D) + b"\x01")  # i64x2.extract_lane 1
    code.extend(op_i64_const(17) + b"\x89")  # i64.rotl 17
    code.append(0x85)  # i64.xor


def _gen_simd_32_64_module(idx: int, rng: random.Random) -> FuzzCase:
    code = bytearray()
    # Locals: 0=v0(v128), 1=v1(v128)
    code.extend(op_v128_const(rand_v128(rng)) + b"\x21\x00")
    if rng.random() < 0.5:
        code.extend(op_i32_const(rand_i32(rng)) + op_simd(0x11) + b"\x21\x01")  # i32x4.splat
    else:
        code.extend(op_i64_const(rand_i64(rng)) + op_simd(0x12) + b"\x21\x01")  # i64x2.splat

    # Store v0 into memory, reload into stack
    code.extend(op_i32_const(16) + b"\x20\x00" + op_simd(0x0B) + b"\x04\x00")
    code.extend(op_i32_const(16) + op_simd(0x00) + b"\x04\x00")

    for _ in range(rng.randint(4, 10)):
        act = rng.randrange(7)
        if act in (0, 1, 2):
            code.extend(b"\x20\x01" if rng.random() < 0.5 else op_v128_const(rand_v128(rng)))
            code.extend(op_simd(rng.choice(SIMD_I32_I64_BINOPS)))
        elif act == 3:
            code.extend(op_simd(rng.choice(SIMD_I32_I64_UNOPS)))
        elif act == 4:
            code.extend(op_i32_const(rand_i32(rng)) + op_simd(rng.choice(SIMD_I32_I64_SHIFTS)))
        elif act == 5:
            # v128.bitselect
            code.extend(b"\x20\x01" + op_v128_const(rand_v128(rng)) + op_simd(0x52))
        else:
            # replace_lane
            if rng.random() < 0.5:
                code.extend(op_i32_const(rand_i32(rng)) + op_simd(0x1C) + bytes([rng.randrange(4)]))
            else:
                code.extend(op_i64_const(rand_i64(rng)) + op_simd(0x1E) + bytes([rng.randrange(2)]))
        if rng.random() < 0.35:
            code.extend(b"\x22\x01")

    code.extend(b"\x21\x00")  # save final v128 in local 0
    _emit_v128_mix_to_i64(code, 0)
    # Mix in boolean/bitmask/extract_lane scalar reductions too!
    red = rng.choice((0x53, 0xA3, 0xA4, 0xC3, 0xC4, 0x1B))
    code.extend(b"\x20\x00" + op_simd(red) + (bytes([rng.randrange(4)]) if red == 0x1B else b""))
    code.append(0xAD)  # i64.extend_i32_u
    code.append(0x85)  # i64.xor

    wasm = encode_module(
        types=[(b"", b"\x7e")],
        func_type_idxs=[0],
        func_bodies=[([(2, 0x7B)], bytes(code))],
        has_memory=True,
        mem_min=1,
    )
    return FuzzCase(idx, "simd_32_64", "i64", wasm)


def _gen_simd_8_16_module(idx: int, rng: random.Random) -> FuzzCase:
    code = bytearray()
    code.extend(op_v128_const(rand_v128(rng)) + b"\x21\x00")
    if rng.random() < 0.5:
        code.extend(op_i32_const(rand_i32(rng)) + op_simd(0x0F) + b"\x21\x01")  # i8x16.splat
    else:
        code.extend(op_i32_const(rand_i32(rng)) + op_simd(0x10) + b"\x21\x01")  # i16x8.splat

    code.extend(b"\x20\x00")
    for _ in range(rng.randint(4, 10)):
        act = rng.randrange(7)
        if act in (0, 1, 2):
            code.extend(b"\x20\x01" if rng.random() < 0.5 else op_v128_const(rand_v128(rng)))
            code.extend(op_simd(rng.choice(SIMD_I8_I16_BINOPS)))
        elif act == 3:
            code.extend(op_simd(rng.choice(SIMD_I8_I16_UNOPS)))
        elif act == 4:
            code.extend(op_i32_const(rand_i32(rng)) + op_simd(rng.choice(SIMD_I8_I16_SHIFTS)))
        elif act == 5:
            # i8x16.shuffle with 16 random lane indices in [0, 31]
            code.extend(b"\x20\x01")
            shuf = bytes(rng.randrange(32) for _ in range(16))
            code.extend(op_simd(0x0D) + shuf)
        else:
            if rng.random() < 0.5:
                code.extend(op_i32_const(rand_i32(rng)) + op_simd(0x17) + bytes([rng.randrange(16)]))
            else:
                code.extend(op_i32_const(rand_i32(rng)) + op_simd(0x1A) + bytes([rng.randrange(8)]))
        if rng.random() < 0.35:
            code.extend(b"\x22\x01")

    code.extend(b"\x21\x00")
    _emit_v128_mix_to_i64(code, 0)
    # Also exercise extract_lane_s/u, all_true, bitmask on i8x16/i16x8
    red = rng.choice((0x15, 0x16, 0x18, 0x19, 0x63, 0x64, 0x83, 0x84))
    imm = b""
    if red in (0x15, 0x16):
        imm = bytes([rng.randrange(16)])
    elif red in (0x18, 0x19):
        imm = bytes([rng.randrange(8)])
    code.extend(b"\x20\x00" + op_simd(red) + imm + b"\xac\x85")  # extend_i32_s + i64.xor

    wasm = encode_module(
        types=[(b"", b"\x7e")],
        func_type_idxs=[0],
        func_bodies=[([(2, 0x7B)], bytes(code))],
    )
    return FuzzCase(idx, "simd_8_16", "i64", wasm)


def _gen_mixed_stress_module(idx: int, rng: random.Random) -> FuzzCase:
    # Combines helper call + loop + memory + i64 + v128 SIMD in one module
    helper = bytearray()
    helper.extend(b"\x20\x00" + op_simd(0x11))  # i32x4.splat(arg0)
    helper.extend(op_v128_const(rand_v128(rng)) + op_simd(0xAE))  # i32x4.add
    helper.extend(op_i32_const(rng.randrange(32)) + op_simd(0xAB))  # i32x4.shl
    helper.extend(op_simd(0x1B) + bytes([rng.randrange(4)]))  # i32x4.extract_lane

    code = bytearray()
    code.extend(op_i32_const(rand_i32(rng)) + b"\x21\x00")  # local 0 = acc
    code.extend(op_i32_const(rng.randint(2, 6)) + b"\x21\x01")  # local 1 = i
    code.extend(b"\x02\x40\x03\x40")
    code.extend(b"\x20\x01\x45\x0d\x01")  # br_if 1 (i == 0)
    code.extend(b"\x20\x00\x10\x01\x22\x00")  # acc = helper(acc)
    code.extend(b"\x20\x01" + op_i32_const(4) + b"\x6c")  # addr = i * 4
    code.extend(b"\x20\x00\x36\x02\x00")  # i32.store(i*4, acc)
    code.extend(b"\x20\x01" + op_i32_const(1) + b"\x6b\x21\x01\x0c\x00")
    code.extend(b"\x0b\x0b")
    code.extend(op_i32_const(4) + b"\x29\x02\x00")  # i64.load(4)
    code.extend(b"\x20\x00\xac\x85")  # xor i64.extend_i32_s(acc)

    wasm = encode_module(
        types=[(b"", b"\x7e"), (b"\x7f", b"\x7f")],
        func_type_idxs=[0, 1],
        func_bodies=[([(2, 0x7F)], bytes(code)), ([], bytes(helper))],
        has_memory=True,
        mem_min=1,
    )
    return FuzzCase(idx, "mixed_stress", "i64", wasm)


def generate_cases(count: int, seed: int) -> List[FuzzCase]:
    rng = random.Random(seed)
    cases: List[FuzzCase] = []
    # Weighted schedule across all 7 archetypes
    for i in range(count):
        r = rng.random()
        if r < 0.20:
            cases.append(_gen_i32_module(i, rng))
        elif r < 0.36:
            cases.append(_gen_i64_module(i, rng))
        elif r < 0.52:
            cases.append(_gen_memory_module(i, rng))
        elif r < 0.66:
            cases.append(_gen_control_module(i, rng))
        elif r < 0.76:
            cases.append(_gen_calls_module(i, rng))
        elif r < 0.87:
            cases.append(_gen_simd_32_64_module(i, rng))
        elif r < 0.96:
            cases.append(_gen_simd_8_16_module(i, rng))
        else:
            cases.append(_gen_mixed_stress_module(i, rng))
    return cases


# ---------------------------------------------------------------------------
# Outcome representation & 4-Engine runners
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Outcome:
    kind: str  # "ok" or "trap"
    ret_type: str  # "i32" or "i64"
    value: int = 0  # unsigned u32 or u64 when kind=="ok"
    trap_class: str = ""
    trap_msg: str = ""


def _w3c_trap_str(o: Outcome) -> str:
    tc = o.trap_class
    if tc == "Unreachable":
        return "unreachable"
    if tc == "DivByZero":
        return "integer divide by zero"
    if tc == "IntOverflow":
        return "integer overflow"
    if tc == "OobMemory":
        return "out of bounds memory access"
    if tc == "IndirectCallMismatch":
        return "indirect call type mismatch"
    if tc == "UndefTableElem":
        return "uninitialized element" if "uninitialized" in o.trap_msg else "undefined element"
    if tc == "CallStackExhausted":
        return "call stack exhausted"
    return tc


def run_engine1(cases: Sequence[FuzzCase], spec: E.HolWasmSpec) -> List[Outcome]:
    outcomes: List[Outcome] = []
    for c in cases:
        try:
            inst = E.load_and_instantiate(c.wasm, spec)
            res = inst.invoke("main", [])
            assert len(res) == 1
            outcomes.append(Outcome("ok", c.ret_type, int(res[0])))
        except E.TrapError as te:
            outcomes.append(Outcome("trap", c.ret_type, 0, te.trap_class, te.message))
    return outcomes


def _escape_wast_bytes(bs: bytes) -> str:
    return "".join(f"\\{b:02x}" for b in bs)


def _write_wast_batches(
    cases: Sequence[FuzzCase],
    expected: Sequence[Outcome],
    td: str,
    batch_size: int,
) -> List[Tuple[int, str]]:
    batches: List[Tuple[int, str]] = []
    for start in range(0, len(cases), batch_size):
        end = min(len(cases), start + batch_size)
        lines: List[str] = []
        for i in range(start, end):
            c = cases[i]
            o = expected[i]
            lines.append(f'(module binary "{_escape_wast_bytes(c.wasm)}")')
            if o.kind == "ok":
                if c.ret_type == "i32":
                    lines.append(f'(assert_return (invoke "main") (i32.const {s32(o.value)}))')
                else:
                    lines.append(f'(assert_return (invoke "main") (i64.const {s64(o.value)}))')
            else:
                lines.append(f'(assert_trap (invoke "main") "{_w3c_trap_str(o)}")')
        path = os.path.join(td, f"batch_{start:05d}.wast")
        open(path, "w", encoding="utf-8").write("\n".join(lines) + "\n")
        batches.append((start, path))
    return batches


def _run_wast_engine(
    cmd_prefix: Sequence[str],
    batches: Sequence[Tuple[int, str]],
    workers: int,
) -> List[str]:
    errors: List[str] = []

    def _run_one(item: Tuple[int, str]) -> Optional[str]:
        start, path = item
        proc = subprocess.run(list(cmd_prefix) + [path], capture_output=True, text=True)
        if proc.returncode != 0:
            err = (proc.stderr or proc.stdout).strip().splitlines()
            snippet = " | ".join(err[:3])
            return f"batch@{start} ({os.path.basename(path)}): rc={proc.returncode} {snippet}"
        return None

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for res in ex.map(_run_one, batches):
            if res is not None:
                errors.append(res)
    return errors


NODE_DRIVER_JS = r"""
const fs = require("fs");
const packPath = process.argv[2];
const buf = fs.readFileSync(packPath);
let pos = 0;
const count = buf.readUInt32LE(pos); pos += 4;
const out = new Array(count);

function classifyTrap(msg) {
  const m = String(msg || "").toLowerCase();
  if (m.includes("unreachable")) return "Unreachable";
  if (m.includes("divide by zero") || m.includes("remainder by zero")) return "DivByZero";
  if (m.includes("divide result unrepresentable") || m.includes("integer overflow")) return "IntOverflow";
  if (m.includes("memory access out of bounds")) return "OobMemory";
  if (m.includes("table index is out of bounds")) return "UndefTableElem";
  if (m.includes("function signature mismatch")) return "IndirectOrUninit";
  if (m.includes("call stack")) return "CallStackExhausted";
  return "Other:" + m;
}

for (let i = 0; i < count; i++) {
  const rtype = buf[pos++];
  const len = buf.readUInt32LE(pos); pos += 4;
  const slice = buf.subarray(pos, pos + len); pos += len;
  try {
    const mod = new WebAssembly.Module(slice);
    const inst = new WebAssembly.Instance(mod);
    const v = inst.exports.main();
    if (rtype === 0) {
      out[i] = ["ok", (v >>> 0).toString(10)];
    } else {
      out[i] = ["ok", BigInt.asUintN(64, v).toString(10)];
    }
  } catch (e) {
    out[i] = ["trap", classifyTrap(e && e.message)];
  }
}
process.stdout.write(JSON.stringify(out));
"""


def run_node_v8(node_bin: str, cases: Sequence[FuzzCase], expected: Sequence[Outcome], td: str) -> List[str]:
    pack_path = os.path.join(td, "modules.bin")
    js_path = os.path.join(td, "driver.js")
    open(js_path, "w", encoding="utf-8").write(NODE_DRIVER_JS)

    blob = bytearray(struct.pack("<I", len(cases)))
    for c in cases:
        blob.append(0 if c.ret_type == "i32" else 1)
        blob.extend(struct.pack("<I", len(c.wasm)))
        blob.extend(c.wasm)
    open(pack_path, "wb").write(blob)

    proc = subprocess.run([node_bin, js_path, pack_path], capture_output=True, text=True)
    if proc.returncode != 0:
        return [f"node driver crashed (rc={proc.returncode}): {proc.stderr.strip()}"]

    results = json.loads(proc.stdout)
    if len(results) != len(cases):
        return [f"node returned {len(results)} results for {len(cases)} cases"]

    divergences: List[str] = []
    for i, (res, exp) in enumerate(zip(results, expected)):
        kind, payload = res[0], res[1]
        if exp.kind == "ok":
            if kind != "ok" or int(payload) != exp.value:
                divergences.append(f"case#{i} ({cases[i].family}): V8={res!r} vs Engine1=ok({exp.value})")
        else:
            if kind != "trap":
                divergences.append(f"case#{i} ({cases[i].family}): V8={res!r} vs Engine1=trap({exp.trap_class})")
            else:
                ok_match = payload == exp.trap_class or (
                    payload == "IndirectOrUninit"
                    and exp.trap_class in ("IndirectCallMismatch", "UndefTableElem")
                )
                if not ok_match:
                    divergences.append(
                        f"case#{i} ({cases[i].family}): V8 trap={payload!r} vs Engine1 trap={exp.trap_class!r}"
                    )
    return divergences


def run_negative_control(
    cases: Sequence[FuzzCase],
    wasm_bin: str,
    wasmtime_bin: str,
    node_bin: str,
    td: str,
) -> Tuple[bool, str]:
    """Mutate exec_wasm_op.hol in memory and assert ALL 3 external engines detect divergence."""
    dec_src = open(os.path.join(WASM_DIR, "decode.hol"), "r", encoding="utf-8").read()
    val_src = open(os.path.join(WASM_DIR, "validate.hol"), "r", encoding="utf-8").read()
    exe_src = open(os.path.join(WASM_DIR, "exec_wasm_op.hol"), "r", encoding="utf-8").read()

    # Mutate i32.add (C_BV32_ADD 0x30130038) -> C_BV32_SUB (0x30130039)
    mut_exe = exe_src.replace("(const 0x30130038)", "(const 0x30130039)", 1)
    assert mut_exe != exe_src
    mut_spec = E.HolWasmSpec.from_sources(dec_src, val_src, mut_exe, verify_pin=False)

    # Pick first 128 i32_alu / control cases that execute i32.add
    sample = [c for c in cases if c.family in ("i32_alu", "control_flow")][:128]
    mut_outcomes = run_engine1(sample, mut_spec)

    nc_dir = os.path.join(td, "neg_ctrl")
    os.makedirs(nc_dir, exist_ok=True)
    batches = _write_wast_batches(sample, mut_outcomes, nc_dir, batch_size=128)

    e2_errs = _run_wast_engine([wasm_bin], batches, workers=1)
    e3_errs = _run_wast_engine([wasmtime_bin, "wast"], batches, workers=1)
    e4_errs = run_node_v8(node_bin, sample, mut_outcomes, nc_dir)

    caught_all = bool(e2_errs) and bool(e3_errs) and bool(e4_errs)
    detail = (
        f"mutated exec_wasm_op.hol (i32.add -> bv32_sub) over {len(sample)} modules: "
        f"wasm_caught={bool(e2_errs)}, wasmtime_caught={bool(e3_errs)}, node_v8_caught={len(e4_errs)} divergences"
    )
    return caught_all, detail


def _engine_version(cmd: Sequence[str], *, stdin_devnull: bool = False) -> str:
    p = subprocess.run(
        list(cmd),
        stdin=subprocess.DEVNULL if stdin_devnull else None,
        capture_output=True,
        text=True,
    )
    txt = (p.stdout or p.stderr).strip().splitlines()
    return txt[0] if txt else "unknown"


def main() -> int:
    parser = argparse.ArgumentParser(description="4-Engine DetWasm Differential Fuzzer")
    parser.add_argument("--count", type=int, default=10000, help="Number of random valid DetWasm modules")
    parser.add_argument("--seed", type=int, default=20261220, help="Deterministic PRNG seed")
    parser.add_argument("--batch-size", type=int, default=250, help="Modules per .wast batch for wasm/wasmtime")
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4), help="Parallel batch workers")
    args = parser.parse_args()

    wasm_bin = _resolve_bin(DEFAULT_WASM_BIN, "wasm")
    wasmtime_bin = _resolve_bin(DEFAULT_WASMTIME_BIN, "wasmtime")
    node_bin = _resolve_bin(DEFAULT_NODE_BIN, "node")

    v_wasm = _engine_version([wasm_bin, "-v"], stdin_devnull=True)
    v_wasmtime = _engine_version([wasmtime_bin, "--version"])
    v_node = _engine_version([node_bin, "--version"])

    t0 = time.monotonic()
    spec = E.HolWasmSpec.load(WASM_DIR, verify_pin=True)

    t_gen0 = time.monotonic()
    cases = generate_cases(args.count, args.seed)
    t_gen = time.monotonic() - t_gen0

    t_e1_0 = time.monotonic()
    e1_outcomes = run_engine1(cases, spec)
    t_e1 = time.monotonic() - t_e1_0

    fam_counts = Counter(c.family for c in cases)
    trap_counts = Counter(o.trap_class for o in e1_outcomes if o.kind == "trap")
    ok_count = sum(1 for o in e1_outcomes if o.kind == "ok")

    with tempfile.TemporaryDirectory(prefix="wrela_diff_fuzz_") as td:
        batches = _write_wast_batches(cases, e1_outcomes, td, args.batch_size)

        t_e2_0 = time.monotonic()
        e2_errs = _run_wast_engine([wasm_bin], batches, args.workers)
        t_e2 = time.monotonic() - t_e2_0

        t_e3_0 = time.monotonic()
        e3_errs = _run_wast_engine([wasmtime_bin, "wast"], batches, args.workers)
        t_e3 = time.monotonic() - t_e3_0

        t_e4_0 = time.monotonic()
        e4_errs = run_node_v8(node_bin, cases, e1_outcomes, td)
        t_e4 = time.monotonic() - t_e4_0

        nc_ok, nc_detail = run_negative_control(cases, wasm_bin, wasmtime_bin, node_bin, td)

    total_t = time.monotonic() - t0
    total_div = len(e2_errs) + len(e3_errs) + len(e4_errs)

    print("=== 4-Engine DetWasm Differential Fuzzing Summary ===")
    print(f"  seed                  : {args.seed}")
    print(f"  modules executed      : {len(cases)} / {args.count} (ok={ok_count}, traps={len(cases) - ok_count})")
    print(f"  families              : {dict(sorted(fam_counts.items()))}")
    print(f"  trap classes covered  : {dict(sorted(trap_counts.items()))}")
    print(f"  Engine 1 (.hol VM)    : specs/targets/wasm/*.hol (236 ops)   [{t_e1:.3f}s]")
    print(f"  Engine 2 (W3C OCaml)  : {v_wasm:<36s} [{t_e2:.3f}s] divergences={len(e2_errs)}")
    print(f"  Engine 3 (Wasmtime)   : {v_wasmtime:<36s} [{t_e3:.3f}s] divergences={len(e3_errs)}")
    print(f"  Engine 4 (Node V8)    : Node {v_node:<31s} [{t_e4:.3f}s] divergences={len(e4_errs)}")
    print(f"  negative control      : {'PASS' if nc_ok else 'FAIL'} ({nc_detail})")
    print(f"  generation + total    : gen={t_gen:.3f}s, total_wall={total_t:.3f}s")

    if total_div > 0:
        print("\nDIVERGENCES DETECTED:", file=sys.stderr)
        for label, errs in (("Engine2/wasm", e2_errs), ("Engine3/wasmtime", e3_errs), ("Engine4/node", e4_errs)):
            for e in errs[:15]:
                print(f"  [{label}] {e}", file=sys.stderr)
        return 1

    if not nc_ok:
        print(f"FAIL: negative-control self-check failed ({nc_detail})", file=sys.stderr)
        return 1

    print(f"PASS: {len(cases)} / {args.count} valid DetWasm modules, 0 divergences across all 4 engines!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
