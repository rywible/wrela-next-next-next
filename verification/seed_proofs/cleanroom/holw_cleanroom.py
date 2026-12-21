#!/usr/bin/env python3
"""
Stage 4 PR-52 Clean-Room Second Implementation of the Layer-0 HOL-W + ChkISA Kernel.

Implements the Locked Milestone 2 ABI Specification (§1–§4, §5.3, §5.8) byte-for-byte
in standalone Python 3 with zero external packages and zero code shared with core/seed/.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import struct
import sys
from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Sequence, Tuple

# ============================================================================
# §1 & §4 Constants, Tags, Capacities, and Error Codes
# ============================================================================

NONE_IDX = 0xFFFFFFFF

# Built-in type constructors (ext_id == dense idx)
TY_BOOL = 0
TY_FUN = 1
TY_IND = 2

# Built-in constants (ext_id == dense idx)
CONST_EQ = 0
CONST_CHOICE = 1

# Foundational axiom bits (0x07 ONLY)
AX_ETA = 1 << 0
AX_CHOICE = 1 << 1
AX_INFINITY = 1 << 2
ALLOWED_AXIOMS = 0x07

# Type & term tags (memory, wire pool, canonical encoding)
TY_VAR = 0x00
TY_APP = 0x01
TM_BVAR = 0x10
TM_FVAR = 0x11
TM_CONST = 0x12
TM_APP = 0x13
TM_ABS = 0x14

# ProofOp numbers (wire tag = 0x20 + op)
OP_REFL = 0
OP_TRANS = 1
OP_MK_COMB = 2
OP_ABS = 3
OP_BETA = 4
OP_ASSUME = 5
OP_EQ_MP = 6
OP_DEDUCT_ANTISYM = 7
OP_INST_TYPE = 8
OP_INST_TERM = 9
OP_DEF_CONST = 10
OP_DEF_TYPE = 11
OP_AXIOM = 12
OP_REF_THM = 13
NUM_PROOF_OPS = 14

# Table capacities & DoS bounds (§1.4, §1.5, §2.3, §3.2, §3.5, §4.3, §4.4)
CAP_TYPES = 1 << 20
CAP_TY_ARGS = 1 << 21
CAP_TERMS = 1 << 22
CAP_CTORS = 1 << 14
CAP_CONSTS = 1 << 17
CAP_THMS = 1 << 18
CAP_CHECKERS = 4096
CAP_CHK_CODE_BYTES = 1 << 24
CAP_STEPS = 1 << 18
CAP_HYP_POOL = 1 << 20

MAX_AST_DEPTH = 1024
MAX_STACK_ENTRIES = 4 * MAX_AST_DEPTH
MAX_TC_STEPS = 262144
MAX_TY_ARITY = 64
MAX_SUBST_LEN = 4096
MAX_DEFGRAPH = 65536
MAX_CANON_BYTES = 4194304
MAX_PROOF_OPS = 262144
MAX_RECORDS = 4194304
MAX_HOLB_BYTES = 16777216
MAX_CHK_BYTES = 16777216
MAX_REG_BYTES = 16777216
MAX_CHK_REFS = 256
MAX_CHK_INSTRS = 65536
MAX_CHK_FUEL = 1 << 32
VM_MEM_BYTES = 8388608
MAX_CHK_ENV = 4194304
ENV_HEADER_BYTES = 136

# Wire magic & header constants (§4.4)
MAGIC_HOLB = b"HOLB"
MAGIC_CHK = b"CHKA"
MAGIC_REG = b"CHKR"
MAGIC_LEDGER = b"LDG2"
WIRE_VERSION = 2
WIRE_DIGEST_ALG = 2
LEDGER_RECORD_BYTES = 272

LEDGER_KIND_HOLB = 1
LEDGER_KIND_REG = 2
LEDGER_KIND_CHK = 3

# Domain tags (§4.1 — NUL-terminated, NUL is hashed)
TAG_THM = b"WRELA-V2-THM\x00"
TAG_PROG = b"WRELA-V2-PROG\x00"
TAG_HOLB = b"WRELA-V2-HOLB\x00"
TAG_CHK = b"WRELA-V2-CHK\x00"
TAG_REG = b"WRELA-V2-REG\x00"
TAG_DEFGRAPH = b"WRELA-V2-DEFGRAPH\x00"
TAG_LEDGER = b"WRELA-V2-LEDGER\x00"

# §2 ChkISA opcodes & VM status/trap codes
VM_OP_CONST = 0
VM_OP_MOV = 1
VM_OP_ADD = 2
VM_OP_SUB = 3
VM_OP_MUL = 4
VM_OP_DIVU = 5
VM_OP_MODU = 6
VM_OP_AND = 7
VM_OP_OR = 8
VM_OP_XOR = 9
VM_OP_SHL = 10
VM_OP_SHRU = 11
VM_OP_EQ = 12
VM_OP_LTU = 13
VM_OP_LOAD8 = 14
VM_OP_LOAD32 = 15
VM_OP_LOAD64 = 16
VM_OP_STORE8 = 17
VM_OP_STORE32 = 18
VM_OP_STORE64 = 19
VM_OP_JZ = 20
VM_OP_JMP = 21
VM_OP_HALT = 22
VM_NUM_OPS = 23

VM_REJECT = 0
VM_ACCEPT = 1
VM_FALLBACK = 2
VM_TRAP = 3
VM_OOF = 4

TRAP_NONE = 0
TRAP_PC = 1
TRAP_BAD_OP = 2
TRAP_BAD_FIELD = 3
TRAP_MEM_OOB = 4
TRAP_RO_WRITE = 5
TRAP_DIV_ZERO = 6

# §3.5 Hardcoded reflection root constant external IDs (all arity 0)
C_PROV_HOLW = 0x3010_0000
C_VM_RUN_SPEC = 0x3011_0000
C_PACK_ENV = 0x3011_0001
C_VM_ACCEPT = 0x3011_0002
C_BYTES_LEN = 0x3011_0003
C_N128 = 0x3011_0004
C_PROG_LEAF = 0x3011_0011
C_PROG_NODE = 0x3011_0012
C_W32 = 0x3011_0013
C_NIB_BASE = 0x3011_0020

REFLECT_ROOT_EXT_IDS: Tuple[int, ...] = (
    C_PROV_HOLW,
    C_VM_RUN_SPEC,
    C_PACK_ENV,
    C_VM_ACCEPT,
    C_BYTES_LEN,
    C_N128,
    C_PROG_LEAF,
    C_PROG_NODE,
    C_W32,
    *(C_NIB_BASE + k for k in range(16)),
)

# Pinned reflection definition-graph digest (128 bytes).
# Fail-closed zero sentinel until locked by PR-47 Step 1 operator review gate.
PIN_REFLECT_DEFGRAPH = bytes(128)

# §4.7 Error codes
OK = 0
ERR_DECODE = -1
ERR_LIMIT = -2
ERR_UNKNOWN = -3
ERR_DUPLICATE = -4
ERR_TYPE = -5
ERR_RULE = -6
ERR_AXIOM = -7
ERR_HASH_COLLISION = -8
ERR_PIN = -9
ERR_SHAPE = -10
ERR_VACUOUS = -11
ERR_REJECT = -12
ERR_LEDGER = -13

ERROR_NAMES = {
    OK: "OK",
    ERR_DECODE: "ERR_DECODE",
    ERR_LIMIT: "ERR_LIMIT",
    ERR_UNKNOWN: "ERR_UNKNOWN",
    ERR_DUPLICATE: "ERR_DUPLICATE",
    ERR_TYPE: "ERR_TYPE",
    ERR_RULE: "ERR_RULE",
    ERR_AXIOM: "ERR_AXIOM",
    ERR_HASH_COLLISION: "ERR_HASH_COLLISION",
    ERR_PIN: "ERR_PIN",
    ERR_SHAPE: "ERR_SHAPE",
    ERR_VACUOUS: "ERR_VACUOUS",
    ERR_REJECT: "ERR_REJECT",
    ERR_LEDGER: "ERR_LEDGER",
}

HEX256_RE = re.compile(r"^[0-9a-f]{256}$")
MASK64 = 0xFFFFFFFFFFFFFFFF

# Precompiled struct packers
_PACK_U8 = struct.Struct("<B").pack
_PACK_U16 = struct.Struct("<H").pack
_PACK_U32 = struct.Struct("<I").pack
_PACK_U64 = struct.Struct("<Q").pack
_PACK_TY_VAR = struct.Struct("<BH").pack
_PACK_TY_APP = struct.Struct("<BIH").pack
_PACK_TM_VAR = struct.Struct("<BI").pack
_PACK_TM_CONST = struct.Struct("<BIH").pack
_PACK_ENV_LENS = struct.Struct("<II").pack
_PACK_LEDGER_HDR = struct.Struct("<4sQBBBB").pack
_UNPACK_LEDGER_HDR = struct.Struct("<4sQBBBB").unpack_from
_UNPACK_U16 = struct.Struct("<H").unpack_from
_UNPACK_U32 = struct.Struct("<I").unpack_from
_UNPACK_U64 = struct.Struct("<Q").unpack_from
_PACK_CTOR_SIG = struct.Struct("<IH").pack
_PACK_CONST_DG = struct.Struct("<BIHB").pack
_PACK_CTOR_DG = struct.Struct("<BIHII").pack


class CoreError(Exception):
    """Kernel rejection carrying the exact §4.7 negative error code."""

    def __init__(self, code: int, message: str = "") -> None:
        self.code = code
        self.message = message
        name = ERROR_NAMES.get(code, str(code))
        super().__init__(f"{name} ({code}): {message}" if message else f"{name} ({code})")


# ============================================================================
# §4.1 Dual Digest v2:sha512+sha3_512
# ============================================================================

HashFn = Callable[[bytes, bytes], bytes]


class HashV2:
    """Streaming dual digest: SHA-512(tag || payload) || SHA3-512(tag || payload)."""

    __slots__ = ("_tag", "_s512", "_s3", "_override", "_buf")

    def __init__(self, tag: bytes, hash_fn: Optional[HashFn] = None) -> None:
        self._tag = tag
        self._override = hash_fn
        if hash_fn is None:
            self._s512 = hashlib.sha512(tag)
            self._s3 = hashlib.sha3_512(tag)
            self._buf = None
        else:
            self._s512 = None
            self._s3 = None
            self._buf = bytearray()

    def update(self, data: bytes) -> None:
        if self._override is None:
            self._s512.update(data)
            self._s3.update(data)
        else:
            self._buf.extend(data)

    def digest(self) -> bytes:
        if self._override is None:
            return self._s512.digest() + self._s3.digest()
        d = self._override(self._tag, bytes(self._buf))
        if len(d) != 128:
            raise ValueError(f"hash_fn must return 128 bytes, got {len(d)}")
        return d


def hv2(tag: bytes, payload: bytes, hash_fn: Optional[HashFn] = None) -> bytes:
    """One-shot dual digest v2:sha512+sha3_512."""
    if hash_fn is not None:
        d = hash_fn(tag, payload)
        if len(d) != 128:
            raise ValueError(f"hash_fn must return 128 bytes, got {len(d)}")
        return d
    h512 = hashlib.sha512(tag)
    h512.update(payload)
    h3 = hashlib.sha3_512(tag)
    h3.update(payload)
    return h512.digest() + h3.digest()


# ============================================================================
# §2 ChkISA 23-Opcode Deterministic Virtual Machine
# ============================================================================


@dataclass
class VmOut:
    status: int = VM_REJECT
    trap: int = TRAP_NONE
    pc: int = 0
    fuel_used: int = 0


def vm_run(
    code: bytes,
    n_instrs: int,
    mem: bytearray,
    ro_end: int,
    fuel: int,
    mem_hi: int,
) -> Tuple[VmOut, int]:
    """
    Execute ChkISA bytecode strictly following §2.1–§2.4.

    Returns (VmOut, updated_mem_hi).
    Caller must guarantee `mem` has length VM_MEM_BYTES with `[ro_end..VM_MEM_BYTES)` zeroed.
    """
    if len(code) != n_instrs * 4:
        raise ValueError("code byte length must equal 4 * n_instrs")
    if len(mem) != VM_MEM_BYTES:
        raise ValueError("mem must have exact length VM_MEM_BYTES")

    regs = [0] * 16
    pc = 0
    fuel_left = fuel
    fuel_used = 0
    m = mem
    hi = mem_hi
    mask64 = MASK64

    while True:
        # 1. Fuel check
        if fuel_left == 0:
            return VmOut(VM_OOF, TRAP_NONE, pc, fuel_used), hi
        # 2. PC bounds check
        if pc >= n_instrs:
            return VmOut(VM_TRAP, TRAP_PC, pc, fuel_used), hi
        # 3. Consume 1 fuel
        fuel_left -= 1
        fuel_used += 1
        # 4. Fetch instruction bytes (LE u32 = op | dst<<8 | a<<16 | b<<24)
        off4 = pc << 2
        op = code[off4]
        dst = code[off4 + 1]
        a = code[off4 + 2]
        b = code[off4 + 3]
        if op >= VM_NUM_OPS:
            return VmOut(VM_TRAP, TRAP_BAD_OP, pc, fuel_used), hi

        # 5–8. Field checks, memory/div traps, and execution
        if op == VM_OP_CONST:
            if dst & 0x80:
                return VmOut(VM_TRAP, TRAP_BAD_FIELD, pc, fuel_used), hi
            reg = dst & 15
            lane = (dst >> 4) & 3
            keep = (dst >> 6) & 1
            imm16 = a | (b << 8)
            shift = lane << 4
            val = imm16 << shift
            if keep == 0:
                regs[reg] = val
            else:
                regs[reg] = (regs[reg] & (~(0xFFFF << shift) & mask64)) | val
            pc += 1
        elif op == VM_OP_MOV:
            if dst >= 16 or a >= 16 or b != 0:
                return VmOut(VM_TRAP, TRAP_BAD_FIELD, pc, fuel_used), hi
            regs[dst] = regs[a]
            pc += 1
        elif op <= VM_OP_LTU:
            if dst >= 16 or a >= 16 or b >= 16:
                return VmOut(VM_TRAP, TRAP_BAD_FIELD, pc, fuel_used), hi
            va = regs[a]
            vb = regs[b]
            if op == VM_OP_ADD:
                regs[dst] = (va + vb) & mask64
            elif op == VM_OP_SUB:
                regs[dst] = (va - vb) & mask64
            elif op == VM_OP_MUL:
                regs[dst] = (va * vb) & mask64
            elif op == VM_OP_DIVU:
                if vb == 0:
                    return VmOut(VM_TRAP, TRAP_DIV_ZERO, pc, fuel_used), hi
                regs[dst] = va // vb
            elif op == VM_OP_MODU:
                if vb == 0:
                    return VmOut(VM_TRAP, TRAP_DIV_ZERO, pc, fuel_used), hi
                regs[dst] = va % vb
            elif op == VM_OP_AND:
                regs[dst] = va & vb
            elif op == VM_OP_OR:
                regs[dst] = va | vb
            elif op == VM_OP_XOR:
                regs[dst] = va ^ vb
            elif op == VM_OP_SHL:
                regs[dst] = (va << (vb & 63)) & mask64
            elif op == VM_OP_SHRU:
                regs[dst] = va >> (vb & 63)
            elif op == VM_OP_EQ:
                regs[dst] = 1 if va == vb else 0
            else:  # VM_OP_LTU
                regs[dst] = 1 if va < vb else 0
            pc += 1
        elif op <= VM_OP_STORE64:
            if dst >= 16 or a >= 16:
                return VmOut(VM_TRAP, TRAP_BAD_FIELD, pc, fuel_used), hi
            base = regs[a]
            imm8 = b
            if op == VM_OP_LOAD8 or op == VM_OP_STORE8:
                w = 1
            elif op == VM_OP_LOAD32 or op == VM_OP_STORE32:
                w = 4
            else:
                w = 8
            # Overflow-free bounds check (§2.3)
            if base > VM_MEM_BYTES - w - imm8:
                return VmOut(VM_TRAP, TRAP_MEM_OOB, pc, fuel_used), hi
            ea = base + imm8
            if op <= VM_OP_LOAD64:
                if op == VM_OP_LOAD8:
                    regs[dst] = m[ea]
                elif op == VM_OP_LOAD32:
                    regs[dst] = _UNPACK_U32(m, ea)[0]
                else:
                    regs[dst] = _UNPACK_U64(m, ea)[0]
            else:
                if ea < ro_end:
                    return VmOut(VM_TRAP, TRAP_RO_WRITE, pc, fuel_used), hi
                v = regs[dst]
                if op == VM_OP_STORE8:
                    m[ea] = v & 0xFF
                elif op == VM_OP_STORE32:
                    m[ea : ea + 4] = _PACK_U32(v & 0xFFFFFFFF)
                else:
                    m[ea : ea + 8] = _PACK_U64(v)
                end_ea = ea + w
                if end_ea > hi:
                    hi = end_ea
            pc += 1
        elif op == VM_OP_JZ:
            if dst >= 16:
                return VmOut(VM_TRAP, TRAP_BAD_FIELD, pc, fuel_used), hi
            if regs[dst] == 0:
                pc = a | (b << 8)
            else:
                pc += 1
        elif op == VM_OP_JMP:
            if dst != 0:
                return VmOut(VM_TRAP, TRAP_BAD_FIELD, pc, fuel_used), hi
            pc = a | (b << 8)
        else:  # VM_OP_HALT
            if a != 0 or b != 0 or dst > 2:
                return VmOut(VM_TRAP, TRAP_BAD_FIELD, pc, fuel_used), hi
            return VmOut(dst, TRAP_NONE, pc, fuel_used), hi


# ============================================================================
# §1.4 HOL-W Kernel Data Structures
# ============================================================================


class TypeNode:
    __slots__ = ("tag", "depth", "a", "args", "max_tyvar", "canon_len", "key")

    def __init__(
        self,
        tag: int,
        depth: int,
        a: int,
        args: Tuple[int, ...],
        max_tyvar: int,
        canon_len: int,
    ) -> None:
        self.tag = tag
        self.depth = depth
        self.a = a
        self.args = args
        self.max_tyvar = max_tyvar
        self.canon_len = canon_len
        self.key = (tag, a, args)


class TermNode:
    __slots__ = (
        "tag",
        "has_fvar",
        "depth",
        "a",
        "b",
        "ty_args",
        "ty",
        "bvar_depth",
        "max_tyvar",
        "canon_len",
        "key",
    )

    def __init__(
        self,
        tag: int,
        has_fvar: int,
        depth: int,
        a: int,
        b: int,
        ty_args: Tuple[int, ...],
        ty: int,
        bvar_depth: int,
        max_tyvar: int,
        canon_len: int,
    ) -> None:
        self.tag = tag
        self.has_fvar = has_fvar
        self.depth = depth
        self.a = a
        self.b = b
        self.ty_args = ty_args
        self.ty = ty
        self.bvar_depth = bvar_depth
        self.max_tyvar = max_tyvar
        self.canon_len = canon_len
        self.key = (tag, a, b, ty_args)


@dataclass
class CtorEntry:
    ext_id: int
    arity: int
    kind: int  # 0=builtin, 1=defined
    abs_idx: int = NONE_IDX
    rep_idx: int = NONE_IDX
    rep_abs_thm: int = NONE_IDX
    abs_rep_thm: int = NONE_IDX


@dataclass
class ConstEntry:
    ext_id: int
    arity: int
    kind: int  # 0=builtin, 1=def, 2=abs, 3=rep
    ty: int
    rhs: int = NONE_IDX
    owner: int = NONE_IDX


@dataclass
class ThmEntry:
    digest: bytes
    concl: int
    axioms: int


@dataclass(frozen=True)
class StepThm:
    hyps: Tuple[int, ...]
    concl: int
    axioms: int


@dataclass
class CheckerEntry:
    hash: bytes
    code: bytes
    n_instrs: int
    sound_thm: int


@dataclass(frozen=True)
class TxMark:
    n_types: int
    n_ty_args: int
    n_terms: int
    n_ctors: int
    n_consts: int
    n_thms: int
    n_checkers: int
    n_chk_code: int
    n_ledger: int
    tip: bytes


# ============================================================================
# Binary Wire Reader (§4.4)
# ============================================================================


class _WireReader:
    __slots__ = ("data", "pos", "end")

    def __init__(self, data: bytes) -> None:
        self.data = data
        self.pos = 0
        self.end = len(data)

    def read_u8(self) -> int:
        p = self.pos
        if p + 1 > self.end:
            raise CoreError(ERR_DECODE, "truncated u8")
        self.pos = p + 1
        return self.data[p]

    def read_u16(self) -> int:
        p = self.pos
        if p + 2 > self.end:
            raise CoreError(ERR_DECODE, "truncated u16")
        self.pos = p + 2
        return _UNPACK_U16(self.data, p)[0]

    def read_u32(self) -> int:
        p = self.pos
        if p + 4 > self.end:
            raise CoreError(ERR_DECODE, "truncated u32")
        self.pos = p + 4
        return _UNPACK_U32(self.data, p)[0]

    def read_u64(self) -> int:
        p = self.pos
        if p + 8 > self.end:
            raise CoreError(ERR_DECODE, "truncated u64")
        self.pos = p + 8
        return _UNPACK_U64(self.data, p)[0]

    def read_bytes(self, n: int) -> bytes:
        p = self.pos
        if n < 0 or p + n > self.end:
            raise CoreError(ERR_DECODE, f"truncated {n} bytes")
        self.pos = p + n
        return self.data[p : p + n]

    def expect_header(self, expected_magic: bytes) -> None:
        hdr = self.read_bytes(8)
        if hdr[0:4] != expected_magic:
            raise CoreError(ERR_DECODE, f"bad magic: expected {expected_magic!r}")
        if hdr[4] != WIRE_VERSION:
            raise CoreError(ERR_DECODE, f"bad version: {hdr[4]}")
        if hdr[5] != WIRE_DIGEST_ALG:
            raise CoreError(ERR_DECODE, f"bad digest_alg: {hdr[5]}")
        if hdr[6] != 0 or hdr[7] != 0:
            raise CoreError(ERR_DECODE, "non-zero reserved header bytes")

    def expect_eof(self) -> None:
        if self.pos != self.end:
            raise CoreError(ERR_DECODE, f"trailing bytes: {self.end - self.pos}")


# ============================================================================
# §1, §3, §4 Core Layer-0 HOL-W State Machine
# ============================================================================


def _merge_hyps(h1: Tuple[int, ...], h2: Tuple[int, ...]) -> Tuple[int, ...]:
    if not h1:
        return h2
    if not h2:
        return h1
    if h1 == h2:
        return h1
    out: List[int] = []
    i = 0
    j = 0
    n1 = len(h1)
    n2 = len(h2)
    while i < n1 and j < n2:
        a = h1[i]
        b = h2[j]
        if a < b:
            out.append(a)
            i += 1
        elif b < a:
            out.append(b)
            j += 1
        else:
            out.append(a)
            i += 1
            j += 1
    if i < n1:
        out.extend(h1[i:])
    if j < n2:
        out.extend(h2[j:])
    return tuple(out)


def _remove_hyp(hyps: Tuple[int, ...], target: int) -> Tuple[int, ...]:
    if not hyps or target not in hyps:
        return hyps
    return tuple(h for h in hyps if h != target)


def _clamp_canon(n: int) -> int:
    return n if n <= MAX_CANON_BYTES else MAX_CANON_BYTES + 1


class HolState:
    """
    Complete clean-room Layer-0 HOL-W + ChkISA kernel state.

    All public entry points (`admit_holb`, `register_checker`, `admit_chk`, `replay_record`)
    are atomic transactions with exact LIFO rollback on any error.
    """

    def __init__(
        self,
        pin_override: Optional[bytes] = None,
        hash_fn: Optional[HashFn] = None,
    ) -> None:
        if pin_override is not None and len(pin_override) != 128:
            raise ValueError("pin_override must be exactly 128 bytes")
        self._pin_expected = pin_override if pin_override is not None else PIN_REFLECT_DEFGRAPH
        self._hash_fn = hash_fn

        # Flat interning tables + hash-cons maps
        self.types: List[TypeNode] = []
        self._type_map: Dict[tuple, int] = {}
        self._ty_args_count = 0

        self.terms: List[TermNode] = []
        self._term_map: Dict[tuple, int] = {}

        self.ctors: List[CtorEntry] = []
        self._ctor_by_ext: Dict[int, int] = {}

        self.consts: List[ConstEntry] = []
        self._const_by_ext: Dict[int, int] = {}

        self.thms: List[ThmEntry] = []
        self._thm_by_digest: Dict[bytes, int] = {}

        self.checkers: List[CheckerEntry] = []
        self._checker_by_hash: Dict[bytes, int] = {}
        self._chk_code_bytes = 0

        # Ledger tip chain (§4.4)
        self.n_ledger: int = 0
        self.tip: bytes = bytes(128)

        # Persistent VM memory with high-water reset (Rule 2.4)
        self._vm_mem = bytearray(VM_MEM_BYTES)
        self._mem_hi: int = 0
        self.last_vm = VmOut()

        # Initialize the 5 built-ins + their 2 signature types (Rule 1.4c)
        self._init_builtins()

    def _init_builtins(self) -> None:
        # 3 built-in type constructors
        self._add_ctor(CtorEntry(ext_id=TY_BOOL, arity=0, kind=0))
        self._add_ctor(CtorEntry(ext_id=TY_FUN, arity=2, kind=0))
        self._add_ctor(CtorEntry(ext_id=TY_IND, arity=0, kind=0))

        self.ty_bool = self.intern_ty_app(TY_BOOL, ())
        self.ty_ind = self.intern_ty_app(TY_IND, ())
        tv0 = self.intern_ty_var(0)
        eq_ty = self.mk_ty_fun(tv0, self.mk_ty_fun(tv0, self.ty_bool))
        choice_ty = self.mk_ty_fun(self.mk_ty_fun(tv0, self.ty_bool), tv0)

        # 2 built-in constants
        self._add_const(ConstEntry(ext_id=CONST_EQ, arity=1, kind=0, ty=eq_ty))
        self._add_const(ConstEntry(ext_id=CONST_CHOICE, arity=1, kind=0, ty=choice_ty))

    # ------------------------------------------------------------------
    # Transactional LIFO Checkpoint & Rollback (§1.4)
    # ------------------------------------------------------------------

    def _mark(self) -> TxMark:
        return TxMark(
            n_types=len(self.types),
            n_ty_args=self._ty_args_count,
            n_terms=len(self.terms),
            n_ctors=len(self.ctors),
            n_consts=len(self.consts),
            n_thms=len(self.thms),
            n_checkers=len(self.checkers),
            n_chk_code=self._chk_code_bytes,
            n_ledger=self.n_ledger,
            tip=self.tip,
        )

    def _rollback(self, mark: TxMark) -> None:
        while len(self.types) > mark.n_types:
            node = self.types.pop()
            del self._type_map[node.key]
        self._ty_args_count = mark.n_ty_args

        while len(self.terms) > mark.n_terms:
            node = self.terms.pop()
            del self._term_map[node.key]

        while len(self.ctors) > mark.n_ctors:
            c = self.ctors.pop()
            del self._ctor_by_ext[c.ext_id]

        while len(self.consts) > mark.n_consts:
            c = self.consts.pop()
            del self._const_by_ext[c.ext_id]

        while len(self.thms) > mark.n_thms:
            t = self.thms.pop()
            del self._thm_by_digest[t.digest]

        while len(self.checkers) > mark.n_checkers:
            ch = self.checkers.pop()
            del self._checker_by_hash[ch.hash]
        self._chk_code_bytes = mark.n_chk_code

        self.n_ledger = mark.n_ledger
        self.tip = mark.tip

    # ------------------------------------------------------------------
    # Table Insertion Helpers
    # ------------------------------------------------------------------

    def _add_ctor(self, entry: CtorEntry) -> int:
        if len(self.ctors) >= CAP_CTORS:
            raise CoreError(ERR_LIMIT, "CAP_CTORS exceeded")
        idx = len(self.ctors)
        self.ctors.append(entry)
        self._ctor_by_ext[entry.ext_id] = idx
        return idx

    def _add_const(self, entry: ConstEntry) -> int:
        if len(self.consts) >= CAP_CONSTS:
            raise CoreError(ERR_LIMIT, "CAP_CONSTS exceeded")
        idx = len(self.consts)
        self.consts.append(entry)
        self._const_by_ext[entry.ext_id] = idx
        return idx

    # ------------------------------------------------------------------
    # §1.5 Interning, Immutable Typing, and Binder-Consistency Walk
    # ------------------------------------------------------------------

    def intern_ty_var(self, var_id: int) -> int:
        if var_id < 0 or var_id >= 65536:
            raise CoreError(ERR_DECODE, f"invalid tyvar id {var_id}")
        key = (TY_VAR, var_id, ())
        existing = self._type_map.get(key)
        if existing is not None:
            return existing
        if len(self.types) >= CAP_TYPES:
            raise CoreError(ERR_LIMIT, "CAP_TYPES exceeded")
        idx = len(self.types)
        node = TypeNode(
            tag=TY_VAR,
            depth=1,
            a=var_id,
            args=(),
            max_tyvar=var_id,
            canon_len=3,
        )
        self.types.append(node)
        self._type_map[key] = idx
        return idx

    def intern_ty_app(self, ctor_idx: int, args: Tuple[int, ...]) -> int:
        if ctor_idx < 0 or ctor_idx >= len(self.ctors):
            raise CoreError(ERR_UNKNOWN, f"unknown ctor idx {ctor_idx}")
        ctor = self.ctors[ctor_idx]
        if len(args) > MAX_TY_ARITY:
            raise CoreError(ERR_LIMIT, "MAX_TY_ARITY exceeded")
        if len(args) != ctor.arity:
            raise CoreError(ERR_TYPE, f"ctor arity mismatch: expected {ctor.arity}, got {len(args)}")
        key = (TY_APP, ctor_idx, args)
        existing = self._type_map.get(key)
        if existing is not None:
            return existing

        max_d = 0
        max_tv = -1
        c_len = 7  # tag(1) + ext_id(4) + n(2)
        for a in args:
            an = self.types[a]
            if an.depth > max_d:
                max_d = an.depth
            if an.max_tyvar > max_tv:
                max_tv = an.max_tyvar
            c_len = _clamp_canon(c_len + an.canon_len)
        depth = 1 + max_d
        if depth > MAX_AST_DEPTH:
            raise CoreError(ERR_LIMIT, "MAX_AST_DEPTH exceeded in TypeNode")

        if len(self.types) >= CAP_TYPES:
            raise CoreError(ERR_LIMIT, "CAP_TYPES exceeded")
        if self._ty_args_count + len(args) > CAP_TY_ARGS:
            raise CoreError(ERR_LIMIT, "CAP_TY_ARGS exceeded")

        idx = len(self.types)
        node = TypeNode(
            tag=TY_APP,
            depth=depth,
            a=ctor_idx,
            args=args,
            max_tyvar=max_tv,
            canon_len=c_len,
        )
        self.types.append(node)
        self._type_map[key] = idx
        self._ty_args_count += len(args)
        return idx

    def mk_ty_fun(self, dom: int, rng: int) -> int:
        return self.intern_ty_app(TY_FUN, (dom, rng))

    def dest_ty_fun(self, ty_id: int) -> Optional[Tuple[int, int]]:
        tn = self.types[ty_id]
        if tn.tag == TY_APP and tn.a == TY_FUN:
            return tn.args[0], tn.args[1]
        return None

    def intern_bvar(self, bvar_idx: int, ty_id: int) -> int:
        if bvar_idx < 0 or bvar_idx >= 0xFFFFFFFF:
            raise CoreError(ERR_LIMIT, "bvar index overflow")
        key = (TM_BVAR, bvar_idx, ty_id, ())
        existing = self._term_map.get(key)
        if existing is not None:
            return existing
        tn = self.types[ty_id]
        depth = 1 + tn.depth
        if depth > MAX_AST_DEPTH:
            raise CoreError(ERR_LIMIT, "MAX_AST_DEPTH exceeded in BVAR")
        if len(self.terms) >= CAP_TERMS:
            raise CoreError(ERR_LIMIT, "CAP_TERMS exceeded")
        idx = len(self.terms)
        node = TermNode(
            tag=TM_BVAR,
            has_fvar=0,
            depth=depth,
            a=bvar_idx,
            b=ty_id,
            ty_args=(),
            ty=ty_id,
            bvar_depth=bvar_idx + 1,
            max_tyvar=tn.max_tyvar,
            canon_len=_clamp_canon(5 + tn.canon_len),
        )
        self.terms.append(node)
        self._term_map[key] = idx
        return idx

    def intern_fvar(self, fvar_id: int, ty_id: int) -> int:
        key = (TM_FVAR, fvar_id, ty_id, ())
        existing = self._term_map.get(key)
        if existing is not None:
            return existing
        tn = self.types[ty_id]
        depth = 1 + tn.depth
        if depth > MAX_AST_DEPTH:
            raise CoreError(ERR_LIMIT, "MAX_AST_DEPTH exceeded in FVAR")
        if len(self.terms) >= CAP_TERMS:
            raise CoreError(ERR_LIMIT, "CAP_TERMS exceeded")
        idx = len(self.terms)
        node = TermNode(
            tag=TM_FVAR,
            has_fvar=1,
            depth=depth,
            a=fvar_id,
            b=ty_id,
            ty_args=(),
            ty=ty_id,
            bvar_depth=0,
            max_tyvar=tn.max_tyvar,
            canon_len=_clamp_canon(5 + tn.canon_len),
        )
        self.terms.append(node)
        self._term_map[key] = idx
        return idx

    def intern_const(self, const_idx: int, ty_args: Tuple[int, ...]) -> int:
        if const_idx < 0 or const_idx >= len(self.consts):
            raise CoreError(ERR_UNKNOWN, f"unknown const idx {const_idx}")
        ce = self.consts[const_idx]
        if len(ty_args) > MAX_TY_ARITY:
            raise CoreError(ERR_LIMIT, "MAX_TY_ARITY exceeded")
        if len(ty_args) != ce.arity:
            raise CoreError(ERR_TYPE, f"const arity mismatch: expected {ce.arity}, got {len(ty_args)}")
        key = (TM_CONST, const_idx, 0, ty_args)
        existing = self._term_map.get(key)
        if existing is not None:
            return existing

        max_d = 0
        max_tv = -1
        c_len = 7  # tag(1) + ext_id(4) + n(2)
        for a in ty_args:
            an = self.types[a]
            if an.depth > max_d:
                max_d = an.depth
            if an.max_tyvar > max_tv:
                max_tv = an.max_tyvar
            c_len = _clamp_canon(c_len + an.canon_len)
        depth = 1 + max_d
        if depth > MAX_AST_DEPTH:
            raise CoreError(ERR_LIMIT, "MAX_AST_DEPTH exceeded in CONST")

        if ce.arity == 0:
            inst_ty = ce.ty
        else:
            ty_map = {i: ty_args[i] for i in range(ce.arity)}
            inst_ty = self.subst_type_in_type(ce.ty, ty_map)
        if self.types[inst_ty].max_tyvar > max_tv:
            max_tv = self.types[inst_ty].max_tyvar

        if len(self.terms) >= CAP_TERMS:
            raise CoreError(ERR_LIMIT, "CAP_TERMS exceeded")
        if self._ty_args_count + len(ty_args) > CAP_TY_ARGS:
            raise CoreError(ERR_LIMIT, "CAP_TY_ARGS exceeded")

        idx = len(self.terms)
        node = TermNode(
            tag=TM_CONST,
            has_fvar=0,
            depth=depth,
            a=const_idx,
            b=0,
            ty_args=ty_args,
            ty=inst_ty,
            bvar_depth=0,
            max_tyvar=max_tv,
            canon_len=c_len,
        )
        self.terms.append(node)
        self._term_map[key] = idx
        self._ty_args_count += len(ty_args)
        return idx

    def intern_app(self, fn_id: int, arg_id: int) -> int:
        key = (TM_APP, fn_id, arg_id, ())
        existing = self._term_map.get(key)
        if existing is not None:
            return existing
        fn_n = self.terms[fn_id]
        arg_n = self.terms[arg_id]
        fun_parts = self.dest_ty_fun(fn_n.ty)
        if fun_parts is None or fun_parts[0] != arg_n.ty:
            raise CoreError(ERR_TYPE, "APP function/argument type mismatch")
        depth = 1 + (fn_n.depth if fn_n.depth >= arg_n.depth else arg_n.depth)
        if depth > MAX_AST_DEPTH:
            raise CoreError(ERR_LIMIT, "MAX_AST_DEPTH exceeded in APP")
        if len(self.terms) >= CAP_TERMS:
            raise CoreError(ERR_LIMIT, "CAP_TERMS exceeded")
        idx = len(self.terms)
        node = TermNode(
            tag=TM_APP,
            has_fvar=fn_n.has_fvar | arg_n.has_fvar,
            depth=depth,
            a=fn_id,
            b=arg_id,
            ty_args=(),
            ty=fun_parts[1],
            bvar_depth=fn_n.bvar_depth if fn_n.bvar_depth >= arg_n.bvar_depth else arg_n.bvar_depth,
            max_tyvar=fn_n.max_tyvar if fn_n.max_tyvar >= arg_n.max_tyvar else arg_n.max_tyvar,
            canon_len=_clamp_canon(1 + fn_n.canon_len + arg_n.canon_len),
        )
        self.terms.append(node)
        self._term_map[key] = idx
        return idx

    def _check_binder_consistency(self, body_id: int, dom_ty: int) -> None:
        """Iterative (node, level) walk enforcing every BVar bound by this ABS has type dom_ty."""
        terms = self.terms
        if terms[body_id].bvar_depth == 0:
            return
        seen: set[Tuple[int, int]] = set()
        stack: List[Tuple[int, int]] = [(body_id, 0)]
        steps = 0
        while stack:
            node_id, level = stack.pop()
            n = terms[node_id]
            if n.bvar_depth <= level:
                continue
            pair = (node_id, level)
            if pair in seen:
                continue
            steps += 1
            if steps > MAX_TC_STEPS:
                raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in binder check")
            seen.add(pair)
            tag = n.tag
            if tag == TM_BVAR:
                if n.a == level and n.b != dom_ty:
                    raise CoreError(ERR_TYPE, "ABS binder type mismatch with bound BVar")
            elif tag == TM_APP:
                if len(stack) + 2 > MAX_STACK_ENTRIES:
                    raise CoreError(ERR_LIMIT, "stack overflow in binder check")
                if terms[n.b].bvar_depth > level:
                    stack.append((n.b, level))
                if n.a != n.b and terms[n.a].bvar_depth > level:
                    stack.append((n.a, level))
            elif tag == TM_ABS:
                nxt = level + 1
                if terms[n.b].bvar_depth > nxt:
                    if len(stack) + 1 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in binder check")
                    stack.append((n.b, nxt))

    def intern_abs(self, dom_ty: int, body_id: int) -> int:
        key = (TM_ABS, dom_ty, body_id, ())
        existing = self._term_map.get(key)
        if existing is not None:
            return existing
        dom_n = self.types[dom_ty]
        body_n = self.terms[body_id]
        depth = 1 + (dom_n.depth if dom_n.depth >= body_n.depth else body_n.depth)
        if depth > MAX_AST_DEPTH:
            raise CoreError(ERR_LIMIT, "MAX_AST_DEPTH exceeded in ABS")
        self._check_binder_consistency(body_id, dom_ty)
        abs_ty = self.mk_ty_fun(dom_ty, body_n.ty)
        if len(self.terms) >= CAP_TERMS:
            raise CoreError(ERR_LIMIT, "CAP_TERMS exceeded")
        idx = len(self.terms)
        node = TermNode(
            tag=TM_ABS,
            has_fvar=body_n.has_fvar,
            depth=depth,
            a=dom_ty,
            b=body_id,
            ty_args=(),
            ty=abs_ty,
            bvar_depth=body_n.bvar_depth - 1 if body_n.bvar_depth > 0 else 0,
            max_tyvar=dom_n.max_tyvar if dom_n.max_tyvar >= body_n.max_tyvar else body_n.max_tyvar,
            canon_len=_clamp_canon(1 + dom_n.canon_len + body_n.canon_len),
        )
        self.terms.append(node)
        self._term_map[key] = idx
        return idx

    # ------------------------------------------------------------------
    # §1.5 Memoized Iterative Rewriters & Abstract (Deterministic Work Meter)
    # ------------------------------------------------------------------

    def subst_type_in_type(
        self,
        ty_id: int,
        ty_map: Dict[int, int],
        memo: Optional[Dict[int, int]] = None,
        counter: Optional[List[int]] = None,
    ) -> int:
        if not ty_map or self.types[ty_id].max_tyvar < 0:
            return ty_id
        if memo is None:
            memo = {}
        if counter is None:
            counter = [0]
        if ty_id in memo:
            return memo[ty_id]

        types = self.types
        # Stack frames: (node_id, next_arg_idx) -> max height <= MAX_AST_DEPTH
        stack: List[Tuple[int, int]] = [(ty_id, 0)]
        while stack:
            nid, cidx = stack.pop()
            if nid in memo:
                continue
            tn = types[nid]
            if tn.max_tyvar < 0:
                memo[nid] = nid
                continue
            if cidx == 0:
                counter[0] += 1
                if counter[0] > MAX_TC_STEPS:
                    raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in subst_type_in_type")
                if tn.tag == TY_VAR:
                    memo[nid] = ty_map.get(tn.a, nid)
                    continue
            n_args = len(tn.args)
            while cidx < n_args and tn.args[cidx] in memo:
                cidx += 1
            if cidx < n_args:
                if len(stack) + 2 > MAX_STACK_ENTRIES:
                    raise CoreError(ERR_LIMIT, "stack overflow in subst_type_in_type")
                stack.append((nid, cidx + 1))
                stack.append((tn.args[cidx], 0))
            else:
                new_args = tuple(memo[a] for a in tn.args)
                if new_args == tn.args:
                    memo[nid] = nid
                else:
                    memo[nid] = self.intern_ty_app(tn.a, new_args)
        return memo[ty_id]

    def subst_type_in_term(
        self,
        tm_id: int,
        ty_map: Dict[int, int],
        tm_memo: Optional[Dict[int, int]] = None,
        ty_memo: Optional[Dict[int, int]] = None,
        tm_counter: Optional[List[int]] = None,
        ty_counter: Optional[List[int]] = None,
    ) -> int:
        if not ty_map or self.terms[tm_id].max_tyvar < 0:
            return tm_id
        if tm_memo is None:
            tm_memo = {}
        if ty_memo is None:
            ty_memo = {}
        if tm_counter is None:
            tm_counter = [0]
        if ty_counter is None:
            ty_counter = [0]
        if tm_id in tm_memo:
            return tm_memo[tm_id]

        terms = self.terms
        stack: List[Tuple[int, bool]] = [(tm_id, False)]
        while stack:
            nid, expanded = stack.pop()
            if nid in tm_memo:
                continue
            n = terms[nid]
            if n.max_tyvar < 0:
                tm_memo[nid] = nid
                continue
            tag = n.tag
            if not expanded:
                tm_counter[0] += 1
                if tm_counter[0] > MAX_TC_STEPS:
                    raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in subst_type_in_term")
                if tag == TM_BVAR:
                    nt = self.subst_type_in_type(n.b, ty_map, ty_memo, ty_counter)
                    tm_memo[nid] = nid if nt == n.b else self.intern_bvar(n.a, nt)
                elif tag == TM_FVAR:
                    nt = self.subst_type_in_type(n.b, ty_map, ty_memo, ty_counter)
                    tm_memo[nid] = nid if nt == n.b else self.intern_fvar(n.a, nt)
                elif tag == TM_CONST:
                    new_args = tuple(
                        self.subst_type_in_type(a, ty_map, ty_memo, ty_counter) for a in n.ty_args
                    )
                    tm_memo[nid] = nid if new_args == n.ty_args else self.intern_const(n.a, new_args)
                elif tag == TM_APP:
                    if len(stack) + 3 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in subst_type_in_term")
                    stack.append((nid, True))
                    if n.b not in tm_memo:
                        stack.append((n.b, False))
                    if n.a != n.b and n.a not in tm_memo:
                        stack.append((n.a, False))
                else:  # TM_ABS
                    if len(stack) + 2 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in subst_type_in_term")
                    stack.append((nid, True))
                    if n.b not in tm_memo:
                        stack.append((n.b, False))
            else:
                if tag == TM_APP:
                    nf = tm_memo[n.a]
                    nx = tm_memo[n.b]
                    tm_memo[nid] = nid if (nf == n.a and nx == n.b) else self.intern_app(nf, nx)
                else:  # TM_ABS
                    nd = self.subst_type_in_type(n.a, ty_map, ty_memo, ty_counter)
                    nb = tm_memo[n.b]
                    tm_memo[nid] = nid if (nd == n.a and nb == n.b) else self.intern_abs(nd, nb)
        return tm_memo[tm_id]

    def subst_fvar(
        self,
        tm_id: int,
        fvar_map: Dict[Tuple[int, int], int],
        memo: Optional[Dict[int, int]] = None,
        counter: Optional[List[int]] = None,
    ) -> int:
        if not fvar_map or not self.terms[tm_id].has_fvar:
            return tm_id
        if memo is None:
            memo = {}
        if counter is None:
            counter = [0]
        if tm_id in memo:
            return memo[tm_id]

        terms = self.terms
        stack: List[Tuple[int, bool]] = [(tm_id, False)]
        while stack:
            nid, expanded = stack.pop()
            if nid in memo:
                continue
            n = terms[nid]
            if not n.has_fvar:
                memo[nid] = nid
                continue
            tag = n.tag
            if not expanded:
                counter[0] += 1
                if counter[0] > MAX_TC_STEPS:
                    raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in subst_fvar")
                if tag == TM_FVAR:
                    memo[nid] = fvar_map.get((n.a, n.b), nid)
                elif tag == TM_APP:
                    if len(stack) + 3 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in subst_fvar")
                    stack.append((nid, True))
                    if n.b not in memo:
                        stack.append((n.b, False))
                    if n.a != n.b and n.a not in memo:
                        stack.append((n.a, False))
                else:  # TM_ABS
                    if len(stack) + 2 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in subst_fvar")
                    stack.append((nid, True))
                    if n.b not in memo:
                        stack.append((n.b, False))
            else:
                if tag == TM_APP:
                    nf = memo[n.a]
                    nx = memo[n.b]
                    memo[nid] = nid if (nf == n.a and nx == n.b) else self.intern_app(nf, nx)
                else:  # TM_ABS
                    nb = memo[n.b]
                    memo[nid] = nid if nb == n.b else self.intern_abs(n.a, nb)
        return memo[tm_id]

    def inst_bvar(self, body_id: int, arg_id: int) -> int:
        """Substitute BVar(0) with closed `arg_id` and decrement higher BVars (§1.6)."""
        terms = self.terms
        if terms[body_id].bvar_depth == 0:
            return body_id
        memo: Dict[Tuple[int, int], int] = {}
        stack: List[Tuple[int, int, bool]] = [(body_id, 0, False)]
        steps = 0
        while stack:
            nid, level, expanded = stack.pop()
            pair = (nid, level)
            if pair in memo:
                continue
            n = terms[nid]
            if n.bvar_depth <= level:
                memo[pair] = nid
                continue
            tag = n.tag
            if not expanded:
                steps += 1
                if steps > MAX_TC_STEPS:
                    raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in inst_bvar")
                if tag == TM_BVAR:
                    if n.a == level:
                        memo[pair] = arg_id
                    else:
                        memo[pair] = self.intern_bvar(n.a - 1, n.b)
                elif tag == TM_APP:
                    if len(stack) + 3 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in inst_bvar")
                    stack.append((nid, level, True))
                    if (n.b, level) not in memo:
                        stack.append((n.b, level, False))
                    if n.a != n.b and (n.a, level) not in memo:
                        stack.append((n.a, level, False))
                else:  # TM_ABS
                    if len(stack) + 2 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in inst_bvar")
                    stack.append((nid, level, True))
                    nxt = level + 1
                    if (n.b, nxt) not in memo:
                        stack.append((n.b, nxt, False))
            else:
                if tag == TM_APP:
                    nf = memo[(n.a, level)]
                    nx = memo[(n.b, level)]
                    memo[pair] = nid if (nf == n.a and nx == n.b) else self.intern_app(nf, nx)
                else:  # TM_ABS
                    nb = memo[(n.b, level + 1)]
                    memo[pair] = nid if nb == n.b else self.intern_abs(n.a, nb)
        return memo[(body_id, 0)]

    def abstract(self, tm_id: int, fvar_id: int, fvar_ty: int) -> int:
        """Replace FVar(fvar_id, fvar_ty) with BVar(level, fvar_ty) (§1.2, §1.5)."""
        terms = self.terms
        if not terms[tm_id].has_fvar:
            return tm_id
        memo: Dict[Tuple[int, int], int] = {}
        stack: List[Tuple[int, int, bool]] = [(tm_id, 0, False)]
        steps = 0
        while stack:
            nid, level, expanded = stack.pop()
            pair = (nid, level)
            if pair in memo:
                continue
            n = terms[nid]
            if not n.has_fvar:
                memo[pair] = nid
                continue
            tag = n.tag
            if not expanded:
                steps += 1
                if steps > MAX_TC_STEPS:
                    raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in abstract")
                if tag == TM_FVAR:
                    if n.a == fvar_id and n.b == fvar_ty:
                        memo[pair] = self.intern_bvar(level, fvar_ty)
                    else:
                        memo[pair] = nid
                elif tag == TM_APP:
                    if len(stack) + 3 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in abstract")
                    stack.append((nid, level, True))
                    if (n.b, level) not in memo:
                        stack.append((n.b, level, False))
                    if n.a != n.b and (n.a, level) not in memo:
                        stack.append((n.a, level, False))
                else:  # TM_ABS
                    if len(stack) + 2 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in abstract")
                    stack.append((nid, level, True))
                    nxt = level + 1
                    if (n.b, nxt) not in memo:
                        stack.append((n.b, nxt, False))
            else:
                if tag == TM_APP:
                    nf = memo[(n.a, level)]
                    nx = memo[(n.b, level)]
                    memo[pair] = nid if (nf == n.a and nx == n.b) else self.intern_app(nf, nx)
                else:  # TM_ABS
                    nb = memo[(n.b, level + 1)]
                    memo[pair] = nid if nb == n.b else self.intern_abs(n.a, nb)
        return memo[(tm_id, 0)]

    def _hyps_contain_fvar(self, hyps: Sequence[int], fvar_id: int, fvar_ty: int) -> bool:
        terms = self.terms
        seen: set[int] = set()
        stack: List[int] = []
        steps = 0
        for h in hyps:
            if terms[h].has_fvar and h not in seen:
                stack.append(h)
        while stack:
            nid = stack.pop()
            if nid in seen:
                continue
            n = terms[nid]
            if not n.has_fvar:
                continue
            steps += 1
            if steps > MAX_TC_STEPS:
                raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in free-var check")
            seen.add(nid)
            tag = n.tag
            if tag == TM_FVAR:
                if n.a == fvar_id and n.b == fvar_ty:
                    return True
            elif tag == TM_APP:
                if len(stack) + 2 > MAX_STACK_ENTRIES:
                    raise CoreError(ERR_LIMIT, "stack overflow in free-var check")
                if terms[n.b].has_fvar and n.b not in seen:
                    stack.append(n.b)
                if n.a != n.b and terms[n.a].has_fvar and n.a not in seen:
                    stack.append(n.a)
            elif tag == TM_ABS:
                if terms[n.b].has_fvar and n.b not in seen:
                    if len(stack) + 1 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in free-var check")
                    stack.append(n.b)
        return False

    # ------------------------------------------------------------------
    # §1.2 Derived Connectives & §1.3 Foundational Axioms
    # ------------------------------------------------------------------

    def mk_eq(self, lhs: int, rhs: int) -> int:
        lt = self.terms[lhs].ty
        if lt != self.terms[rhs].ty:
            raise CoreError(ERR_TYPE, "EQ operand type mismatch")
        eq_c = self.intern_const(CONST_EQ, (lt,))
        return self.intern_app(self.intern_app(eq_c, lhs), rhs)

    def dest_eq(self, tm_id: int) -> Optional[Tuple[int, int, int]]:
        t = self.terms[tm_id]
        if t.tag != TM_APP:
            return None
        rhs = t.b
        fn1 = self.terms[t.a]
        if fn1.tag != TM_APP:
            return None
        lhs = fn1.b
        fn2 = self.terms[fn1.a]
        if fn2.tag != TM_CONST or fn2.a != CONST_EQ:
            return None
        return fn2.ty_args[0], lhs, rhs

    def mk_true(self) -> int:
        id_b = self.intern_abs(self.ty_bool, self.intern_bvar(0, self.ty_bool))
        return self.mk_eq(id_b, id_b)

    def mk_false(self) -> int:
        id_b = self.intern_abs(self.ty_bool, self.intern_bvar(0, self.ty_bool))
        const_t = self.intern_abs(self.ty_bool, self.mk_true())
        return self.mk_eq(id_b, const_t)

    def mk_and(self, p: int, q: int) -> int:
        # Rule 1.2: p and q MUST be locally closed
        if self.terms[p].bvar_depth != 0 or self.terms[q].bvar_depth != 0:
            raise CoreError(ERR_RULE, "mk_and requires locally closed operands")
        bbb = self.mk_ty_fun(self.ty_bool, self.mk_ty_fun(self.ty_bool, self.ty_bool))
        f0 = self.intern_bvar(0, bbb)
        t_tm = self.mk_true()
        lhs = self.intern_abs(bbb, self.intern_app(self.intern_app(f0, p), q))
        rhs = self.intern_abs(bbb, self.intern_app(self.intern_app(f0, t_tm), t_tm))
        return self.mk_eq(lhs, rhs)

    def mk_imp(self, p: int, q: int) -> int:
        if self.terms[p].bvar_depth != 0 or self.terms[q].bvar_depth != 0:
            raise CoreError(ERR_RULE, "mk_imp requires locally closed operands")
        return self.mk_eq(self.mk_and(p, q), p)

    def mk_not(self, p: int) -> int:
        return self.mk_imp(p, self.mk_false())

    def mk_forall(self, fvar_id: int, tau: int, body: int) -> int:
        if self.terms[body].bvar_depth != 0:
            raise CoreError(ERR_RULE, "mk_forall requires locally closed body")
        lhs = self.intern_abs(tau, self.abstract(body, fvar_id, tau))
        rhs = self.intern_abs(tau, self.mk_true())
        return self.mk_eq(lhs, rhs)

    def mk_exists(self, fvar_id: int, tau: int, body: int, q_id: int) -> int:
        q = self.intern_fvar(q_id, self.ty_bool)
        inner = self.mk_forall(fvar_id, tau, self.mk_imp(body, q))
        return self.mk_forall(q_id, self.ty_bool, self.mk_imp(inner, q))

    def _axiom_term(self, k: int) -> Tuple[int, int]:
        if k == 0:  # AX_ETA
            t0 = self.intern_ty_var(0)
            t1 = self.intern_ty_var(1)
            ft = self.mk_ty_fun(t0, t1)
            f = self.intern_fvar(0, ft)
            lhs = self.intern_abs(t0, self.intern_app(f, self.intern_bvar(0, t0)))
            return self.mk_eq(lhs, f), AX_ETA
        if k == 1:  # AX_CHOICE
            t0 = self.intern_ty_var(0)
            pt = self.mk_ty_fun(t0, self.ty_bool)
            p = self.intern_fvar(0, pt)
            x = self.intern_fvar(1, t0)
            choice_p = self.intern_app(self.intern_const(CONST_CHOICE, (t0,)), p)
            return self.mk_imp(self.intern_app(p, x), self.intern_app(p, choice_p)), AX_CHOICE
        if k == 2:  # AX_INFINITY
            ind = self.ty_ind
            ind_ind = self.mk_ty_fun(ind, ind)
            f = self.intern_fvar(0, ind_ind)
            x = self.intern_fvar(1, ind)
            y = self.intern_fvar(2, ind)
            fx = self.intern_app(f, x)
            fy = self.intern_app(f, y)
            inj = self.mk_forall(
                1,
                ind,
                self.mk_forall(2, ind, self.mk_imp(self.mk_eq(fx, fy), self.mk_eq(x, y))),
            )
            surj = self.mk_forall(
                2,
                ind,
                self.mk_exists(1, ind, self.mk_eq(fx, y), 10),
            )
            concl = self.mk_exists(0, ind_ind, self.mk_and(inj, self.mk_not(surj)), 11)
            return concl, AX_INFINITY
        raise CoreError(ERR_AXIOM, f"forbidden foundational axiom k={k}")

    # ------------------------------------------------------------------
    # §4.3 Canonical Encoding (Streaming, Prefix-Free, Mid-Stream Bound)
    # ------------------------------------------------------------------

    def _stream_canon(self, is_term: bool, root_id: int, emit: Callable[[bytes], None]) -> int:
        """
        Stream canonical encoding of a type or term node into `emit`, enforcing
        MAX_CANON_BYTES mid-stream and iterative stack bounds.
        Returns exact number of bytes emitted.
        """
        types = self.types
        terms = self.terms
        ctors = self.ctors
        consts = self.consts

        # Exact equivalence pre-check: rejects billion-laughs DAGs in O(1)
        expected_len = terms[root_id].canon_len if is_term else types[root_id].canon_len
        if expected_len > MAX_CANON_BYTES:
            raise CoreError(ERR_LIMIT, "MAX_CANON_BYTES exceeded")

        # Stack entries: (kind_flag, node_id, next_child_idx)
        # kind_flag: 0 = type, 1 = term
        stack: List[Tuple[int, int, int]] = [(1 if is_term else 0, root_id, 0)]
        emitted = 0
        chunk = bytearray()

        def write_bytes(b: bytes) -> None:
            nonlocal emitted
            emitted += len(b)
            if emitted > MAX_CANON_BYTES:
                raise CoreError(ERR_LIMIT, "MAX_CANON_BYTES exceeded")
            chunk.extend(b)
            if len(chunk) >= 4096:
                emit(bytes(chunk))
                chunk.clear()

        while stack:
            kind, nid, cidx = stack.pop()
            if kind == 0:
                tn = types[nid]
                if tn.tag == TY_VAR:
                    write_bytes(_PACK_TY_VAR(TY_VAR, tn.a))
                else:
                    if cidx == 0:
                        write_bytes(_PACK_TY_APP(TY_APP, ctors[tn.a].ext_id, len(tn.args)))
                    if cidx < len(tn.args):
                        if len(stack) + 2 > MAX_STACK_ENTRIES:
                            raise CoreError(ERR_LIMIT, "stack overflow in canon_type")
                        if cidx + 1 < len(tn.args):
                            stack.append((0, nid, cidx + 1))
                        stack.append((0, tn.args[cidx], 0))
            else:
                n = terms[nid]
                tag = n.tag
                if tag == TM_BVAR or tag == TM_FVAR:
                    write_bytes(_PACK_TM_VAR(tag, n.a))
                    if len(stack) + 1 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in canon_term")
                    stack.append((0, n.b, 0))
                elif tag == TM_CONST:
                    if cidx == 0:
                        write_bytes(_PACK_TM_CONST(TM_CONST, consts[n.a].ext_id, len(n.ty_args)))
                    if cidx < len(n.ty_args):
                        if len(stack) + 2 > MAX_STACK_ENTRIES:
                            raise CoreError(ERR_LIMIT, "stack overflow in canon_term")
                        if cidx + 1 < len(n.ty_args):
                            stack.append((1, nid, cidx + 1))
                        stack.append((0, n.ty_args[cidx], 0))
                elif tag == TM_APP:
                    write_bytes(b"\x13")
                    if len(stack) + 2 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in canon_term")
                    stack.append((1, n.b, 0))
                    stack.append((1, n.a, 0))
                else:  # TM_ABS
                    write_bytes(b"\x14")
                    if len(stack) + 2 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in canon_term")
                    stack.append((1, n.b, 0))
                    stack.append((0, n.a, 0))

        if chunk:
            emit(bytes(chunk))
        return emitted

    def canon_type_bytes(self, ty_id: int) -> bytes:
        out = bytearray()
        self._stream_canon(False, ty_id, out.extend)
        return bytes(out)

    def canon_term_bytes(self, tm_id: int) -> bytes:
        out = bytearray()
        self._stream_canon(True, tm_id, out.extend)
        return bytes(out)

    def hash_thm_concl(self, tm_id: int) -> bytes:
        h = HashV2(TAG_THM, self._hash_fn)
        self._stream_canon(True, tm_id, h.update)
        return h.digest()

    def _insert_thm(self, concl_id: int, axioms: int) -> Tuple[int, bytes]:
        if axioms & ~ALLOWED_AXIOMS:
            raise CoreError(ERR_AXIOM, f"disallowed axiom bits: {axioms:#x}")
        digest = self.hash_thm_concl(concl_id)
        existing_idx = self._thm_by_digest.get(digest)
        if existing_idx is not None:
            if self.thms[existing_idx].concl == concl_id:
                return existing_idx, digest
            raise CoreError(ERR_HASH_COLLISION, "theorem digest collision with distinct AST")
        if len(self.thms) >= CAP_THMS:
            raise CoreError(ERR_LIMIT, "CAP_THMS exceeded")
        idx = len(self.thms)
        self.thms.append(ThmEntry(digest=digest, concl=concl_id, axioms=axioms))
        self._thm_by_digest[digest] = idx
        return idx, digest

    # ------------------------------------------------------------------
    # §3.2 Signature Collection & encode_pkg
    # ------------------------------------------------------------------

    def encode_pkg_into(
        self,
        ctx_terms: Sequence[int],
        claim_term: int,
        emit: Callable[[bytes], None],
        max_bytes: int,
    ) -> int:
        """
        Collect non-built-in signature of `ctx_terms ∪ {claim_term}` and stream
        `encode_pkg(sig, ctx, claim)` into `emit`, enforcing `max_bytes`.
        """
        types = self.types
        terms = self.terms
        ctors = self.ctors
        consts = self.consts

        visited_tm: set[int] = set()
        visited_ty: set[int] = set()
        found_ctors: set[int] = set()
        found_consts: set[int] = set()
        steps = 0

        ty_stack: List[int] = []
        tm_stack: List[int] = list(ctx_terms)
        tm_stack.append(claim_term)

        def drain_types() -> None:
            nonlocal steps
            while ty_stack:
                tid = ty_stack.pop()
                if tid in visited_ty:
                    continue
                steps += 1
                if steps > MAX_TC_STEPS:
                    raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in sig collection")
                visited_ty.add(tid)
                tn = types[tid]
                if tn.tag == TY_APP:
                    if ctors[tn.a].ext_id > TY_IND:
                        found_ctors.add(tn.a)
                    if len(ty_stack) + len(tn.args) > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in sig type walk")
                    for a in tn.args:
                        if a not in visited_ty:
                            ty_stack.append(a)

        while tm_stack:
            nid = tm_stack.pop()
            if nid in visited_tm:
                continue
            steps += 1
            if steps > MAX_TC_STEPS:
                raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in sig collection")
            visited_tm.add(nid)
            n = terms[nid]
            tag = n.tag
            if tag == TM_BVAR or tag == TM_FVAR:
                if n.b not in visited_ty:
                    ty_stack.append(n.b)
            elif tag == TM_CONST:
                if consts[n.a].ext_id > CONST_CHOICE:
                    found_consts.add(n.a)
                for a in n.ty_args:
                    if a not in visited_ty:
                        ty_stack.append(a)
            elif tag == TM_APP:
                if len(tm_stack) + 2 > MAX_STACK_ENTRIES:
                    raise CoreError(ERR_LIMIT, "stack overflow in sig term walk")
                if n.b not in visited_tm:
                    tm_stack.append(n.b)
                if n.a not in visited_tm:
                    tm_stack.append(n.a)
            else:  # TM_ABS
                if n.a not in visited_ty:
                    ty_stack.append(n.a)
                if n.b not in visited_tm:
                    if len(tm_stack) + 1 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in sig term walk")
                    tm_stack.append(n.b)
            drain_types()

        # Also collect non-builtin ctors occurring in sig.ty of found consts (no definition recursion)
        for c_idx in found_consts:
            cty = consts[c_idx].ty
            if cty not in visited_ty:
                ty_stack.append(cty)
        drain_types()

        sorted_ctors = sorted(found_ctors, key=lambda idx: ctors[idx].ext_id)
        sorted_consts = sorted(found_consts, key=lambda idx: consts[idx].ext_id)

        written = 0

        def bounded_emit(b: bytes) -> None:
            nonlocal written
            if written + len(b) > max_bytes:
                raise CoreError(ERR_LIMIT, "MAX_CHK_ENV exceeded in encode_pkg")
            emit(b)
            written += len(b)

        # n_tyc || n_tyc * (le32(ctor_ext) || le16(arity))
        bounded_emit(_PACK_U32(len(sorted_ctors)))
        for ctor_idx in sorted_ctors:
            ce = ctors[ctor_idx]
            bounded_emit(_PACK_CTOR_SIG(ce.ext_id, ce.arity))

        # n_const || n_const * (le32(const_ext) || le16(arity) || canon_type(sig.ty))
        bounded_emit(_PACK_U32(len(sorted_consts)))
        for const_idx in sorted_consts:
            ce = consts[const_idx]
            bounded_emit(_PACK_CTOR_SIG(ce.ext_id, ce.arity))
            self._stream_canon(False, ce.ty, bounded_emit)

        # n_ctx || n_ctx * canon_term(ctx_j) (positional, caller's order)
        bounded_emit(_PACK_U32(len(ctx_terms)))
        for ctx_tm in ctx_terms:
            self._stream_canon(True, ctx_tm, bounded_emit)

        # canon_term(claim)
        self._stream_canon(True, claim_term, bounded_emit)
        return written

    def encode_pkg_bytes(self, ctx_terms: Sequence[int], claim_term: int) -> bytes:
        out = bytearray()
        self.encode_pkg_into(ctx_terms, claim_term, out.extend, MAX_CHK_ENV - ENV_HEADER_BYTES)
        return bytes(out)

    # ------------------------------------------------------------------
    # §3.5 Pinned Roots, defgraph_digest, §3.7 ProgTree & Soundness Template
    # ------------------------------------------------------------------

    def _resolve_reflect_roots(self) -> Dict[int, int]:
        """Resolve all 26 root constants, checking existence, arity 0, and exact signature shapes."""
        roots: Dict[int, int] = {}
        for ext_id in REFLECT_ROOT_EXT_IDS:
            c_idx = self._const_by_ext.get(ext_id)
            if c_idx is None:
                raise CoreError(ERR_PIN, f"missing reflection root constant {ext_id:#010x}")
            ce = self.consts[c_idx]
            if ce.arity != 0 or ce.kind == 0:
                raise CoreError(ERR_PIN, f"root constant {ext_id:#010x} must have arity 0 and be defined")
            roots[ext_id] = c_idx

        # Validate mutual signature shapes (§3.5 table)
        prov_fun = self.dest_ty_fun(self.consts[roots[C_PROV_HOLW]].ty)
        if prov_fun is None or prov_fun[1] != self.ty_bool:
            raise CoreError(ERR_PIN, "C_PROV_HOLW must have type Bytes -> bool")
        ty_bytes = prov_fun[0]

        # C_VM_RUN_SPEC : Prog -> Bytes -> Bv64 -> VmRes
        r1 = self.dest_ty_fun(self.consts[roots[C_VM_RUN_SPEC]].ty)
        if r1 is None:
            raise CoreError(ERR_PIN, "C_VM_RUN_SPEC bad signature")
        ty_prog, rest1 = r1
        r2 = self.dest_ty_fun(rest1)
        if r2 is None or r2[0] != ty_bytes:
            raise CoreError(ERR_PIN, "C_VM_RUN_SPEC 2nd arg must be Bytes")
        r3 = self.dest_ty_fun(r2[1])
        if r3 is None:
            raise CoreError(ERR_PIN, "C_VM_RUN_SPEC bad signature")
        ty_bv64, ty_vmres = r3

        # C_PACK_ENV : Bytes -> Bytes -> Bytes -> Bytes
        expected_pack_ty = self.mk_ty_fun(
            ty_bytes, self.mk_ty_fun(ty_bytes, self.mk_ty_fun(ty_bytes, ty_bytes))
        )
        if self.consts[roots[C_PACK_ENV]].ty != expected_pack_ty:
            raise CoreError(ERR_PIN, "C_PACK_ENV type mismatch")

        # C_VM_ACCEPT : VmRes
        if self.consts[roots[C_VM_ACCEPT]].ty != ty_vmres:
            raise CoreError(ERR_PIN, "C_VM_ACCEPT type mismatch")

        # C_BYTES_LEN : Bytes -> Nat, C_N128 : Nat
        blen_fun = self.dest_ty_fun(self.consts[roots[C_BYTES_LEN]].ty)
        if blen_fun is None or blen_fun[0] != ty_bytes:
            raise CoreError(ERR_PIN, "C_BYTES_LEN type mismatch")
        ty_nat = blen_fun[1]
        if self.consts[roots[C_N128]].ty != ty_nat:
            raise CoreError(ERR_PIN, "C_N128 type mismatch")

        # C_PROG_LEAF : Word32 -> Prog, C_PROG_NODE : Prog -> Prog -> Prog
        leaf_fun = self.dest_ty_fun(self.consts[roots[C_PROG_LEAF]].ty)
        if leaf_fun is None or leaf_fun[1] != ty_prog:
            raise CoreError(ERR_PIN, "C_PROG_LEAF type mismatch")
        ty_w32 = leaf_fun[0]

        expected_node_ty = self.mk_ty_fun(ty_prog, self.mk_ty_fun(ty_prog, ty_prog))
        if self.consts[roots[C_PROG_NODE]].ty != expected_node_ty:
            raise CoreError(ERR_PIN, "C_PROG_NODE type mismatch")

        # C_NIB_0..15 : Nib, C_W32 : Nib^8 -> Word32
        ty_nib = self.consts[roots[C_NIB_BASE]].ty
        for k in range(1, 16):
            if self.consts[roots[C_NIB_BASE + k]].ty != ty_nib:
                raise CoreError(ERR_PIN, f"C_NIB_{k} type mismatch")
        expected_w32_ty = ty_w32
        for _ in range(8):
            expected_w32_ty = self.mk_ty_fun(ty_nib, expected_w32_ty)
        if self.consts[roots[C_W32]].ty != expected_w32_ty:
            raise CoreError(ERR_PIN, "C_W32 type mismatch")

        return roots

    def defgraph_digest(self) -> bytes:
        """Compute §3.5 definition-graph closure digest over all 26 reflection roots."""
        roots = self._resolve_reflect_roots()
        types = self.types
        terms = self.terms
        ctors = self.ctors
        consts = self.consts

        seen_consts: set[int] = set()
        seen_ctors: set[int] = set()
        visited_tm: set[int] = set()
        visited_ty: set[int] = set()
        work_consts: List[int] = []
        work_ctors: List[int] = []
        steps = 0

        def push_const(c_idx: int) -> None:
            if consts[c_idx].kind == 0 or c_idx in seen_consts:
                return
            if len(seen_consts) + len(seen_ctors) >= MAX_DEFGRAPH:
                raise CoreError(ERR_LIMIT, "MAX_DEFGRAPH exceeded")
            seen_consts.add(c_idx)
            work_consts.append(c_idx)

        def push_ctor(ctor_idx: int) -> None:
            if ctors[ctor_idx].kind == 0 or ctor_idx in seen_ctors:
                return
            if len(seen_consts) + len(seen_ctors) >= MAX_DEFGRAPH:
                raise CoreError(ERR_LIMIT, "MAX_DEFGRAPH exceeded")
            seen_ctors.add(ctor_idx)
            work_ctors.append(ctor_idx)

        def walk_type(root_ty: int) -> None:
            nonlocal steps
            if root_ty in visited_ty:
                return
            stack = [root_ty]
            while stack:
                tid = stack.pop()
                if tid in visited_ty:
                    continue
                steps += 1
                if steps > MAX_TC_STEPS:
                    raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in defgraph walk")
                visited_ty.add(tid)
                tn = types[tid]
                if tn.tag == TY_APP:
                    push_ctor(tn.a)
                    if len(stack) + len(tn.args) > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in defgraph type walk")
                    for a in tn.args:
                        if a not in visited_ty:
                            stack.append(a)

        def walk_term(root_tm: int) -> None:
            nonlocal steps
            if root_tm in visited_tm:
                return
            stack = [root_tm]
            while stack:
                nid = stack.pop()
                if nid in visited_tm:
                    continue
                steps += 1
                if steps > MAX_TC_STEPS:
                    raise CoreError(ERR_LIMIT, "MAX_TC_STEPS exceeded in defgraph walk")
                visited_tm.add(nid)
                n = terms[nid]
                tag = n.tag
                if tag == TM_BVAR or tag == TM_FVAR:
                    walk_type(n.b)
                elif tag == TM_CONST:
                    push_const(n.a)
                    for a in n.ty_args:
                        walk_type(a)
                elif tag == TM_APP:
                    if len(stack) + 2 > MAX_STACK_ENTRIES:
                        raise CoreError(ERR_LIMIT, "stack overflow in defgraph term walk")
                    if n.b not in visited_tm:
                        stack.append(n.b)
                    if n.a not in visited_tm:
                        stack.append(n.a)
                else:  # TM_ABS
                    walk_type(n.a)
                    if n.b not in visited_tm:
                        if len(stack) + 1 > MAX_STACK_ENTRIES:
                            raise CoreError(ERR_LIMIT, "stack overflow in defgraph term walk")
                        stack.append(n.b)

        # Seed with all 26 root constants in table order
        for ext_id in REFLECT_ROOT_EXT_IDS:
            push_const(roots[ext_id])

        while work_consts or work_ctors:
            while work_consts:
                c_idx = work_consts.pop()
                ce = consts[c_idx]
                walk_type(ce.ty)
                if ce.kind == 1:
                    walk_term(ce.rhs)
                elif ce.kind in (2, 3):
                    push_ctor(ce.owner)
            while work_ctors:
                ctor_idx = work_ctors.pop()
                te = ctors[ctor_idx]
                walk_term(self.thms[te.rep_abs_thm].concl)

        # Sort ascending by (kind_tag, ext_id): consts (0x01) before ctors (0x02)
        sorted_consts = sorted(seen_consts, key=lambda idx: consts[idx].ext_id)
        sorted_ctors = sorted(seen_ctors, key=lambda idx: ctors[idx].ext_id)
        n_records = len(sorted_consts) + len(sorted_ctors)

        h = HashV2(TAG_DEFGRAPH, self._hash_fn)
        h.update(_PACK_U32(n_records))

        for c_idx in sorted_consts:
            ce = consts[c_idx]
            h.update(_PACK_CONST_DG(0x01, ce.ext_id, ce.arity, ce.kind))
            self._stream_canon(False, ce.ty, h.update)
            if ce.kind == 1:
                self._stream_canon(True, ce.rhs, h.update)
            else:
                h.update(_PACK_U32(ctors[ce.owner].ext_id))

        for ctor_idx in sorted_ctors:
            te = ctors[ctor_idx]
            h.update(
                _PACK_CTOR_DG(
                    0x02,
                    te.ext_id,
                    te.arity,
                    consts[te.abs_idx].ext_id,
                    consts[te.rep_idx].ext_id,
                )
            )
            self._stream_canon(True, self.thms[te.rep_abs_thm].concl, h.update)

        return h.digest()

    def build_prog_tree(self, code: bytes, n_instrs: int, roots: Optional[Dict[int, int]] = None) -> int:
        """Build §3.7 pairwise bottom-up balanced ProgTree term from raw ChkISA bytecode."""
        if n_instrs < 1 or n_instrs > MAX_CHK_INSTRS or len(code) != 4 * n_instrs:
            raise CoreError(ERR_DECODE, "invalid bytecode length for build_prog_tree")
        if roots is None:
            roots = self._resolve_reflect_roots()
        c_w32 = self.intern_const(roots[C_W32], ())
        c_leaf = self.intern_const(roots[C_PROG_LEAF], ())
        c_node = self.intern_const(roots[C_PROG_NODE], ())
        nibs = [self.intern_const(roots[C_NIB_BASE + k], ()) for k in range(16)]

        level: List[int] = []
        for i in range(n_instrs):
            w = _UNPACK_U32(code, i << 2)[0]
            word_tm = c_w32
            for j in range(8):
                word_tm = self.intern_app(word_tm, nibs[(w >> (j << 2)) & 0xF])
            level.append(self.intern_app(c_leaf, word_tm))

        while len(level) > 1:
            nxt: List[int] = []
            i = 0
            m = len(level)
            while i + 1 < m:
                nxt.append(self.intern_app(self.intern_app(c_node, level[i]), level[i + 1]))
                i += 2
            if i < m:
                nxt.append(level[i])
            level = nxt
        return level[0]

    def soundness_template(self, code: bytes, n_instrs: int, roots: Optional[Dict[int, int]] = None) -> int:
        """Build §3.7 expected soundness theorem conclusion S_expected."""
        if roots is None:
            roots = self._resolve_reflect_roots()
        prog_tm = self.build_prog_tree(code, n_instrs, roots)

        ty_bytes = self.dest_ty_fun(self.consts[roots[C_PROV_HOLW]].ty)[0]
        r1 = self.dest_ty_fun(self.consts[roots[C_VM_RUN_SPEC]].ty)
        r2 = self.dest_ty_fun(r1[1])
        ty_bv64 = self.dest_ty_fun(r2[1])[0]

        c_prov = self.intern_const(roots[C_PROV_HOLW], ())
        c_vm = self.intern_const(roots[C_VM_RUN_SPEC], ())
        c_pack = self.intern_const(roots[C_PACK_ENV], ())
        c_accept = self.intern_const(roots[C_VM_ACCEPT], ())
        c_blen = self.intern_const(roots[C_BYTES_LEN], ())
        c_n128 = self.intern_const(roots[C_N128], ())

        h = self.intern_fvar(0, ty_bytes)
        p = self.intern_fvar(1, ty_bytes)
        c = self.intern_fvar(2, ty_bytes)
        f = self.intern_fvar(3, ty_bv64)

        a1 = self.mk_eq(self.intern_app(c_blen, h), c_n128)
        env = self.intern_app(self.intern_app(self.intern_app(c_pack, h), p), c)
        vm_res = self.intern_app(self.intern_app(self.intern_app(c_vm, prog_tm), env), f)
        a2 = self.mk_eq(vm_res, c_accept)
        a3 = self.intern_app(c_prov, p)

        body = self.mk_imp(a1, self.mk_imp(a2, a3))
        s = self.mk_forall(3, ty_bv64, body)
        s = self.mk_forall(2, ty_bytes, s)
        s = self.mk_forall(1, ty_bytes, s)
        s = self.mk_forall(0, ty_bytes, s)
        return s

    # ------------------------------------------------------------------
    # §4.4 Record Stream Decoder & §1.6 ProofOps (0..13)
    # ------------------------------------------------------------------

    def _decode_record_stream(
        self, r: _WireReader, allow_ops: bool
    ) -> Tuple[List[int], List[int], List[StepThm], bool]:
        n_records = r.read_u32()
        if n_records > MAX_RECORDS:
            raise CoreError(ERR_LIMIT, "MAX_RECORDS exceeded")

        pool_types: List[int] = []
        pool_terms: List[int] = []
        steps: List[StepThm] = []
        hyp_pool_used = 0
        last_was_op = False

        def check_ty(idx: int) -> int:
            if idx >= len(pool_types):
                raise CoreError(ERR_DECODE, f"forward/OOB type pool index {idx}")
            return pool_types[idx]

        def check_tm(idx: int) -> int:
            if idx >= len(pool_terms):
                raise CoreError(ERR_DECODE, f"forward/OOB term pool index {idx}")
            return pool_terms[idx]

        def check_step(idx: int) -> StepThm:
            if idx >= len(steps):
                raise CoreError(ERR_DECODE, f"forward/OOB step index {idx}")
            return steps[idx]

        def push_step(step: StepThm) -> None:
            nonlocal hyp_pool_used
            if len(steps) >= CAP_STEPS:
                raise CoreError(ERR_LIMIT, "CAP_STEPS exceeded")
            hyp_pool_used += len(step.hyps)
            if hyp_pool_used > CAP_HYP_POOL:
                raise CoreError(ERR_LIMIT, "CAP_HYP_POOL exceeded")
            steps.append(step)

        for _ in range(n_records):
            tag = r.read_u8()
            if tag == TY_VAR:
                var_id = r.read_u16()
                pool_types.append(self.intern_ty_var(var_id))
                last_was_op = False
            elif tag == TY_APP:
                ctor_ext = r.read_u32()
                n = r.read_u16()
                if n > MAX_TY_ARITY:
                    raise CoreError(ERR_LIMIT, "MAX_TY_ARITY exceeded")
                args = tuple(check_ty(r.read_u32()) for _ in range(n))
                ctor_idx = self._ctor_by_ext.get(ctor_ext)
                if ctor_idx is None:
                    raise CoreError(ERR_UNKNOWN, f"unknown ctor ext_id {ctor_ext:#x}")
                pool_types.append(self.intern_ty_app(ctor_idx, args))
                last_was_op = False
            elif tag == TM_BVAR:
                bvar_idx = r.read_u32()
                ty = check_ty(r.read_u32())
                pool_terms.append(self.intern_bvar(bvar_idx, ty))
                last_was_op = False
            elif tag == TM_FVAR:
                fvar_id = r.read_u32()
                ty = check_ty(r.read_u32())
                pool_terms.append(self.intern_fvar(fvar_id, ty))
                last_was_op = False
            elif tag == TM_CONST:
                const_ext = r.read_u32()
                n = r.read_u16()
                if n > MAX_TY_ARITY:
                    raise CoreError(ERR_LIMIT, "MAX_TY_ARITY exceeded")
                ty_args = tuple(check_ty(r.read_u32()) for _ in range(n))
                const_idx = self._const_by_ext.get(const_ext)
                if const_idx is None:
                    raise CoreError(ERR_UNKNOWN, f"unknown const ext_id {const_ext:#x}")
                pool_terms.append(self.intern_const(const_idx, ty_args))
                last_was_op = False
            elif tag == TM_APP:
                fn_tm = check_tm(r.read_u32())
                arg_tm = check_tm(r.read_u32())
                pool_terms.append(self.intern_app(fn_tm, arg_tm))
                last_was_op = False
            elif tag == TM_ABS:
                dom_ty = check_ty(r.read_u32())
                body_tm = check_tm(r.read_u32())
                pool_terms.append(self.intern_abs(dom_ty, body_tm))
                last_was_op = False
            elif allow_ops and 0x20 <= tag < 0x20 + NUM_PROOF_OPS:
                if len(steps) >= MAX_PROOF_OPS:
                    raise CoreError(ERR_LIMIT, "MAX_PROOF_OPS exceeded")
                op = tag - 0x20
                step = self._exec_proof_op(op, r, check_ty, check_tm, check_step)
                push_step(step)
                last_was_op = True
            else:
                raise CoreError(ERR_DECODE, f"invalid record tag {tag:#04x}")

        return pool_types, pool_terms, steps, last_was_op

    def _exec_proof_op(
        self,
        op: int,
        r: _WireReader,
        check_ty: Callable[[int], int],
        check_tm: Callable[[int], int],
        check_step: Callable[[int], StepThm],
    ) -> StepThm:
        if op == OP_REFL:
            t = check_tm(r.read_u32())
            if self.terms[t].bvar_depth != 0:
                raise CoreError(ERR_RULE, "REFL requires closed term")
            return StepThm((), self.mk_eq(t, t), 0)

        if op == OP_TRANS:
            s1 = check_step(r.read_u32())
            s2 = check_step(r.read_u32())
            eq1 = self.dest_eq(s1.concl)
            eq2 = self.dest_eq(s2.concl)
            if eq1 is None or eq2 is None or eq1[2] != eq2[1]:
                raise CoreError(ERR_RULE, "TRANS endpoints mismatch")
            return StepThm(_merge_hyps(s1.hyps, s2.hyps), self.mk_eq(eq1[1], eq2[2]), s1.axioms | s2.axioms)

        if op == OP_MK_COMB:
            s1 = check_step(r.read_u32())
            s2 = check_step(r.read_u32())
            eq1 = self.dest_eq(s1.concl)
            eq2 = self.dest_eq(s2.concl)
            if eq1 is None or eq2 is None:
                raise CoreError(ERR_RULE, "MK_COMB requires two equalities")
            f_tm, g_tm = eq1[1], eq1[2]
            x_tm, y_tm = eq2[1], eq2[2]
            fun_parts = self.dest_ty_fun(self.terms[f_tm].ty)
            if fun_parts is None or fun_parts[0] != self.terms[x_tm].ty:
                raise CoreError(ERR_TYPE, "MK_COMB function/argument type mismatch")
            lhs = self.intern_app(f_tm, x_tm)
            rhs = self.intern_app(g_tm, y_tm)
            return StepThm(_merge_hyps(s1.hyps, s2.hyps), self.mk_eq(lhs, rhs), s1.axioms | s2.axioms)

        if op == OP_ABS:
            fvar_id = r.read_u32()
            ty = check_ty(r.read_u32())
            s = check_step(r.read_u32())
            eq = self.dest_eq(s.concl)
            if eq is None:
                raise CoreError(ERR_RULE, "ABS requires equality theorem")
            if self._hyps_contain_fvar(s.hyps, fvar_id, ty):
                raise CoreError(ERR_RULE, "ABS variable occurs free in hypotheses")
            abs_l = self.intern_abs(ty, self.abstract(eq[1], fvar_id, ty))
            abs_r = self.intern_abs(ty, self.abstract(eq[2], fvar_id, ty))
            return StepThm(s.hyps, self.mk_eq(abs_l, abs_r), s.axioms)

        if op == OP_BETA:
            abs_t = check_tm(r.read_u32())
            arg = check_tm(r.read_u32())
            abs_n = self.terms[abs_t]
            arg_n = self.terms[arg]
            if abs_n.bvar_depth != 0 or arg_n.bvar_depth != 0:
                raise CoreError(ERR_RULE, "BETA requires closed terms")
            if abs_n.tag != TM_ABS:
                raise CoreError(ERR_RULE, "BETA requires ABS term")
            if arg_n.ty != abs_n.a:
                raise CoreError(ERR_TYPE, "BETA argument type mismatch")
            lhs = self.intern_app(abs_t, arg)
            rhs = self.inst_bvar(abs_n.b, arg)
            return StepThm((), self.mk_eq(lhs, rhs), 0)

        if op == OP_ASSUME:
            p = check_tm(r.read_u32())
            pn = self.terms[p]
            if pn.bvar_depth != 0:
                raise CoreError(ERR_RULE, "ASSUME requires closed term")
            if pn.ty != self.ty_bool:
                raise CoreError(ERR_TYPE, "ASSUME requires bool term")
            return StepThm((p,), p, 0)

        if op == OP_EQ_MP:
            s_eq = check_step(r.read_u32())
            s_p = check_step(r.read_u32())
            eq = self.dest_eq(s_eq.concl)
            if eq is None or eq[1] != s_p.concl:
                raise CoreError(ERR_RULE, "EQ_MP premise mismatch")
            return StepThm(_merge_hyps(s_eq.hyps, s_p.hyps), eq[2], s_eq.axioms | s_p.axioms)

        if op == OP_DEDUCT_ANTISYM:
            s1 = check_step(r.read_u32())
            s2 = check_step(r.read_u32())
            p = s1.concl
            q = s2.concl
            hyps = _merge_hyps(_remove_hyp(s1.hyps, q), _remove_hyp(s2.hyps, p))
            return StepThm(hyps, self.mk_eq(p, q), s1.axioms | s2.axioms)

        if op == OP_INST_TYPE:
            n = r.read_u32()
            if n > MAX_SUBST_LEN:
                raise CoreError(ERR_LIMIT, "MAX_SUBST_LEN exceeded in INST_TYPE")
            ty_map: Dict[int, int] = {}
            for _ in range(n):
                var_id = r.read_u16()
                ty = check_ty(r.read_u32())
                if var_id in ty_map:
                    raise CoreError(ERR_DUPLICATE, f"duplicate INST_TYPE var {var_id}")
                ty_map[var_id] = ty
            s = check_step(r.read_u32())
            if not ty_map:
                return s
            tm_memo: Dict[int, int] = {}
            ty_memo: Dict[int, int] = {}
            tm_counter = [0]
            ty_counter = [0]
            new_hyps = tuple(
                sorted(
                    {
                        self.subst_type_in_term(h, ty_map, tm_memo, ty_memo, tm_counter, ty_counter)
                        for h in s.hyps
                    }
                )
            )
            new_concl = self.subst_type_in_term(s.concl, ty_map, tm_memo, ty_memo, tm_counter, ty_counter)
            return StepThm(new_hyps, new_concl, s.axioms)

        if op == OP_INST_TERM:
            n = r.read_u32()
            if n > MAX_SUBST_LEN:
                raise CoreError(ERR_LIMIT, "MAX_SUBST_LEN exceeded in INST_TERM")
            fvar_map: Dict[Tuple[int, int], int] = {}
            for _ in range(n):
                fid = r.read_u32()
                ty = check_ty(r.read_u32())
                tm = check_tm(r.read_u32())
                key = (fid, ty)
                if key in fvar_map:
                    raise CoreError(ERR_DUPLICATE, f"duplicate INST_TERM key {key}")
                tmn = self.terms[tm]
                if tmn.bvar_depth != 0:
                    raise CoreError(ERR_RULE, "INST_TERM replacement must be closed")
                if tmn.ty != ty:
                    raise CoreError(ERR_TYPE, "INST_TERM replacement type mismatch")
                fvar_map[key] = tm
            s = check_step(r.read_u32())
            if not fvar_map:
                return s
            memo: Dict[int, int] = {}
            counter = [0]
            new_hyps = tuple(sorted({self.subst_fvar(h, fvar_map, memo, counter) for h in s.hyps}))
            new_concl = self.subst_fvar(s.concl, fvar_map, memo, counter)
            return StepThm(new_hyps, new_concl, s.axioms)

        if op == OP_DEF_CONST:
            ext_id = r.read_u32()
            arity = r.read_u16()
            rhs = check_tm(r.read_u32())
            if ext_id in self._const_by_ext:
                raise CoreError(ERR_DUPLICATE, f"constant ext_id {ext_id:#x} already exists")
            if arity > MAX_TY_ARITY:
                raise CoreError(ERR_LIMIT, "DEF_CONST arity exceeds MAX_TY_ARITY")
            rn = self.terms[rhs]
            if rn.bvar_depth != 0 or rn.has_fvar:
                raise CoreError(ERR_RULE, "DEF_CONST rhs must be closed with no free variables")
            if rn.max_tyvar >= arity or self.types[rn.ty].max_tyvar >= arity:
                raise CoreError(ERR_RULE, "DEF_CONST rhs type variable exceeds arity")
            c_idx = self._add_const(
                ConstEntry(ext_id=ext_id, arity=arity, kind=1, ty=rn.ty, rhs=rhs, owner=NONE_IDX)
            )
            ty_vars = tuple(self.intern_ty_var(i) for i in range(arity))
            c_tm = self.intern_const(c_idx, ty_vars)
            def_eq = self.mk_eq(c_tm, rhs)
            self._insert_thm(def_eq, 0)
            return StepThm((), def_eq, 0)

        if op == OP_DEF_TYPE:
            ty_ext = r.read_u32()
            arity = r.read_u16()
            abs_ext = r.read_u32()
            rep_ext = r.read_u32()
            s_wit = check_step(r.read_u32())
            if (
                ty_ext in self._ctor_by_ext
                or abs_ext in self._const_by_ext
                or rep_ext in self._const_by_ext
                or abs_ext == rep_ext
            ):
                raise CoreError(ERR_DUPLICATE, "DEF_TYPE ext_id already in use or abs_ext == rep_ext")
            if arity > MAX_TY_ARITY:
                raise CoreError(ERR_LIMIT, "DEF_TYPE arity exceeds MAX_TY_ARITY")
            if s_wit.hyps:
                raise CoreError(ERR_RULE, "DEF_TYPE witness must have empty hypotheses")
            wit_n = self.terms[s_wit.concl]
            if wit_n.tag != TM_APP:
                raise CoreError(ERR_RULE, "DEF_TYPE witness conclusion must be App(P, w)")
            p_tm = wit_n.a
            p_n = self.terms[p_tm]
            if p_n.bvar_depth != 0 or p_n.has_fvar:
                raise CoreError(ERR_RULE, "DEF_TYPE predicate P must be closed with no free variables")
            p_fun = self.dest_ty_fun(p_n.ty)
            if p_fun is None or p_fun[1] != self.ty_bool:
                raise CoreError(ERR_TYPE, "DEF_TYPE predicate P must have type R -> bool")
            r_ty = p_fun[0]
            if p_n.max_tyvar >= arity or self.types[r_ty].max_tyvar >= arity:
                raise CoreError(ERR_RULE, "DEF_TYPE predicate/representation type variable exceeds arity")

            ctor_idx = self._add_ctor(CtorEntry(ext_id=ty_ext, arity=arity, kind=1))
            ty_vars = tuple(self.intern_ty_var(i) for i in range(arity))
            tn_ty = self.intern_ty_app(ctor_idx, ty_vars)
            abs_idx = self._add_const(
                ConstEntry(
                    ext_id=abs_ext,
                    arity=arity,
                    kind=2,
                    ty=self.mk_ty_fun(r_ty, tn_ty),
                    rhs=NONE_IDX,
                    owner=ctor_idx,
                )
            )
            rep_idx = self._add_const(
                ConstEntry(
                    ext_id=rep_ext,
                    arity=arity,
                    kind=3,
                    ty=self.mk_ty_fun(tn_ty, r_ty),
                    rhs=NONE_IDX,
                    owner=ctor_idx,
                )
            )
            abs_tm = self.intern_const(abs_idx, ty_vars)
            rep_tm = self.intern_const(rep_idx, ty_vars)

            a0 = self.intern_bvar(0, tn_ty)
            abs_rep = self.mk_eq(
                self.intern_abs(tn_ty, self.intern_app(abs_tm, self.intern_app(rep_tm, a0))),
                self.intern_abs(tn_ty, a0),
            )
            r0 = self.intern_bvar(0, r_ty)
            rep_abs = self.mk_eq(
                self.intern_abs(r_ty, self.intern_app(p_tm, r0)),
                self.intern_abs(
                    r_ty,
                    self.mk_eq(self.intern_app(rep_tm, self.intern_app(abs_tm, r0)), r0),
                ),
            )

            abs_rep_thm_idx, _ = self._insert_thm(abs_rep, s_wit.axioms)
            rep_abs_thm_idx, _ = self._insert_thm(rep_abs, s_wit.axioms)
            ce = self.ctors[ctor_idx]
            ce.abs_idx = abs_idx
            ce.rep_idx = rep_idx
            ce.abs_rep_thm = abs_rep_thm_idx
            ce.rep_abs_thm = rep_abs_thm_idx
            return StepThm((), abs_rep, s_wit.axioms)

        if op == OP_AXIOM:
            k = r.read_u8()
            concl, ax_bit = self._axiom_term(k)
            return StepThm((), concl, ax_bit)

        if op == OP_REF_THM:
            d = r.read_bytes(128)
            thm_idx = self._thm_by_digest.get(d)
            if thm_idx is None:
                raise CoreError(ERR_UNKNOWN, "REF_THM digest not found")
            te = self.thms[thm_idx]
            return StepThm((), te.concl, te.axioms)

        raise CoreError(ERR_DECODE, f"unknown ProofOp {op}")

    # ------------------------------------------------------------------
    # §3.4 & §3.6 Shared reflect_run + Inner Admission Logic
    # ------------------------------------------------------------------

    def _reflect_run(
        self,
        chk_idx: int,
        used_digests: Sequence[bytes],
        claim_tm: int,
        cert: bytes,
        fuel: int,
    ) -> Tuple[VmOut, bytes]:
        """Steps 2–6 of §3.4, shared by `.chk` admission and `.reg` operational witness."""
        if fuel > MAX_CHK_FUEL:
            raise CoreError(ERR_LIMIT, "fuel exceeds MAX_CHK_FUEL")
        if len(used_digests) > MAX_CHK_REFS:
            raise CoreError(ERR_LIMIT, "n_used exceeds MAX_CHK_REFS")

        ctx_terms: List[int] = []
        for d in used_digests:
            thm_idx = self._thm_by_digest.get(d)
            if thm_idx is None:
                raise CoreError(ERR_UNKNOWN, "used context theorem digest not found")
            ctx_terms.append(self.thms[thm_idx].concl)

        cn = self.terms[claim_tm]
        if cn.bvar_depth != 0:
            raise CoreError(ERR_RULE, "claim term must be locally closed")
        if cn.ty != self.ty_bool:
            raise CoreError(ERR_TYPE, "claim term must have type bool")

        # Rule 2.4: clear dirty high-water prefix before packing
        if self._mem_hi > 0:
            self._vm_mem[: self._mem_hi] = b"\x00" * self._mem_hi
            self._mem_hi = 0

        cert_len = len(cert)
        if ENV_HEADER_BYTES + cert_len > MAX_CHK_ENV:
            raise CoreError(ERR_LIMIT, "envelope exceeds MAX_CHK_ENV")

        # Pack pkg at vm_mem[136..]
        write_pos = ENV_HEADER_BYTES
        max_pkg = MAX_CHK_ENV - ENV_HEADER_BYTES - cert_len

        def write_mem(b: bytes) -> None:
            nonlocal write_pos
            end = write_pos + len(b)
            self._vm_mem[write_pos:end] = b
            write_pos = end
            if end > self._mem_hi:
                self._mem_hi = end

        claim_len = self.encode_pkg_into(ctx_terms, claim_tm, write_mem, max_pkg)
        env_len = ENV_HEADER_BYTES + claim_len + cert_len
        if env_len > MAX_CHK_ENV:
            raise CoreError(ERR_LIMIT, "envelope exceeds MAX_CHK_ENV")

        # Write cert after pkg and 136-byte header at [0..136)
        if cert_len > 0:
            self._vm_mem[ENV_HEADER_BYTES + claim_len : env_len] = cert
        if env_len > self._mem_hi:
            self._mem_hi = env_len
        claim_hash = self.hash_thm_concl(claim_tm)
        self._vm_mem[0:128] = claim_hash
        self._vm_mem[128:136] = _PACK_ENV_LENS(claim_len, cert_len)

        chk = self.checkers[chk_idx]
        out, new_hi = vm_run(chk.code, chk.n_instrs, self._vm_mem, env_len, fuel, self._mem_hi)
        self._mem_hi = new_hi
        self.last_vm = out
        return out, claim_hash

    def _admit_holb_inner(self, blob: bytes) -> bytes:
        if len(blob) > MAX_HOLB_BYTES:
            raise CoreError(ERR_LIMIT, "blob exceeds MAX_HOLB_BYTES")
        r = _WireReader(blob)
        r.expect_header(MAGIC_HOLB)
        _, _, steps, last_was_op = self._decode_record_stream(r, allow_ops=True)
        r.expect_eof()
        if not steps or not last_was_op:
            raise CoreError(ERR_DECODE, "last record of .holb must be a ProofOp")
        final_step = steps[-1]
        if final_step.hyps:
            raise CoreError(ERR_RULE, "final .holb step must have empty hypotheses")
        _, digest = self._insert_thm(final_step.concl, final_step.axioms)
        return digest

    def _register_checker_inner(self, blob: bytes) -> bytes:
        if len(blob) > MAX_REG_BYTES:
            raise CoreError(ERR_LIMIT, "blob exceeds MAX_REG_BYTES")
        r = _WireReader(blob)
        r.expect_header(MAGIC_REG)
        n_instrs = r.read_u32()
        if n_instrs == 0:
            raise CoreError(ERR_DECODE, "checker must have at least 1 instruction")
        if n_instrs > MAX_CHK_INSTRS:
            raise CoreError(ERR_LIMIT, "n_instrs exceeds MAX_CHK_INSTRS")
        code = r.read_bytes(n_instrs * 4)
        sound_thm_digest = r.read_bytes(128)
        w_fuel = r.read_u64()
        w_n_used = r.read_u32()
        if w_n_used > MAX_CHK_REFS:
            raise CoreError(ERR_LIMIT, "w_n_used exceeds MAX_CHK_REFS")
        w_used = [r.read_bytes(128) for _ in range(w_n_used)]
        _, pool_terms, _, _ = self._decode_record_stream(r, allow_ops=False)
        w_claim_idx = r.read_u32()
        if w_claim_idx >= len(pool_terms):
            raise CoreError(ERR_DECODE, "w_claim_idx out of bounds")
        w_claim = pool_terms[w_claim_idx]
        w_cert_len = r.read_u32()
        w_cert = r.read_bytes(w_cert_len)
        r.expect_eof()

        checker_hash = hv2(TAG_PROG, _PACK_U32(n_instrs) + code, self._hash_fn)

        # §3.6 Step 1: idempotent hit or collision guard (§4.6 #2)
        existing_idx = self._checker_by_hash.get(checker_hash)
        if existing_idx is not None:
            existing = self.checkers[existing_idx]
            if existing.n_instrs == n_instrs and existing.code == code:
                return checker_hash
            raise CoreError(ERR_HASH_COLLISION, "checker_hash collision with distinct bytecode")

        # §3.6 Step 2: lookup soundness theorem
        sound_thm_idx = self._thm_by_digest.get(sound_thm_digest)
        if sound_thm_idx is None:
            raise CoreError(ERR_UNKNOWN, "sound_thm digest not found")

        # §3.6 Step 3: verify pinned reflection roots and defgraph digest
        roots = self._resolve_reflect_roots()
        actual_dg = self.defgraph_digest()
        if actual_dg != self._pin_expected:
            raise CoreError(ERR_PIN, "defgraph_digest does not match PIN_REFLECT_DEFGRAPH")

        # §3.6 Step 4: TermId equality against S_expected
        s_expected = self.soundness_template(code, n_instrs, roots)
        if self.thms[sound_thm_idx].concl != s_expected:
            raise CoreError(ERR_SHAPE, "sound_thm conclusion does not match S_expected")

        # §3.6 Step 5: stage checker and run operational non-vacuity witness
        if len(self.checkers) >= CAP_CHECKERS:
            raise CoreError(ERR_LIMIT, "CAP_CHECKERS exceeded")
        if self._chk_code_bytes + len(code) > CAP_CHK_CODE_BYTES:
            raise CoreError(ERR_LIMIT, "CAP_CHK_CODE_BYTES exceeded")
        chk_idx = len(self.checkers)
        self.checkers.append(
            CheckerEntry(hash=checker_hash, code=code, n_instrs=n_instrs, sound_thm=sound_thm_idx)
        )
        self._checker_by_hash[checker_hash] = chk_idx
        self._chk_code_bytes += len(code)

        vm_out, _ = self._reflect_run(chk_idx, w_used, w_claim, w_cert, w_fuel)
        if vm_out.status != VM_ACCEPT:
            raise CoreError(
                ERR_VACUOUS,
                f"registration witness not accepted (status={vm_out.status}, trap={vm_out.trap}, pc={vm_out.pc})",
            )
        return checker_hash

    def _admit_chk_inner(self, blob: bytes) -> bytes:
        if len(blob) > MAX_CHK_BYTES:
            raise CoreError(ERR_LIMIT, "blob exceeds MAX_CHK_BYTES")
        r = _WireReader(blob)
        r.expect_header(MAGIC_CHK)
        checker_hash = r.read_bytes(128)
        fuel = r.read_u64()
        n_used = r.read_u32()
        if n_used > MAX_CHK_REFS:
            raise CoreError(ERR_LIMIT, "n_used exceeds MAX_CHK_REFS")
        used = [r.read_bytes(128) for _ in range(n_used)]
        _, pool_terms, _, _ = self._decode_record_stream(r, allow_ops=False)
        claim_idx = r.read_u32()
        if claim_idx >= len(pool_terms):
            raise CoreError(ERR_DECODE, "claim_idx out of bounds")
        claim_tm = pool_terms[claim_idx]
        cert_len = r.read_u32()
        cert = r.read_bytes(cert_len)
        r.expect_eof()

        chk_idx = self._checker_by_hash.get(checker_hash)
        if chk_idx is None:
            raise CoreError(ERR_UNKNOWN, "unknown checker_hash")

        vm_out, _ = self._reflect_run(chk_idx, used, claim_tm, cert, fuel)
        if vm_out.status != VM_ACCEPT:
            raise CoreError(
                ERR_REJECT,
                f"checker rejected claim (status={vm_out.status}, trap={vm_out.trap}, pc={vm_out.pc})",
            )

        # §3.4 Step 7: reflected theorems report ALLOWED_AXIOMS (0x07)
        _, digest = self._insert_thm(claim_tm, ALLOWED_AXIOMS)
        return digest

    def _append_ledger(self, kind: int, blob_digest: bytes, result_digest: bytes) -> bytes:
        rec = (
            _PACK_LEDGER_HDR(MAGIC_LEDGER, self.n_ledger, kind, 0, 0, 0)
            + blob_digest
            + result_digest
        )
        self.tip = hv2(TAG_LEDGER, self.tip + rec, self._hash_fn)
        self.n_ledger += 1
        return rec

    # ------------------------------------------------------------------
    # Public Transactional Entry Points (§5.3 C ABI Equivalents)
    # ------------------------------------------------------------------

    def admit_holb(self, blob: bytes) -> Tuple[bytes, bytes]:
        """Transactionally admit a `.holb` v2 blob. Returns (thm_digest, ledger_record_272)."""
        mark = self._mark()
        try:
            thm_digest = self._admit_holb_inner(blob)
            blob_digest = hv2(TAG_HOLB, blob, self._hash_fn)
            rec = self._append_ledger(LEDGER_KIND_HOLB, blob_digest, thm_digest)
            return thm_digest, rec
        except CoreError:
            self._rollback(mark)
            raise

    def register_checker(self, blob: bytes) -> Tuple[bytes, bytes]:
        """Transactionally register a `.reg` v2 checker blob. Returns (checker_hash, ledger_record_272)."""
        mark = self._mark()
        try:
            chk_hash = self._register_checker_inner(blob)
            blob_digest = hv2(TAG_REG, blob, self._hash_fn)
            rec = self._append_ledger(LEDGER_KIND_REG, blob_digest, chk_hash)
            return chk_hash, rec
        except CoreError:
            self._rollback(mark)
            raise

    def admit_chk(self, blob: bytes) -> Tuple[bytes, bytes]:
        """Transactionally admit a `.chk` v2 reflected proof blob. Returns (thm_digest, ledger_record_272)."""
        mark = self._mark()
        try:
            thm_digest = self._admit_chk_inner(blob)
            blob_digest = hv2(TAG_CHK, blob, self._hash_fn)
            rec = self._append_ledger(LEDGER_KIND_CHK, blob_digest, thm_digest)
            return thm_digest, rec
        except CoreError:
            self._rollback(mark)
            raise

    def replay_record(self, rec: bytes, blob: bytes) -> bytes:
        """
        Transactionally verify and apply one 272-byte ledger record + blob (§4.4).
        Returns the verified 128-byte result digest.
        """
        if len(rec) != LEDGER_RECORD_BYTES:
            raise CoreError(ERR_LEDGER, f"ledger record must be 272 bytes, got {len(rec)}")
        magic, entry_id, kind, r0, r1, r2 = _UNPACK_LEDGER_HDR(rec, 0)
        if magic != MAGIC_LEDGER or (r0 | r1 | r2) != 0:
            raise CoreError(ERR_LEDGER, "malformed ledger record header")
        if entry_id != self.n_ledger:
            raise CoreError(ERR_LEDGER, f"entry_id mismatch: expected {self.n_ledger}, got {entry_id}")
        if kind == LEDGER_KIND_HOLB:
            tag = TAG_HOLB
        elif kind == LEDGER_KIND_REG:
            tag = TAG_REG
        elif kind == LEDGER_KIND_CHK:
            tag = TAG_CHK
        else:
            raise CoreError(ERR_LEDGER, f"unknown ledger kind {kind}")

        blob_digest = rec[16:144]
        result_digest = rec[144:272]
        if hv2(tag, blob, self._hash_fn) != blob_digest:
            raise CoreError(ERR_LEDGER, "blob digest mismatch vs ledger record")

        mark = self._mark()
        try:
            if kind == LEDGER_KIND_HOLB:
                actual_result = self._admit_holb_inner(blob)
            elif kind == LEDGER_KIND_REG:
                actual_result = self._register_checker_inner(blob)
            else:
                actual_result = self._admit_chk_inner(blob)

            if actual_result != result_digest:
                raise CoreError(ERR_LEDGER, "result digest mismatch vs ledger record")

            self.tip = hv2(TAG_LEDGER, self.tip + rec, self._hash_fn)
            self.n_ledger += 1
            return actual_result
        except CoreError:
            self._rollback(mark)
            raise

    def has_thm(self, digest: bytes) -> bool:
        return len(digest) == 128 and digest in self._thm_by_digest

    def thm_canon(self, digest: bytes) -> Tuple[bytes, int]:
        thm_idx = self._thm_by_digest.get(digest)
        if thm_idx is None:
            raise CoreError(ERR_UNKNOWN, "theorem digest not found")
        te = self.thms[thm_idx]
        return self.canon_term_bytes(te.concl), te.axioms

    def tip_info(self) -> Tuple[bytes, int]:
        return self.tip, self.n_ledger


# ============================================================================
# §4.4 & §4.6 CAS Storage Layout & Genesis Replay
# ============================================================================

_KIND_TO_EXT = {
    LEDGER_KIND_HOLB: "holb",
    LEDGER_KIND_REG: "reg",
    LEDGER_KIND_CHK: "chk",
}

_KIND_TO_TAG = {
    LEDGER_KIND_HOLB: TAG_HOLB,
    LEDGER_KIND_REG: TAG_REG,
    LEDGER_KIND_CHK: TAG_CHK,
}

_KIND_TO_MAX_BYTES = {
    LEDGER_KIND_HOLB: MAX_HOLB_BYTES,
    LEDGER_KIND_REG: MAX_REG_BYTES,
    LEDGER_KIND_CHK: MAX_CHK_BYTES,
}


def cas_blob_path(cas_dir: str, kind: int, blob_digest: bytes) -> str:
    """Return `<cas>/v2/<sha512_hex[0:2]>/<sha512_hex[2:128]>.<holb|reg|chk>` (§4.4)."""
    if len(blob_digest) != 128:
        raise CoreError(ERR_DECODE, "blob_digest must be 128 bytes")
    ext = _KIND_TO_EXT.get(kind)
    if ext is None:
        raise CoreError(ERR_LEDGER, f"unknown ledger kind {kind}")
    sha512_hex = blob_digest[:64].hex()
    return os.path.join(cas_dir, "v2", sha512_hex[:2], f"{sha512_hex[2:]}.{ext}")


def cas_put_blob(
    cas_dir: str,
    kind: int,
    blob: bytes,
    hash_fn: Optional[HashFn] = None,
) -> bytes:
    """Write a blob to CAS with §4.6 #3 exact byte collision guard on existing path."""
    tag = _KIND_TO_TAG.get(kind)
    if tag is None:
        raise CoreError(ERR_LEDGER, f"unknown ledger kind {kind}")
    if len(blob) > _KIND_TO_MAX_BYTES[kind]:
        raise CoreError(ERR_LIMIT, "blob exceeds maximum allowed size")
    digest = hv2(tag, blob, hash_fn)
    path = cas_blob_path(cas_dir, kind, digest)
    if os.path.exists(path):
        with open(path, "rb") as f:
            existing = f.read(_KIND_TO_MAX_BYTES[kind] + 1)
        if len(existing) != len(blob) or existing != blob:
            raise CoreError(ERR_HASH_COLLISION, f"CAS put byte collision at {path}")
        return digest
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp_path = f"{path}.tmp.{os.getpid()}"
    with open(tmp_path, "wb") as f:
        f.write(blob)
    os.replace(tmp_path, path)
    return digest


def cas_get_blob(
    cas_dir: str,
    kind: int,
    expected_digest: bytes,
    hash_fn: Optional[HashFn] = None,
) -> bytes:
    """Read a blob from CAS and verify full 128-byte v2 digest (§4.4, §4.6 #3)."""
    tag = _KIND_TO_TAG.get(kind)
    if tag is None:
        raise CoreError(ERR_LEDGER, f"unknown ledger kind {kind}")
    path = cas_blob_path(cas_dir, kind, expected_digest)
    if not os.path.isfile(path):
        raise CoreError(ERR_UNKNOWN, f"missing CAS blob {path}")
    max_sz = _KIND_TO_MAX_BYTES[kind]
    with open(path, "rb") as f:
        data = f.read(max_sz + 1)
    if len(data) > max_sz:
        raise CoreError(ERR_LIMIT, f"CAS blob exceeds size limit: {path}")
    actual = hv2(tag, data, hash_fn)
    if actual != expected_digest:
        raise CoreError(ERR_HASH_COLLISION, f"CAS get v2 digest mismatch at {path}")
    return data


def replay_cas(
    cas_dir: str,
    pin_override: Optional[bytes] = None,
    hash_fn: Optional[HashFn] = None,
) -> HolState:
    """Replay `<cas_dir>/v2/ledger.bin` from genesis into a fresh HolState."""
    ledger_path = os.path.join(cas_dir, "v2", "ledger.bin")
    if not os.path.isfile(ledger_path):
        raise CoreError(ERR_LEDGER, f"missing ledger file: {ledger_path}")
    with open(ledger_path, "rb") as f:
        ledger_bytes = f.read()
    if len(ledger_bytes) % LEDGER_RECORD_BYTES != 0:
        raise CoreError(
            ERR_LEDGER,
            f"ledger.bin size {len(ledger_bytes)} is not a multiple of {LEDGER_RECORD_BYTES}",
        )
    st = HolState(pin_override=pin_override, hash_fn=hash_fn)
    n_recs = len(ledger_bytes) // LEDGER_RECORD_BYTES
    for i in range(n_recs):
        off = i * LEDGER_RECORD_BYTES
        rec = ledger_bytes[off : off + LEDGER_RECORD_BYTES]
        magic, entry_id, kind, r0, r1, r2 = _UNPACK_LEDGER_HDR(rec, 0)
        if magic != MAGIC_LEDGER or (r0 | r1 | r2) != 0 or entry_id != i:
            raise CoreError(ERR_LEDGER, f"invalid ledger header at record {i}")
        blob_digest = rec[16:144]
        blob = cas_get_blob(cas_dir, kind, blob_digest, hash_fn=hash_fn)
        st.replay_record(rec, blob)
    return st


# ============================================================================
# §5.3 CLI (`replay --cas <dir>` and `has-thm --cas <dir> <256hex>`)
# ============================================================================


def _parse_hex256(s: str, label: str) -> bytes:
    if not HEX256_RE.fullmatch(s):
        raise ValueError(f"{label} must be exactly 256 lowercase hex characters")
    return bytes.fromhex(s)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="holw_cleanroom.py",
        description="Stage 4 PR-52 Clean-Room Layer-0 HOL-W + ChkISA Kernel",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_replay = sub.add_parser("replay", help="Replay CAS v2 ledger from genesis")
    p_replay.add_argument("--cas", required=True, help="Path to CAS directory")
    p_replay.add_argument(
        "--pin-override",
        default=None,
        help="Optional 256-hex defgraph pin override (testing only before final lock)",
    )

    p_has = sub.add_parser("has-thm", help="Check whether a theorem digest is admitted")
    p_has.add_argument("--cas", required=True, help="Path to CAS directory")
    p_has.add_argument("digest", help="256 lowercase hex theorem digest")
    p_has.add_argument(
        "--pin-override",
        default=None,
        help="Optional 256-hex defgraph pin override (testing only before final lock)",
    )

    try:
        args = parser.parse_args(argv)
    except SystemExit as e:
        return int(e.code) if isinstance(e.code, int) else 2

    pin_override: Optional[bytes] = None
    if args.pin_override is not None:
        try:
            pin_override = _parse_hex256(args.pin_override, "--pin-override")
        except ValueError as e:
            print(f"error: {e}", file=sys.stderr)
            return 2

    if args.cmd == "replay":
        try:
            st = replay_cas(args.cas, pin_override=pin_override)
        except (CoreError, OSError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 1
        tip, entries = st.tip_info()
        print(f"tip {tip.hex()} entries {entries}")
        return 0

    if args.cmd == "has-thm":
        try:
            target = _parse_hex256(args.digest, "digest")
        except ValueError as e:
            print(f"error: {e}", file=sys.stderr)
            return 2
        try:
            st = replay_cas(args.cas, pin_override=pin_override)
        except (CoreError, OSError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 2
        return 0 if st.has_thm(target) else 1

    return 2


if __name__ == "__main__":
    sys.exit(main())
