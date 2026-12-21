"""Table-driven DetWasm Engine 1 driven directly by specs/targets/wasm/*.hol.

Loads decode.hol, validate.hol, and exec_wasm_op.hol via strict .hol v2 parsing
(with v2:sha512+sha3_512 pin verification and HOL-W closure/binder/type checks),
then drives binary decoding, static validation (including the strict DetWasm
determinism gate), and opcode execution strictly from the parsed S-expression AST.

Any semantic or structural mutation in decode.hol, validate.hol, or exec_wasm_op.hol
immediately changes Engine 1's behavior.
"""

from __future__ import annotations

import os
import struct
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple, Union

import hol_v2 as H

# ---------------------------------------------------------------------------
# Exceptions (DecodeError, ValidationError, TrapError)
# ---------------------------------------------------------------------------

class DecodeError(Exception):
    """Wasm binary decode / malformed module error."""


class ValidationError(Exception):
    """Wasm static validation or DetWasm determinism-gate error."""


class TrapError(Exception):
    """Deterministic W3C Wasm runtime trap."""

    def __init__(self, trap_class: str, message: str = "") -> None:
        super().__init__(f"{trap_class}: {message}" if message else trap_class)
        self.trap_class = trap_class
        self.message = message


# ---------------------------------------------------------------------------
# Parsed .hol table records
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LebRule:
    max_bytes: int
    bit_width: int
    signed: bool
    final_mask_or_signbit: int


@dataclass(frozen=True)
class DecodeEntry:
    prefix: int
    wire_code: int
    op_id: int
    imm_kind: int
    imm_param: int


@dataclass(frozen=True)
class ValidateEntry:
    op_id: int
    pop_types: Tuple[int, ...]
    push_types: Tuple[int, ...]
    req_mask: int
    ctrl_rule: int


@dataclass(frozen=True)
class ExecEntry:
    op_id: int
    lift_id: int
    math_id: int
    mw: int
    trap_mask: int
    sem_tag: int


# Trap bit constants matching exec_wasm_op.hol
T_UNREACHABLE = 1 << 0
T_DIV_ZERO = 1 << 1
T_INT_OVERFLOW = 1 << 2
T_OOB_MEM = 1 << 3
T_OUT_OF_FUEL = 1 << 4
T_INDIRECT_MISMATCH = 1 << 5
T_BAD_BRANCH = 1 << 6
T_CALL_DEPTH = 1 << 7
T_UNDEF_ELEM = 1 << 8

# Trap ext_id -> canonical trap class name
TRAP_EXT_NAMES: Dict[int, str] = {
    0x30170010: "Unreachable",
    0x30170011: "DivByZero",
    0x30170012: "IntOverflow",
    0x30170013: "OobMemory",
    0x30170014: "OutOfFuel",
    0x30170015: "IndirectCallMismatch",
    0x30170016: "BadBranch",
    0x30170017: "CallStackExhausted",
    0x30170018: "UndefTableElem",
}

# Req flag bits matching validate.hol
REQ_MEM = 1 << 0
REQ_TABLE = 1 << 1
REQ_LOCAL = 1 << 2
REQ_GLOBAL = 1 << 3
REQ_GLOBAL_MUT = 1 << 4
REQ_FUNC = 1 << 5
REQ_TYPE = 1 << 6
REQ_LABEL = 1 << 7
REQ_ALIGN = 1 << 8
REQ_LANE = 1 << 9
REQ_SHUFFLE = 1 << 10

# Immediate kinds (decoded from decode.hol 0x30190010..0x3019001d)
IMM_NONE = 0
IMM_BLOCKTYPE = 1
IMM_U32 = 2
IMM_S32 = 3
IMM_S64 = 4
IMM_MEMARG = 5
IMM_BR_TABLE = 6
IMM_CALL_INDIRECT = 7
IMM_V128_CONST = 8
IMM_LANEIDX = 9
IMM_SHUFFLE16 = 10
IMM_VALTYPE_VEC = 11
IMM_ZERO_BYTE = 12
IMM_TWO_ZERO_BYTES = 13

# Control validation rule tags (decoded from validate.hol 0x30191030..0x30191044)
CTRL_SIMPLE = 0
CTRL_UNREACHABLE = 1
CTRL_BLOCK = 2
CTRL_LOOP = 3
CTRL_IF = 4
CTRL_ELSE = 5
CTRL_END = 6
CTRL_BR = 7
CTRL_BR_IF = 8
CTRL_BR_TABLE = 9
CTRL_RETURN = 10
CTRL_CALL = 11
CTRL_CALL_INDIRECT = 12
CTRL_DROP = 13
CTRL_SELECT = 14
CTRL_SELECT_TYPED = 15
CTRL_LOCAL_GET = 16
CTRL_LOCAL_SET = 17
CTRL_LOCAL_TEE = 18
CTRL_GLOBAL_GET = 19
CTRL_GLOBAL_SET = 20

# Determinism gate categories (from validate.hol 0x30191012)
GATE_FLOAT_VALTYPE = 1
GATE_REF_GC_VALTYPE = 2
GATE_IMPORT_SECTION = 3
GATE_EXN_SECTION = 4
GATE_FLOAT_SCALAR_OP = 5
GATE_FLOAT_SIMD_OP = 6
GATE_RELAXED_SIMD_OP = 7
GATE_THREADS_ATOMICS = 8
GATE_EXCEPTIONS_OP = 9
GATE_GC_OP = 10
GATE_REF_TYPES_OP = 11
GATE_SHARED_MEM_LIMITS = 12

# Value type bytes
VT_I32 = 0x7F
VT_I64 = 0x7E
VT_V128 = 0x7B
VT_UNKNOWN = -1  # polymorphic stack bottom after unreachable/br/return


# ---------------------------------------------------------------------------
# HolWasmSpec: parsed live tables from decode.hol, validate.hol, exec_wasm_op.hol
# ---------------------------------------------------------------------------

def _resolve_const(tm: H.HolTerm, defs: Dict[int, H.HolTerm]) -> H.HolTerm:
    while isinstance(tm, H.TmConst) and tm.ext_id in defs:
        tm = defs[tm.ext_id]
    return tm


@dataclass
class HolWasmSpec:
    magic_version: bytes
    section_order: Dict[int, Tuple[bool, int]]  # sec_id -> (allowed, rank)
    leb_u32: LebRule
    leb_s32: LebRule
    leb_s33: LebRule
    leb_s64: LebRule
    prefix_bulk: int
    prefix_simd: int
    prefix_threads: int
    prefix_gc: int
    decode_table: Dict[Tuple[int, int], DecodeEntry]
    op_by_id: Dict[int, DecodeEntry]

    allowed_valtypes: Tuple[int, ...]
    forbidden_valtypes: Tuple[int, ...]
    determinism_gate: Tuple[Tuple[int, int, int, int], ...]  # (cat, pfx, lo, hi)
    module_limits: Dict[int, int]
    validate_table: Dict[int, ValidateEntry]

    trap_table: Dict[int, str]
    shift_masks: Dict[int, int]
    mem_config: Dict[int, int]
    exec_table: Dict[int, ExecEntry]

    pins: Dict[str, str]
    form_counts: Dict[str, int]

    @classmethod
    def load(cls, wasm_dir: str, *, verify_pin: bool = True) -> "HolWasmSpec":
        dec_src = open(os.path.join(wasm_dir, "decode.hol"), "r", encoding="utf-8").read()
        val_src = open(os.path.join(wasm_dir, "validate.hol"), "r", encoding="utf-8").read()
        exe_src = open(os.path.join(wasm_dir, "exec_wasm_op.hol"), "r", encoding="utf-8").read()
        return cls.from_sources(dec_src, val_src, exe_src, verify_pin=verify_pin)

    @classmethod
    def from_sources(
        cls,
        dec_src: str,
        val_src: str,
        exe_src: str,
        *,
        verify_pin: bool = True,
    ) -> "HolWasmSpec":
        dec_hf = H.parse_hol_v2(dec_src, verify_pin=verify_pin)
        val_hf = H.parse_hol_v2(val_src, verify_pin=verify_pin)
        exe_hf = H.parse_hol_v2(exe_src, verify_pin=verify_pin)

        # Verify strictly conservative DefConst only, disjoint 0x3019 sub-blocks, zero axioms
        defs: Dict[int, H.HolTerm] = {}
        for label, hf, lo, hi in [
            ("decode.hol", dec_hf, 0x30190000, 0x30190FFF),
            ("validate.hol", val_hf, 0x30191000, 0x30191FFF),
            ("exec_wasm_op.hol", exe_hf, 0x30192000, 0x30192FFF),
        ]:
            for form in hf.forms:
                if not isinstance(form, H.DefForm):
                    raise H.HolV2Error(f"{label}: expected strictly DefForm, got {form!r}")
                if not (lo <= form.ext_id <= hi):
                    raise H.HolV2Error(f"{label}: ext_id {form.ext_id:#x} outside [{lo:#x}, {hi:#x}]")
                if form.ext_id in defs:
                    raise H.HolV2Error(f"{label}: duplicate ext_id {form.ext_id:#x}")
                defs[form.ext_id] = form.rhs

        # Verify local conservative NAT_OF_U16 helper matches canonical prov_holw_v2.rs definition
        expected_u16 = H.mk_nat_of_u16_rhs()
        for uid in (0x3019000F, 0x3019100F, 0x3019200F):
            if defs.get(uid) != expected_u16:
                raise H.HolV2Error(f"missing or mutated canonical NAT_OF_U16 def at {uid:#x}")

        # --- Extract decode.hol ---
        magic = H.decode_bytes(defs[0x30190000])

        sec_order: Dict[int, Tuple[bool, int]] = {}
        for item in H.decode_list(defs[0x30190001]):
            head, args = H.unfold_app(item)
            if not (isinstance(head, H.TmConst) and head.ext_id == 0x30190021 and len(args) == 3):
                raise H.HolV2Error("malformed SEC_ROW in decode.hol")
            sid = H.decode_byte(args[0])
            allowed = H.decode_bool(args[1])
            rank = H.decode_byte(args[2])
            sec_order[sid] = (allowed, rank)

        def _dec_leb(ext_id: int) -> LebRule:
            head, args = H.unfold_app(defs[ext_id])
            if not (isinstance(head, H.TmConst) and head.ext_id == 0x30190022 and len(args) == 4):
                raise H.HolV2Error(f"malformed LEB_RULE at {ext_id:#x}")
            return LebRule(
                H.decode_byte(args[0]),
                H.decode_byte(args[1]),
                H.decode_bool(args[2]),
                H.decode_byte(args[3]),
            )

        leb_u32 = _dec_leb(0x30190002)
        leb_s32 = _dec_leb(0x30190003)
        leb_s33 = _dec_leb(0x30190004)
        leb_s64 = _dec_leb(0x30190005)
        prefix_bulk = H.decode_byte(defs[0x30190006])
        prefix_simd = H.decode_byte(defs[0x30190007])
        prefix_threads = H.decode_byte(defs[0x30190008])
        prefix_gc = H.decode_byte(defs[0x30190009])

        decode_table: Dict[Tuple[int, int], DecodeEntry] = {}
        op_by_id: Dict[int, DecodeEntry] = {}
        for row_ref in H.decode_list(defs[0x30190FFF]):
            row = _resolve_const(row_ref, defs)
            head, args = H.unfold_app(row)
            if not (isinstance(head, H.TmConst) and head.ext_id == 0x30190020 and len(args) == 5):
                raise H.HolV2Error("malformed DEC_ROW in decode.hol")
            pfx = H.decode_byte(args[0])
            code = H.decode_u16(args[1])
            op_id = H.decode_u16(args[2])
            imm_kind = H.decode_nib(_resolve_const(args[3], defs))
            imm_param = H.decode_byte(args[4])
            ent = DecodeEntry(pfx, code, op_id, imm_kind, imm_param)
            if (pfx, code) in decode_table:
                raise H.HolV2Error(f"duplicate decode wire entry ({pfx:#x}, {code:#x})")
            decode_table[(pfx, code)] = ent
            op_by_id[op_id] = ent

        # --- Extract validate.hol ---
        allowed_vts = tuple(H.decode_byte(_resolve_const(x, defs)) for x in H.decode_list(defs[0x30191010]))
        forbidden_vts = tuple(H.decode_byte(_resolve_const(x, defs)) for x in H.decode_list(defs[0x30191011]))

        gate_list: List[Tuple[int, int, int, int]] = []
        for g in H.decode_list(defs[0x30191012]):
            head, args = H.unfold_app(g)
            if not (isinstance(head, H.TmConst) and head.ext_id == 0x30191021 and len(args) == 4):
                raise H.HolV2Error("malformed GATE_ROW in validate.hol")
            gate_list.append((
                H.decode_byte(args[0]),
                H.decode_byte(args[1]),
                H.decode_u16(args[2]),
                H.decode_u16(args[3]),
            ))

        mod_limits: Dict[int, int] = {}
        for item in H.decode_list(defs[0x30191013]):
            k_t, v_t = H.decode_pair(item)
            mod_limits[H.decode_byte(k_t)] = H.decode_u16(v_t)

        validate_table: Dict[int, ValidateEntry] = {}
        for row_ref in H.decode_list(defs[0x30191FFF]):
            row = _resolve_const(row_ref, defs)
            head, args = H.unfold_app(row)
            if not (isinstance(head, H.TmConst) and head.ext_id == 0x30191020 and len(args) == 5):
                raise H.HolV2Error("malformed VAL_ROW in validate.hol")
            op_id = H.decode_u16(args[0])
            pops = tuple(H.decode_byte(_resolve_const(x, defs)) for x in H.decode_list(args[1]))
            pushes = tuple(H.decode_byte(_resolve_const(x, defs)) for x in H.decode_list(args[2]))
            req_mask = H.decode_u16(args[3])
            ctrl_rule = H.decode_byte(_resolve_const(args[4], defs))
            validate_table[op_id] = ValidateEntry(op_id, pops, pushes, req_mask, ctrl_rule)

        # --- Extract exec_wasm_op.hol ---
        trap_table: Dict[int, str] = {}
        for item in H.decode_list(defs[0x30192000]):
            bit_t, trap_t = H.decode_pair(item)
            bit_idx = H.decode_byte(bit_t)
            if not isinstance(trap_t, H.TmConst) or trap_t.ext_id not in TRAP_EXT_NAMES:
                raise H.HolV2Error(f"unknown Trap constant in exec_wasm_op.hol: {trap_t!r}")
            trap_table[bit_idx] = TRAP_EXT_NAMES[trap_t.ext_id]

        shift_masks: Dict[int, int] = {}
        for item in H.decode_list(defs[0x30192001]):
            k_t, m_t = H.decode_pair(item)
            shift_masks[H.decode_byte(k_t)] = H.decode_byte(m_t)

        mem_config: Dict[int, int] = {}
        for item in H.decode_list(defs[0x30192002]):
            k_t, v_t = H.decode_pair(item)
            mem_config[H.decode_byte(k_t)] = H.decode_u16(v_t)

        exec_table: Dict[int, ExecEntry] = {}
        for row_ref in H.decode_list(defs[0x30192FFF]):
            row = _resolve_const(row_ref, defs)
            head, args = H.unfold_app(row)
            if not (isinstance(head, H.TmConst) and head.ext_id == 0x30192020 and len(args) == 5):
                raise H.HolV2Error("malformed EXEC_ROW in exec_wasm_op.hol")
            op_id = H.decode_u16(args[0])
            lifted = args[1]
            if not (
                isinstance(lifted, H.TmApp)
                and isinstance(lifted.fn, H.TmConst)
                and isinstance(lifted.arg, H.TmConst)
            ):
                raise H.HolV2Error(f"malformed lifted math op for op_id={op_id:#x}")
            lift_id = lifted.fn.ext_id
            math_id = lifted.arg.ext_id
            mw = H.decode_byte(args[2])
            trap_mask = H.decode_u16(args[3])
            sem_tag = H.decode_nib(args[4])
            exec_table[op_id] = ExecEntry(op_id, lift_id, math_id, mw, trap_mask, sem_tag)

        # Cross-table 1-to-1 bijection check
        dec_ids = set(op_by_id.keys())
        val_ids = set(validate_table.keys())
        exe_ids = set(exec_table.keys())
        if dec_ids != val_ids or dec_ids != exe_ids:
            raise H.HolV2Error(
                f"opcode bijection mismatch: decode={len(dec_ids)}, validate={len(val_ids)}, exec={len(exe_ids)}"
            )

        return cls(
            magic_version=magic,
            section_order=sec_order,
            leb_u32=leb_u32,
            leb_s32=leb_s32,
            leb_s33=leb_s33,
            leb_s64=leb_s64,
            prefix_bulk=prefix_bulk,
            prefix_simd=prefix_simd,
            prefix_threads=prefix_threads,
            prefix_gc=prefix_gc,
            decode_table=decode_table,
            op_by_id=op_by_id,
            allowed_valtypes=allowed_vts,
            forbidden_valtypes=forbidden_vts,
            determinism_gate=tuple(gate_list),
            module_limits=mod_limits,
            validate_table=validate_table,
            trap_table=trap_table,
            shift_masks=shift_masks,
            mem_config=mem_config,
            exec_table=exec_table,
            pins={
                "decode.hol": dec_hf.pin,
                "validate.hol": val_hf.pin,
                "exec_wasm_op.hol": exe_hf.pin,
            },
            form_counts={
                "decode.hol": len(dec_hf.forms),
                "validate.hol": len(val_hf.forms),
                "exec_wasm_op.hol": len(exe_hf.forms),
            },
        )

    def check_gate_op(self, prefix: int, code: int) -> Optional[int]:
        for cat, pfx, lo, hi in self.determinism_gate:
            if cat in (
                GATE_FLOAT_SCALAR_OP,
                GATE_FLOAT_SIMD_OP,
                GATE_RELAXED_SIMD_OP,
                GATE_THREADS_ATOMICS,
                GATE_EXCEPTIONS_OP,
                GATE_GC_OP,
                GATE_REF_TYPES_OP,
            ):
                if pfx == prefix and lo <= code <= hi:
                    return cat
        return None


# ---------------------------------------------------------------------------
# Decoded module AST
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FuncType:
    params: Tuple[int, ...]
    results: Tuple[int, ...]


@dataclass
class Instr:
    op_id: int
    imm: object = None
    # Patched control-flow targets (pc indices inside function body)
    else_pc: int = -1
    end_pc: int = -1
    block_params: Tuple[int, ...] = ()
    block_results: Tuple[int, ...] = ()


@dataclass
class GlobalDef:
    valtype: int
    mutable: bool
    init_ops: List[Instr]


@dataclass
class ElemSeg:
    offset_ops: List[Instr]
    func_indices: List[int]


@dataclass
class DataSeg:
    passive: bool
    offset_ops: List[Instr]
    data: bytes


@dataclass
class FuncBody:
    type_idx: int
    local_types: Tuple[int, ...]  # excluding params
    ops: List[Instr]


@dataclass
class WasmModule:
    types: List[FuncType] = field(default_factory=list)
    func_type_idxs: List[int] = field(default_factory=list)
    has_table: bool = False
    table_min: int = 0
    table_max: Optional[int] = None
    has_memory: bool = False
    mem_min: int = 0
    mem_max: Optional[int] = None
    globals: List[GlobalDef] = field(default_factory=list)
    exports: Dict[str, Tuple[int, int]] = field(default_factory=dict)  # name -> (kind, idx)
    start_func: Optional[int] = None
    elems: List[ElemSeg] = field(default_factory=list)
    data_count: Optional[int] = None
    funcs: List[FuncBody] = field(default_factory=list)
    data_segs: List[DataSeg] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Binary reader driven by decode.hol rules
# ---------------------------------------------------------------------------

class Reader:
    def __init__(self, data: bytes, spec: HolWasmSpec) -> None:
        self.data = data
        self.pos = 0
        self.end = len(data)
        self.spec = spec

    def eof(self) -> bool:
        return self.pos >= self.end

    def remaining(self) -> int:
        return self.end - self.pos

    def read_u8(self) -> int:
        if self.pos >= self.end:
            raise DecodeError("unexpected EOF")
        b = self.data[self.pos]
        self.pos += 1
        return b

    def read_bytes(self, n: int) -> bytes:
        if self.pos + n > self.end:
            raise DecodeError("unexpected EOF reading bytes")
        out = self.data[self.pos : self.pos + n]
        self.pos += n
        return out

    def read_leb(self, rule: LebRule) -> int:
        res = 0
        shift = 0
        for idx in range(rule.max_bytes):
            b = self.read_u8()
            if idx == rule.max_bytes - 1:
                if b & 0x80:
                    raise DecodeError("LEB128 integer representation too long")
                if not rule.signed:
                    if b > rule.final_mask_or_signbit:
                        raise DecodeError("unsigned LEB128 integer too large")
                else:
                    sign_bit = rule.final_mask_or_signbit
                    unused_mask = 0x7F & ~((sign_bit << 1) - 1)
                    is_neg = (b & sign_bit) != 0
                    upper = b & unused_mask
                    if (not is_neg and upper != 0) or (is_neg and upper != unused_mask):
                        raise DecodeError("signed LEB128 integer too large")
            res |= (b & 0x7F) << shift
            shift += 7
            if (b & 0x80) == 0:
                if rule.signed and shift < rule.bit_width and (b & 0x40):
                    res |= -(1 << shift)
                elif rule.signed and (res & (1 << (rule.bit_width - 1))):
                    res -= 1 << rule.bit_width
                return res
        raise DecodeError("LEB128 integer representation too long")

    def read_u32(self) -> int:
        return self.read_leb(self.spec.leb_u32)

    def read_s32(self) -> int:
        return self.read_leb(self.spec.leb_s32)

    def read_s33(self) -> int:
        return self.read_leb(self.spec.leb_s33)

    def read_s64(self) -> int:
        return self.read_leb(self.spec.leb_s64)

    def read_name(self) -> str:
        n = self.read_u32()
        raw = self.read_bytes(n)
        try:
            return raw.decode("utf-8")
        except UnicodeDecodeError as e:
            raise DecodeError("malformed UTF-8 encoding") from e

    def read_valtype(self) -> int:
        b = self.read_u8()
        if b in self.spec.allowed_valtypes:
            return b
        if b in self.spec.forbidden_valtypes:
            raise ValidationError(f"forbidden non-DetWasm valtype 0x{b:02x}")
        raise DecodeError(f"unknown value type 0x{b:02x}")

    def read_limits(self, *, is_memory: bool) -> Tuple[int, Optional[int]]:
        flag = self.read_u8()
        if flag == 0x00:
            lo = self.read_u32()
            return lo, None
        if flag == 0x01:
            lo = self.read_u32()
            hi = self.read_u32()
            return lo, hi
        for cat, _pfx, lo, hi in self.spec.determinism_gate:
            if cat == GATE_SHARED_MEM_LIMITS and lo <= flag <= hi:
                raise ValidationError("forbidden threads/shared memory limits flag")
        if flag in (0x04, 0x05) and is_memory:
            if self.spec.module_limits.get(8, 0) == 0:
                raise ValidationError("forbidden memory64 limits flag")
        raise DecodeError(f"malformed limits flag 0x{flag:02x}")


def _decode_expr(
    r: Reader,
    spec: HolWasmSpec,
    *,
    single_expr: bool = False,
) -> List[Instr]:
    """Decode instruction stream until matching function/expr end (0x0b)."""
    ops: List[Instr] = []
    depth = 1
    while depth > 0:
        b = r.read_u8()
        if b in (spec.prefix_bulk, spec.prefix_simd):
            prefix = b
            code = r.read_u32()
        elif b == spec.prefix_threads:
            raise ValidationError("forbidden threads/atomics prefix 0xfe")
        elif b == spec.prefix_gc:
            raise ValidationError("forbidden GC prefix 0xfb")
        else:
            prefix = 0x00
            code = b

        gate_cat = spec.check_gate_op(prefix, code)
        if gate_cat is not None:
            raise ValidationError(f"DetWasm determinism gate (cat={gate_cat}) rejected op {prefix:#04x}:{code:#x}")

        entry = spec.decode_table.get((prefix, code))
        if entry is None:
            raise DecodeError(f"unsupported/illegal opcode {prefix:#04x}:{code:#x}")

        imm: object = None
        ik = entry.imm_kind
        if ik == IMM_NONE:
            imm = None
        elif ik == IMM_BLOCKTYPE:
            peek = r.read_u8()
            if peek == 0x40:
                imm = ("empty", None)
            elif peek in spec.allowed_valtypes:
                imm = ("val", peek)
            elif peek in spec.forbidden_valtypes:
                raise ValidationError(f"forbidden non-DetWasm blocktype 0x{peek:02x}")
            else:
                r.pos -= 1
                idx = r.read_s33()
                if idx < 0:
                    raise DecodeError(f"invalid negative blocktype {idx}")
                imm = ("typeidx", idx)
        elif ik == IMM_U32:
            imm = r.read_u32()
        elif ik == IMM_S32:
            imm = r.read_s32() & 0xFFFFFFFF
        elif ik == IMM_S64:
            imm = r.read_s64() & 0xFFFFFFFFFFFFFFFF
        elif ik == IMM_MEMARG:
            align = r.read_u32()
            # Reject multi-memory flag bit (bit 6 = 0x40) in align field
            if align >= 64:
                raise ValidationError("multi-memory memarg flag forbidden in DetWasm")
            offset = r.read_u32()
            imm = (align, offset)
        elif ik == IMM_BR_TABLE:
            cnt = r.read_u32()
            if cnt > r.remaining():
                raise DecodeError("br_table count exceeds remaining bytes")
            targets = tuple(r.read_u32() for _ in range(cnt))
            default = r.read_u32()
            imm = (targets, default)
        elif ik == IMM_CALL_INDIRECT:
            type_idx = r.read_u32()
            table_idx = r.read_u32()
            imm = (type_idx, table_idx)
        elif ik == IMM_V128_CONST:
            imm = r.read_bytes(16)
        elif ik == IMM_LANEIDX:
            imm = r.read_u8()
        elif ik == IMM_SHUFFLE16:
            imm = r.read_bytes(16)
        elif ik == IMM_VALTYPE_VEC:
            cnt = r.read_u32()
            if cnt > r.remaining():
                raise DecodeError("select valtype vec exceeds remaining bytes")
            imm = tuple(r.read_valtype() for _ in range(cnt))
        elif ik == IMM_ZERO_BYTE:
            z = r.read_u8()
            if z != 0x00:
                raise DecodeError(f"expected zero byte immediate, got 0x{z:02x}")
            imm = 0
        elif ik == IMM_TWO_ZERO_BYTES:
            z1 = r.read_u8()
            z2 = r.read_u8()
            if z1 != 0x00 or z2 != 0x00:
                raise DecodeError(f"expected two zero bytes, got 0x{z1:02x} 0x{z2:02x}")
            imm = (0, 0)
        else:
            raise DecodeError(f"unknown imm_kind {ik}")

        # Track nesting depth using decoded op_id (block=2, loop=3, if=4, end=0xb)
        if entry.op_id in (0x02, 0x03, 0x04):
            depth += 1
        elif entry.op_id == 0x0B:
            depth -= 1

        ops.append(Instr(entry.op_id, imm))
        if single_expr and depth == 0:
            break
    return ops


def decode_module(data: bytes, spec: HolWasmSpec) -> WasmModule:
    """Decode a Wasm binary strictly using decode.hol."""
    if len(data) < len(spec.magic_version) or data[: len(spec.magic_version)] != spec.magic_version:
        raise DecodeError("bad Wasm magic header or version")

    r = Reader(data[len(spec.magic_version) :], spec)
    mod = WasmModule()
    last_rank = 0

    while not r.eof():
        sec_id = r.read_u8()
        sec_len = r.read_u32()
        payload = r.read_bytes(sec_len)

        sec_info = spec.section_order.get(sec_id)
        if sec_info is None:
            raise DecodeError(f"malformed section id {sec_id}")
        allowed, rank = sec_info
        if not allowed:
            raise ValidationError(f"section {sec_id} is forbidden by DetWasm decode.hol")
        if rank > 0:
            if rank <= last_rank:
                raise DecodeError(f"unexpected/out-of-order section {sec_id}")
            last_rank = rank

        sr = Reader(payload, spec)
        if sec_id == 0:  # Custom
            _ = sr.read_name()
            continue
        elif sec_id == 1:  # Type
            cnt = sr.read_u32()
            for _ in range(cnt):
                tag = sr.read_u8()
                if tag != 0x60:
                    if 0x5E <= tag <= 0x6E:
                        raise ValidationError(f"forbidden GC type tag 0x{tag:02x}")
                    raise DecodeError(f"expected functype tag 0x60, got 0x{tag:02x}")
                pn = sr.read_u32()
                params = tuple(sr.read_valtype() for _ in range(pn))
                rn = sr.read_u32()
                results = tuple(sr.read_valtype() for _ in range(rn))
                mod.types.append(FuncType(params, results))
        elif sec_id == 3:  # Function
            cnt = sr.read_u32()
            for _ in range(cnt):
                mod.func_type_idxs.append(sr.read_u32())
        elif sec_id == 4:  # Table
            cnt = sr.read_u32()
            if cnt > spec.module_limits.get(2, 1):
                raise ValidationError(f"multiple tables ({cnt}) forbidden")
            if cnt == 1:
                et = sr.read_u8()
                if et != 0x70:
                    raise ValidationError(f"DetWasm table elemtype must be funcref (0x70), got 0x{et:02x}")
                lo, hi = sr.read_limits(is_memory=False)
                mod.has_table = True
                mod.table_min = lo
                mod.table_max = hi
        elif sec_id == 5:  # Memory
            cnt = sr.read_u32()
            if cnt > spec.module_limits.get(1, 1):
                raise ValidationError(f"multiple memories ({cnt}) forbidden")
            if cnt == 1:
                lo, hi = sr.read_limits(is_memory=True)
                mod.has_memory = True
                mod.mem_min = lo
                mod.mem_max = hi
        elif sec_id == 6:  # Global
            cnt = sr.read_u32()
            for _ in range(cnt):
                vt = sr.read_valtype()
                mut_b = sr.read_u8()
                if mut_b not in (0x00, 0x01):
                    raise DecodeError(f"malformed mutability byte 0x{mut_b:02x}")
                init_ops = _decode_expr(sr, spec, single_expr=True)
                mod.globals.append(GlobalDef(vt, mut_b == 0x01, init_ops))
        elif sec_id == 7:  # Export
            cnt = sr.read_u32()
            for _ in range(cnt):
                name = sr.read_name()
                kind = sr.read_u8()
                if kind not in (0, 1, 2, 3):
                    raise DecodeError(f"invalid export kind {kind}")
                idx = sr.read_u32()
                if name in mod.exports:
                    raise ValidationError(f"duplicate export name {name!r}")
                mod.exports[name] = (kind, idx)
        elif sec_id == 8:  # Start
            mod.start_func = sr.read_u32()
        elif sec_id == 9:  # Element
            cnt = sr.read_u32()
            for _ in range(cnt):
                flags = sr.read_u32()
                if flags != 0:
                    raise ValidationError(f"unsupported element segment flags {flags}")
                off_ops = _decode_expr(sr, spec, single_expr=True)
                n_f = sr.read_u32()
                fidxs = [sr.read_u32() for _ in range(n_f)]
                mod.elems.append(ElemSeg(off_ops, fidxs))
        elif sec_id == 12:  # DataCount
            mod.data_count = sr.read_u32()
        elif sec_id == 10:  # Code
            cnt = sr.read_u32()
            if cnt != len(mod.func_type_idxs):
                raise DecodeError("function and code section have inconsistent lengths")
            for i in range(cnt):
                body_len = sr.read_u32()
                body_bytes = sr.read_bytes(body_len)
                br = Reader(body_bytes, spec)
                n_decl = br.read_u32()
                locals_list: List[int] = []
                max_locals = spec.module_limits.get(6, 65535)
                for _ in range(n_decl):
                    rep = br.read_u32()
                    vt = br.read_valtype()
                    if len(locals_list) + rep > max_locals:
                        raise DecodeError("too many locals")
                    locals_list.extend([vt] * rep)
                ops = _decode_expr(br, spec)
                if not br.eof():
                    raise DecodeError("trailing bytes in function body")
                mod.funcs.append(FuncBody(mod.func_type_idxs[i], tuple(locals_list), ops))
        elif sec_id == 11:  # Data
            cnt = sr.read_u32()
            for _ in range(cnt):
                mode = sr.read_u32()
                if mode == 0:
                    off_ops = _decode_expr(sr, spec, single_expr=True)
                    dlen = sr.read_u32()
                    raw = sr.read_bytes(dlen)
                    mod.data_segs.append(DataSeg(False, off_ops, raw))
                elif mode == 1:
                    dlen = sr.read_u32()
                    raw = sr.read_bytes(dlen)
                    mod.data_segs.append(DataSeg(True, [], raw))
                elif mode == 2:
                    mem_idx = sr.read_u32()
                    if mem_idx != 0:
                        raise ValidationError("unknown memory index in data segment")
                    off_ops = _decode_expr(sr, spec, single_expr=True)
                    dlen = sr.read_u32()
                    raw = sr.read_bytes(dlen)
                    mod.data_segs.append(DataSeg(False, off_ops, raw))
                else:
                    raise DecodeError(f"invalid data segment mode {mode}")
        if not sr.eof():
            raise DecodeError(f"section {sec_id} size mismatch (trailing bytes)")

    if len(mod.funcs) != len(mod.func_type_idxs):
        raise DecodeError("function and code section have inconsistent lengths")
    if mod.data_count is not None and mod.data_count != len(mod.data_segs):
        raise DecodeError("data count and data section have inconsistent lengths")
    return mod


# ---------------------------------------------------------------------------
# Static validator driven strictly by validate.hol (W3C Appendix A algorithm)
# ---------------------------------------------------------------------------

def _validate_const_expr(
    ops: List[Instr],
    expected_vt: int,
    globals_before: Sequence[GlobalDef],
) -> None:
    if not ops or ops[-1].op_id != 0x0B:
        raise ValidationError("constant expression missing end")
    body = ops[:-1]
    stack: List[int] = []
    for ins in body:
        oid = ins.op_id
        if oid == 0x41:  # i32.const
            stack.append(VT_I32)
        elif oid == 0x42:  # i64.const
            stack.append(VT_I64)
        elif oid == 0x020C:  # v128.const
            stack.append(VT_V128)
        elif oid == 0x23:  # global.get
            gidx = int(ins.imm)  # type: ignore[arg-type]
            if gidx >= len(globals_before):
                raise ValidationError(f"unknown global {gidx} in constant expression")
            if globals_before[gidx].mutable:
                raise ValidationError("constant expression required (mutable global)")
            stack.append(globals_before[gidx].valtype)
        elif oid in (0x6A, 0x6B, 0x6C):  # i32.add/sub/mul (Wasm extended const)
            if len(stack) < 2 or stack[-1] != VT_I32 or stack[-2] != VT_I32:
                raise ValidationError("type mismatch in i32 constant expression")
            stack.pop()
        elif oid in (0x7C, 0x7D, 0x7E):  # i64.add/sub/mul
            if len(stack) < 2 or stack[-1] != VT_I64 or stack[-2] != VT_I64:
                raise ValidationError("type mismatch in i64 constant expression")
            stack.pop()
        else:
            raise ValidationError(f"constant expression required (illegal op {oid:#x})")
    if stack != [expected_vt]:
        raise ValidationError(f"constant expression type mismatch: got {stack}, expected {[expected_vt]}")


def validate_module(mod: WasmModule, spec: HolWasmSpec) -> None:
    """Validate a decoded WasmModule strictly using validate.hol."""
    max_mem_pages = 1 << spec.module_limits.get(3, 16)
    max_table_elems = spec.module_limits.get(4, 16384)
    max_ctrl_depth = spec.module_limits.get(5, 1024)
    max_locals = spec.module_limits.get(6, 65535)
    max_results = spec.module_limits.get(7, 16)

    # Check function types
    for ft in mod.types:
        if len(ft.results) > max_results:
            raise ValidationError("too many function results")
        for vt in ft.params + ft.results:
            if vt not in spec.allowed_valtypes:
                raise ValidationError(f"forbidden valtype 0x{vt:02x}")

    for tidx in mod.func_type_idxs:
        if tidx >= len(mod.types):
            raise ValidationError(f"unknown type {tidx}")

    # Check table limits
    if mod.has_table:
        if mod.table_max is not None and mod.table_min > mod.table_max:
            raise ValidationError("size minimum must not be greater than maximum")
        if mod.table_min > max_table_elems:
            raise ValidationError("table size exceeds DetWasm limit")

    # Check memory limits
    if mod.has_memory:
        if mod.mem_min > max_mem_pages:
            raise ValidationError(f"memory size must be at most {max_mem_pages} pages")
        if mod.mem_max is not None:
            if mod.mem_max > max_mem_pages:
                raise ValidationError(f"memory size must be at most {max_mem_pages} pages")
            if mod.mem_min > mod.mem_max:
                raise ValidationError("size minimum must not be greater than maximum")

    # Check globals
    for i, g in enumerate(mod.globals):
        if g.valtype not in spec.allowed_valtypes:
            raise ValidationError("forbidden global valtype")
        _validate_const_expr(g.init_ops, g.valtype, mod.globals[:i])

    # Check exports
    for name, (kind, idx) in mod.exports.items():
        if kind == 0 and idx >= len(mod.funcs):
            raise ValidationError(f"unknown function {idx} in export {name!r}")
        if kind == 1 and (not mod.has_table or idx != 0):
            raise ValidationError(f"unknown table {idx} in export {name!r}")
        if kind == 2 and (not mod.has_memory or idx != 0):
            raise ValidationError(f"unknown memory {idx} in export {name!r}")
        if kind == 3 and idx >= len(mod.globals):
            raise ValidationError(f"unknown global {idx} in export {name!r}")

    # Check start function
    if mod.start_func is not None:
        if mod.start_func >= len(mod.funcs):
            raise ValidationError(f"unknown start function {mod.start_func}")
        st_ft = mod.types[mod.func_type_idxs[mod.start_func]]
        if st_ft.params or st_ft.results:
            raise ValidationError("start function must have type [] -> []")

    # Check element segments
    for seg in mod.elems:
        if not mod.has_table:
            raise ValidationError("unknown table")
        _validate_const_expr(seg.offset_ops, VT_I32, mod.globals)
        for fidx in seg.func_indices:
            if fidx >= len(mod.funcs):
                raise ValidationError(f"unknown function {fidx} in elem segment")

    # Check data segments
    for seg in mod.data_segs:
        if not seg.passive:
            if not mod.has_memory:
                raise ValidationError("unknown memory")
            _validate_const_expr(seg.offset_ops, VT_I32, mod.globals)

    # Validate each function body using validate.hol's per-opcode table
    for func in mod.funcs:
        ft = mod.types[func.type_idx]
        all_locals = ft.params + func.local_types
        if len(all_locals) > max_locals:
            raise ValidationError("too many locals")
        _validate_func(func, ft, all_locals, mod, spec, max_ctrl_depth)


@dataclass
class _ValCtrlFrame:
    kind: int  # 0=func, 0x02=block, 0x03=loop, 0x04=if, 0x05=else
    start_types: Tuple[int, ...]
    end_types: Tuple[int, ...]
    height: int
    unreachable: bool
    pc: int
    else_pc: int = -1

    def label_types(self) -> Tuple[int, ...]:
        return self.start_types if self.kind == 0x03 else self.end_types


def _validate_func(
    func: FuncBody,
    ft: FuncType,
    all_locals: Tuple[int, ...],
    mod: WasmModule,
    spec: HolWasmSpec,
    max_ctrl_depth: int,
) -> None:
    vals: List[int] = []
    ctrls: List[_ValCtrlFrame] = [
        _ValCtrlFrame(0, ft.params, ft.results, 0, False, -1)
    ]

    def push_val(t: int) -> None:
        vals.append(t)

    def push_vals(ts: Sequence[int]) -> None:
        vals.extend(ts)

    def pop_val(expect: Optional[int] = None) -> int:
        top = ctrls[-1]
        if len(vals) == top.height:
            if top.unreachable:
                return VT_UNKNOWN if expect is None else expect
            raise ValidationError("type mismatch (stack underflow)")
        actual = vals.pop()
        if expect is None or expect == VT_UNKNOWN or actual == VT_UNKNOWN:
            return actual if expect is None or expect == VT_UNKNOWN else expect
        if actual != expect:
            raise ValidationError(f"type mismatch: expected 0x{expect:02x}, got 0x{actual:02x}")
        return actual

    def pop_vals(ts: Sequence[int]) -> List[int]:
        out: List[int] = []
        for t in reversed(ts):
            out.append(pop_val(t))
        out.reverse()
        return out

    def mark_unreachable() -> None:
        top = ctrls[-1]
        del vals[top.height :]
        top.unreachable = True

    def resolve_blocktype(imm: object) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        kind, payload = imm  # type: ignore[misc]
        if kind == "empty":
            return (), ()
        if kind == "val":
            return (), (int(payload),)
        tidx = int(payload)
        if tidx >= len(mod.types):
            raise ValidationError(f"unknown block type {tidx}")
        bft = mod.types[tidx]
        return bft.params, bft.results

    ops = func.ops
    for pc, ins in enumerate(ops):
        vent = spec.validate_table.get(ins.op_id)
        if vent is None:
            raise ValidationError(f"op_id {ins.op_id:#x} missing from validate.hol")
        dent = spec.op_by_id[ins.op_id]

        # Enforce static module requirements from validate.hol req_mask
        req = vent.req_mask
        if (req & REQ_MEM) and not mod.has_memory:
            raise ValidationError("unknown memory")
        if (req & REQ_TABLE) and not mod.has_table:
            raise ValidationError("unknown table")
        if req & REQ_ALIGN:
            align, _offset = ins.imm  # type: ignore[misc]
            if align > dent.imm_param:
                raise ValidationError(f"alignment must not be larger than natural ({align} > {dent.imm_param})")
        if req & REQ_LANE:
            lane = int(ins.imm)  # type: ignore[arg-type]
            if lane >= dent.imm_param:
                raise ValidationError(f"invalid lane index {lane} >= {dent.imm_param}")
        if req & REQ_SHUFFLE:
            lanes_b: bytes = ins.imm  # type: ignore[assignment]
            for lb in lanes_b:
                if lb >= dent.imm_param:
                    raise ValidationError(f"invalid shuffle lane index {lb} >= {dent.imm_param}")

        cr = vent.ctrl_rule
        if cr == CTRL_SIMPLE:
            pop_vals(vent.pop_types)
            push_vals(vent.push_types)
        elif cr == CTRL_UNREACHABLE:
            mark_unreachable()
        elif cr in (CTRL_BLOCK, CTRL_LOOP, CTRL_IF):
            if cr == CTRL_IF:
                pop_vals(vent.pop_types)  # pops I32 condition
            if len(ctrls) >= max_ctrl_depth:
                raise ValidationError("control nesting too deep")
            bparams, bresults = resolve_blocktype(ins.imm)
            pop_vals(bparams)
            ins.block_params = bparams
            ins.block_results = bresults
            ctrls.append(_ValCtrlFrame(ins.op_id, bparams, bresults, len(vals), False, pc))
            push_vals(bparams)
        elif cr == CTRL_ELSE:
            if len(ctrls) <= 1 or ctrls[-1].kind != 0x04:
                raise ValidationError("unexpected else")
            frame = ctrls[-1]
            pop_vals(frame.end_types)
            if len(vals) != frame.height:
                raise ValidationError("type mismatch at else")
            ctrls.pop()
            ops[frame.pc].else_pc = pc
            ctrls.append(_ValCtrlFrame(0x05, frame.start_types, frame.end_types, frame.height, False, frame.pc, pc))
            push_vals(frame.start_types)
        elif cr == CTRL_END:
            if not ctrls:
                raise ValidationError("unexpected end")
            frame = ctrls[-1]
            pop_vals(frame.end_types)
            if len(vals) != frame.height:
                raise ValidationError("type mismatch at end")
            ctrls.pop()
            if frame.kind == 0x04 and frame.start_types != frame.end_types:
                raise ValidationError("if without else must have identical param and result types")
            if frame.pc >= 0:
                ops[frame.pc].end_pc = pc
                if frame.else_pc >= 0:
                    ops[frame.else_pc].end_pc = pc
            push_vals(frame.end_types)
        elif cr == CTRL_BR:
            lbl = int(ins.imm)  # type: ignore[arg-type]
            if lbl >= len(ctrls):
                raise ValidationError(f"unknown label {lbl}")
            pop_vals(ctrls[len(ctrls) - 1 - lbl].label_types())
            mark_unreachable()
        elif cr == CTRL_BR_IF:
            lbl = int(ins.imm)  # type: ignore[arg-type]
            if lbl >= len(ctrls):
                raise ValidationError(f"unknown label {lbl}")
            pop_vals(vent.pop_types)  # pops I32
            lt = ctrls[len(ctrls) - 1 - lbl].label_types()
            pop_vals(lt)
            push_vals(lt)
        elif cr == CTRL_BR_TABLE:
            targets, default = ins.imm  # type: ignore[misc]
            pop_vals(vent.pop_types)  # pops I32
            if default >= len(ctrls):
                raise ValidationError(f"unknown label {default}")
            arity = len(ctrls[len(ctrls) - 1 - default].label_types())
            for lbl in targets:
                if lbl >= len(ctrls):
                    raise ValidationError(f"unknown label {lbl}")
                lt = ctrls[len(ctrls) - 1 - lbl].label_types()
                if len(lt) != arity:
                    raise ValidationError("type mismatch in br_table target arity")
                # Check operand types match every label target (W3C spec)
                popped = pop_vals(lt)
                push_vals(popped)
            pop_vals(ctrls[len(ctrls) - 1 - default].label_types())
            mark_unreachable()
        elif cr == CTRL_RETURN:
            pop_vals(ctrls[0].end_types)
            mark_unreachable()
        elif cr == CTRL_CALL:
            fidx = int(ins.imm)  # type: ignore[arg-type]
            if fidx >= len(mod.funcs):
                raise ValidationError(f"unknown function {fidx}")
            cft = mod.types[mod.func_type_idxs[fidx]]
            pop_vals(cft.params)
            push_vals(cft.results)
        elif cr == CTRL_CALL_INDIRECT:
            tidx, tbl_idx = ins.imm  # type: ignore[misc]
            if tbl_idx != 0 or not mod.has_table:
                raise ValidationError(f"unknown table {tbl_idx}")
            if tidx >= len(mod.types):
                raise ValidationError(f"unknown type {tidx}")
            pop_vals(vent.pop_types)  # pops I32 table index
            cft = mod.types[tidx]
            pop_vals(cft.params)
            push_vals(cft.results)
        elif cr == CTRL_DROP:
            pop_val()
        elif cr == CTRL_SELECT:
            pop_val(VT_I32)
            t1 = pop_val()
            t2 = pop_val()
            if t1 != VT_UNKNOWN and t2 != VT_UNKNOWN and t1 != t2:
                raise ValidationError("type mismatch in select")
            push_val(t1 if t1 != VT_UNKNOWN else t2)
        elif cr == CTRL_SELECT_TYPED:
            tvec: Tuple[int, ...] = ins.imm  # type: ignore[assignment]
            if len(tvec) != 1:
                raise ValidationError("invalid result arity in typed select")
            vt = tvec[0]
            if vt not in spec.allowed_valtypes:
                raise ValidationError(f"forbidden valtype 0x{vt:02x} in select")
            pop_val(VT_I32)
            pop_val(vt)
            pop_val(vt)
            push_val(vt)
        elif cr == CTRL_LOCAL_GET:
            lidx = int(ins.imm)  # type: ignore[arg-type]
            if lidx >= len(all_locals):
                raise ValidationError(f"unknown local {lidx}")
            push_val(all_locals[lidx])
        elif cr == CTRL_LOCAL_SET:
            lidx = int(ins.imm)  # type: ignore[arg-type]
            if lidx >= len(all_locals):
                raise ValidationError(f"unknown local {lidx}")
            pop_val(all_locals[lidx])
        elif cr == CTRL_LOCAL_TEE:
            lidx = int(ins.imm)  # type: ignore[arg-type]
            if lidx >= len(all_locals):
                raise ValidationError(f"unknown local {lidx}")
            vt = all_locals[lidx]
            pop_val(vt)
            push_val(vt)
        elif cr == CTRL_GLOBAL_GET:
            gidx = int(ins.imm)  # type: ignore[arg-type]
            if gidx >= len(mod.globals):
                raise ValidationError(f"unknown global {gidx}")
            push_val(mod.globals[gidx].valtype)
        elif cr == CTRL_GLOBAL_SET:
            gidx = int(ins.imm)  # type: ignore[arg-type]
            if gidx >= len(mod.globals):
                raise ValidationError(f"unknown global {gidx}")
            if (req & REQ_GLOBAL_MUT) and not mod.globals[gidx].mutable:
                raise ValidationError("global is immutable")
            pop_val(mod.globals[gidx].valtype)
        else:
            raise ValidationError(f"unknown ctrl_rule {cr}")

    if ctrls:
        raise ValidationError("unclosed control frame at end of function")


# ---------------------------------------------------------------------------
# Lazy Linear Memory (exact W3C 64-bit EA overflow checking & page growth)
# ---------------------------------------------------------------------------

class LazyLinearMemory:
    def __init__(self, min_pages: int, max_pages: int, page_size: int = 65536) -> None:
        self.pages = min_pages
        self.max_pages = max_pages
        self.page_size = page_size
        self.page_map: Dict[int, bytearray] = {}

    @property
    def byte_len(self) -> int:
        return self.pages * self.page_size

    def check_bounds(self, ea: int, width: int, oob_trap: str) -> None:
        if ea < 0 or ea + width > self.pages * self.page_size:
            raise TrapError(oob_trap, f"ea={ea} width={width} size={self.pages * self.page_size}")

    def read(self, ea: int, width: int, oob_trap: str = "OobMemory", *, check: bool = True) -> bytes:
        if check:
            self.check_bounds(ea, width, oob_trap)
        if width == 0:
            return b""
        ps = self.page_size
        p0 = ea // ps
        off0 = ea % ps
        if off0 + width <= ps:
            pg = self.page_map.get(p0)
            if pg is None:
                return b"\x00" * width
            return bytes(pg[off0 : off0 + width])
        out = bytearray(width)
        rem = width
        cur = ea
        dst = 0
        while rem > 0:
            p = cur // ps
            off = cur % ps
            take = min(rem, ps - off)
            pg = self.page_map.get(p)
            if pg is not None:
                out[dst : dst + take] = pg[off : off + take]
            cur += take
            dst += take
            rem -= take
        return bytes(out)

    def write(self, ea: int, data: bytes, oob_trap: str = "OobMemory") -> None:
        width = len(data)
        self.check_bounds(ea, width, oob_trap)
        if width == 0:
            return
        ps = self.page_size
        p0 = ea // ps
        off0 = ea % ps
        if off0 + width <= ps:
            pg = self.page_map.get(p0)
            if pg is None:
                pg = bytearray(ps)
                self.page_map[p0] = pg
            pg[off0 : off0 + width] = data
            return
        rem = width
        cur = ea
        src = 0
        while rem > 0:
            p = cur // ps
            off = cur % ps
            take = min(rem, ps - off)
            pg = self.page_map.get(p)
            if pg is None:
                pg = bytearray(ps)
                self.page_map[p] = pg
            pg[off : off + take] = data[src : src + take]
            cur += take
            src += take
            rem -= take

    def grow(self, delta: int) -> int:
        delta &= 0xFFFFFFFF
        if self.pages + delta > self.max_pages:
            return 0xFFFFFFFF
        old = self.pages
        self.pages += delta
        return old


# ---------------------------------------------------------------------------
# Pure 0x07 Bitvector & SIMD Math Primitives (keyed strictly by 0x3013_xxxx IDs)
# ---------------------------------------------------------------------------

def _s32(x: int) -> int:
    x &= 0xFFFFFFFF
    return x - 0x100000000 if x & 0x80000000 else x


def _s64(x: int) -> int:
    x &= 0xFFFFFFFFFFFFFFFF
    return x - 0x10000000000000000 if x & 0x8000000000000000 else x


def _trunc_div_s(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def _trunc_rem_s(a: int, b: int) -> int:
    r = abs(a) % abs(b)
    return -r if a < 0 else r


def _clz(x: int, bits: int) -> int:
    x &= (1 << bits) - 1
    return bits if x == 0 else bits - x.bit_length()


def _ctz(x: int, bits: int) -> int:
    x &= (1 << bits) - 1
    if x == 0:
        return bits
    return (x & -x).bit_length() - 1


def _popcnt(x: int, bits: int) -> int:
    return (x & ((1 << bits) - 1)).bit_count()


def _sign_ext(x: int, src_bits: int, dst_bits: int) -> int:
    mask_s = (1 << src_bits) - 1
    v = x & mask_s
    if v & (1 << (src_bits - 1)):
        v -= 1 << src_bits
    return v & ((1 << dst_bits) - 1)


def _unpack_lanes(v: bytes, nlanes: int, signed: bool) -> List[int]:
    if nlanes == 16:
        fmt = "<16b" if signed else "<16B"
    elif nlanes == 8:
        fmt = "<8h" if signed else "<8H"
    elif nlanes == 4:
        fmt = "<4i" if signed else "<4I"
    elif nlanes == 2:
        fmt = "<2q" if signed else "<2Q"
    else:
        raise ValueError(nlanes)
    return list(struct.unpack(fmt, v))


def _pack_lanes(vals: Sequence[int], nlanes: int) -> bytes:
    if nlanes == 16:
        return struct.pack("<16B", *(x & 0xFF for x in vals))
    if nlanes == 8:
        return struct.pack("<8H", *(x & 0xFFFF for x in vals))
    if nlanes == 4:
        return struct.pack("<4I", *(x & 0xFFFFFFFF for x in vals))
    if nlanes == 2:
        return struct.pack("<2Q", *(x & 0xFFFFFFFFFFFFFFFF for x in vals))
    raise ValueError(nlanes)


def _clamp(v: int, lo: int, hi: int) -> int:
    if v < lo:
        return lo
    if v > hi:
        return hi
    return v


def _v128_int(b: bytes) -> int:
    return int.from_bytes(b, "little")


def _int_v128(n: int) -> bytes:
    return (n & ((1 << 128) - 1)).to_bytes(16, "little")


# ---------------------------------------------------------------------------
# Runtime Instance & Table-Driven Executor
# ---------------------------------------------------------------------------

Val = Union[int, bytes]  # i32: u32 int, i64: u64 int, v128: 16-byte bytes


def _zero_val(vt: int) -> Val:
    return b"\x00" * 16 if vt == VT_V128 else 0


@dataclass
class _RtLabel:
    is_loop: bool
    target_pc: int
    stack_height: int
    arity: int
    is_func: bool = False


class WasmInstance:
    def __init__(self, mod: WasmModule, spec: HolWasmSpec, *, default_fuel: int = 2_000_000) -> None:
        self.mod = mod
        self.spec = spec
        self.default_fuel = default_fuel

        page_size = 1 << spec.mem_config.get(1, 16)
        spec_max_pages = 1 << spec.mem_config.get(2, 16)
        self.max_call_depth = spec.mem_config.get(5, 256)

        # Evaluate globals
        self.globals: List[Val] = []
        for g in mod.globals:
            self.globals.append(self._eval_const_expr(g.init_ops, self.globals))

        # Initialize table
        self.table: List[Optional[int]] = [None] * mod.table_min if mod.has_table else []
        for seg in mod.elems:
            off = int(self._eval_const_expr(seg.offset_ops, self.globals)) & 0xFFFFFFFF
            if off + len(seg.func_indices) > len(self.table):
                raise TrapError("OobMemory", "out of bounds table access")
            for idx, fidx in enumerate(seg.func_indices):
                self.table[off + idx] = fidx

        # Initialize memory & active data segments
        self.mem: Optional[LazyLinearMemory] = None
        if mod.has_memory:
            mmax = spec_max_pages if mod.mem_max is None else min(mod.mem_max, spec_max_pages)
            self.mem = LazyLinearMemory(mod.mem_min, mmax, page_size)
            for seg in mod.data_segs:
                if not seg.passive:
                    off = int(self._eval_const_expr(seg.offset_ops, self.globals)) & 0xFFFFFFFF
                    self.mem.write(off, seg.data, "OobMemory")

        # Bind each decoded instruction to its live exec_wasm_op.hol ExecEntry
        self._bound_ops: List[List[Tuple[Instr, ExecEntry]]] = [
            [(ins, spec.exec_table[ins.op_id]) for ins in fb.ops] for fb in mod.funcs
        ]

        # Run start function if present
        if mod.start_func is not None:
            self._call_func(mod.start_func, [], default_fuel)

    def _eval_const_expr(self, ops: List[Instr], globals_so_far: Sequence[Val]) -> Val:
        stack: List[Val] = []
        for ins in ops:
            oid = ins.op_id
            if oid == 0x0B:
                break
            elif oid == 0x41:
                stack.append(int(ins.imm) & 0xFFFFFFFF)  # type: ignore[arg-type]
            elif oid == 0x42:
                stack.append(int(ins.imm) & 0xFFFFFFFFFFFFFFFF)  # type: ignore[arg-type]
            elif oid == 0x020C:
                stack.append(bytes(ins.imm))  # type: ignore[arg-type]
            elif oid == 0x23:
                stack.append(globals_so_far[int(ins.imm)])  # type: ignore[arg-type]
            elif oid == 0x6A:
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a + b) & 0xFFFFFFFF)
            elif oid == 0x6B:
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a - b) & 0xFFFFFFFF)
            elif oid == 0x6C:
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a * b) & 0xFFFFFFFF)
            elif oid == 0x7C:
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a + b) & 0xFFFFFFFFFFFFFFFF)
            elif oid == 0x7D:
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a - b) & 0xFFFFFFFFFFFFFFFF)
            elif oid == 0x7E:
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a * b) & 0xFFFFFFFFFFFFFFFF)
        return stack[0]

    def invoke(self, export_name: str, args: Sequence[Val] = (), *, fuel: Optional[int] = None) -> List[Val]:
        exp = self.mod.exports.get(export_name)
        if exp is None or exp[0] != 0:
            raise ValueError(f"export {export_name!r} is not an exported function")
        return self._call_func(exp[1], list(args), self.default_fuel if fuel is None else fuel)

    def get_export_global(self, export_name: str) -> Val:
        exp = self.mod.exports.get(export_name)
        if exp is None or exp[0] != 3:
            raise ValueError(f"export {export_name!r} is not an exported global")
        return self.globals[exp[1]]

    def _trap(self, bit: int, msg: str = "") -> TrapError:
        return TrapError(self.spec.trap_table.get(bit, "Trap"), msg)

    def _call_func(self, func_idx: int, args: List[Val], fuel: int) -> List[Val]:
        """Iterative frame-stack interpreter driven strictly by exec_wasm_op.hol."""
        spec = self.spec
        bound_ops = self._bound_ops
        mod = self.mod
        mem = self.mem
        globals_ = self.globals
        table = self.table
        max_depth = self.max_call_depth
        oob_name = spec.trap_table.get(3, "OobMemory")
        exec_bv = self._exec_bv_math

        stack: List[Val] = []

        def make_frame(fidx: int, fargs: List[Val]) -> Tuple[List[Tuple[Instr, ExecEntry]], List[Val], List[_RtLabel], int]:
            fb = mod.funcs[fidx]
            ft = mod.types[fb.type_idx]
            locs: List[Val] = list(fargs)
            for vt in fb.local_types:
                locs.append(_zero_val(vt))
            bops = bound_ops[fidx]
            lbls = [_RtLabel(False, len(bops), len(stack), len(ft.results), is_func=True)]
            return bops, locs, lbls, 0

        frames: List[Tuple[List[Tuple[Instr, ExecEntry]], List[Val], List[_RtLabel], int]] = [make_frame(func_idx, args)]

        while frames:
            ops, locs, lbls, pc = frames[-1]
            n_ops = len(ops)
            pushed_call = False

            while pc < n_ops:
                ins, ent = ops[pc]
                pc += 1
                mid = ent.math_id
                mw = ent.mw
                tmask = ent.trap_mask
                sem = ent.sem_tag

                # --- Control, parametric, variable, constant ops (0x3017_002x..3x) ---
                hi = mid >> 16
                if hi == 0x3017:
                    if mid == 0x30170020:  # vm_unreachable
                        if tmask & T_UNREACHABLE:
                            raise self._trap(0, "unreachable")
                    elif mid == 0x30170021:  # vm_nop
                        pass
                    elif mid == 0x30170022:  # vm_block
                        base = len(stack) - len(ins.block_params)
                        lbls.append(_RtLabel(False, ins.end_pc + 1, base, len(ins.block_results)))
                    elif mid == 0x30170023:  # vm_loop
                        fuel -= 1
                        if fuel <= 0 and (tmask & T_OUT_OF_FUEL):
                            raise self._trap(4, "out of fuel")
                        base = len(stack) - len(ins.block_params)
                        lbls.append(_RtLabel(True, pc, base, len(ins.block_params)))
                    elif mid == 0x30170024:  # vm_if
                        cond = int(stack.pop())
                        base = len(stack) - len(ins.block_params)
                        lbls.append(_RtLabel(False, ins.end_pc + 1, base, len(ins.block_results)))
                        if cond == 0:
                            if ins.else_pc >= 0:
                                pc = ins.else_pc + 1
                            else:
                                lbls.pop()
                                pc = ins.end_pc + 1
                    elif mid == 0x30170025:  # vm_else
                        lbls.pop()
                        pc = ins.end_pc + 1
                    elif mid == 0x30170026:  # vm_end
                        lbl = lbls.pop()
                        if lbl.is_func:
                            pc = n_ops
                            break
                    elif mid in (0x30170027, 0x30170028, 0x30170029):  # br / br_if / br_table
                        if mid == 0x30170027:
                            depth = int(ins.imm)  # type: ignore[arg-type]
                            take = True
                        elif mid == 0x30170028:
                            cond = int(stack.pop())
                            depth = int(ins.imm)  # type: ignore[arg-type]
                            take = cond != 0
                        else:
                            idx = int(stack.pop()) & 0xFFFFFFFF
                            targets, default = ins.imm  # type: ignore[misc]
                            depth = targets[idx] if idx < len(targets) else default
                            take = True
                        if take:
                            if depth >= len(lbls):
                                if tmask & T_BAD_BRANCH:
                                    raise self._trap(6, "bad branch depth")
                            target_lbl = lbls[len(lbls) - 1 - depth]
                            if target_lbl.arity:
                                carry = stack[-target_lbl.arity :]
                                del stack[target_lbl.stack_height :]
                                stack.extend(carry)
                            else:
                                del stack[target_lbl.stack_height :]
                            if target_lbl.is_loop:
                                fuel -= 1
                                if fuel <= 0:
                                    raise self._trap(4, "out of fuel")
                                if depth > 0:
                                    del lbls[len(lbls) - depth :]
                                pc = target_lbl.target_pc
                            else:
                                del lbls[len(lbls) - 1 - depth :]
                                pc = target_lbl.target_pc
                                if target_lbl.is_func:
                                    break
                    elif mid == 0x3017002A:  # vm_return
                        fn_lbl = lbls[0]
                        if fn_lbl.arity:
                            carry = stack[-fn_lbl.arity :]
                            del stack[fn_lbl.stack_height :]
                            stack.extend(carry)
                        else:
                            del stack[fn_lbl.stack_height :]
                        lbls.clear()
                        pc = n_ops
                        break
                    elif mid in (0x3017002B, 0x3017002C):  # vm_call / vm_call_indirect
                        fuel -= 1
                        if fuel <= 0 and (tmask & T_OUT_OF_FUEL):
                            raise self._trap(4, "out of fuel")
                        if mid == 0x3017002B:
                            callee_idx = int(ins.imm)  # type: ignore[arg-type]
                        else:
                            tidx, _tbl = ins.imm  # type: ignore[misc]
                            elem_i = int(stack.pop()) & 0xFFFFFFFF
                            if elem_i >= len(table):
                                raise self._trap(8, "undefined element")
                            maybe_f = table[elem_i]
                            if maybe_f is None:
                                raise self._trap(8, "uninitialized element")
                            callee_idx = maybe_f
                            exp_ft = mod.types[tidx]
                            act_ft = mod.types[mod.func_type_idxs[callee_idx]]
                            if exp_ft != act_ft:
                                if tmask & T_INDIRECT_MISMATCH:
                                    raise self._trap(5, "indirect call type mismatch")
                        if len(frames) >= max_depth and (tmask & T_CALL_DEPTH):
                            raise self._trap(7, "call stack exhausted")
                        cft = mod.types[mod.func_type_idxs[callee_idx]]
                        n_p = len(cft.params)
                        if n_p:
                            cargs = stack[-n_p:]
                            del stack[-n_p:]
                        else:
                            cargs = []
                        frames[-1] = (ops, locs, lbls, pc)
                        frames.append(make_frame(callee_idx, cargs))
                        pushed_call = True
                        break
                    elif mid == 0x30170030:  # vm_drop
                        stack.pop()
                    elif mid in (0x30170031, 0x30170032):  # vm_select / vm_select_typed
                        cond = int(stack.pop())
                        v2 = stack.pop()
                        v1 = stack.pop()
                        stack.append(v1 if cond != 0 else v2)
                    elif mid == 0x30170033:  # vm_local_get
                        stack.append(locs[int(ins.imm)])  # type: ignore[arg-type]
                    elif mid == 0x30170034:  # vm_local_set
                        locs[int(ins.imm)] = stack.pop()  # type: ignore[arg-type]
                    elif mid == 0x30170035:  # vm_local_tee
                        locs[int(ins.imm)] = stack[-1]  # type: ignore[arg-type]
                    elif mid == 0x30170036:  # vm_global_get
                        stack.append(globals_[int(ins.imm)])  # type: ignore[arg-type]
                    elif mid == 0x30170037:  # vm_global_set
                        globals_[int(ins.imm)] = stack.pop()  # type: ignore[arg-type]
                    elif mid == 0x30170038:  # vm_const_i32
                        stack.append(int(ins.imm) & 0xFFFFFFFF)  # type: ignore[arg-type]
                    elif mid == 0x30170039:  # vm_const_i64
                        stack.append(int(ins.imm) & 0xFFFFFFFFFFFFFFFF)  # type: ignore[arg-type]
                    elif mid == 0x3017003A:  # vm_const_v128
                        stack.append(bytes(ins.imm))  # type: ignore[arg-type]
                    else:
                        raise RuntimeError(f"unhandled 0x3017 math_id {mid:#x}")

                # --- Linear Memory ops (0x3014_xxxx: linmem.rs 0x3014_0012..0018 + adapters 0x3014_01xx) ---
                elif hi == 0x3014:
                    assert mem is not None
                    if mid in (H.C_MEM_LOAD_U32_LE, H.C_MEM_LOAD_U64_LE) or (0x30140110 <= mid <= 0x3014011A):  # loads
                        _align, offset = ins.imm  # type: ignore[misc]
                        addr = int(stack.pop()) & 0xFFFFFFFF
                        ea = addr + offset  # exact non-wrapping u64 addition
                        raw = mem.read(ea, mw, oob_name, check=bool(tmask & T_OOB_MEM))
                        if mid == 0x3014011A:  # v128.load
                            stack.append(raw)
                        else:
                            val = int.from_bytes(raw, "little", signed=(sem == 2))
                            out_mask = 0xFFFFFFFF if ent.lift_id == 0x30170066 else 0xFFFFFFFFFFFFFFFF
                            stack.append(val & out_mask)
                    elif mid in (H.C_MEM_STORE_U32_LE, H.C_MEM_STORE_U64_LE) or (0x30140120 <= mid <= 0x30140125):  # stores
                        _align, offset = ins.imm  # type: ignore[misc]
                        v = stack.pop()
                        addr = int(stack.pop()) & 0xFFFFFFFF
                        ea = addr + offset
                        if mid == 0x30140125:  # v128.store
                            raw = bytes(v)  # type: ignore[arg-type]
                        else:
                            iv = int(v) & ((1 << (mw * 8)) - 1)  # type: ignore[arg-type]
                            raw = iv.to_bytes(mw, "little")
                        mem.write(ea, raw, oob_name)
                    elif mid == 0x30140130:  # mem_size
                        stack.append(mem.pages & 0xFFFFFFFF)
                    elif mid == H.C_MEM_GROW_BOUNDED:  # mem_grow (0x30140018)
                        delta = int(stack.pop()) & 0xFFFFFFFF
                        stack.append(mem.grow(delta))
                    elif mid == 0x30140132:  # mem_copy
                        n = int(stack.pop()) & 0xFFFFFFFF
                        s = int(stack.pop()) & 0xFFFFFFFF
                        d = int(stack.pop()) & 0xFFFFFFFF
                        mem.check_bounds(s, n, oob_name)
                        mem.check_bounds(d, n, oob_name)
                        if n > 0:
                            buf = mem.read(s, n, oob_name)
                            mem.write(d, buf, oob_name)
                    elif mid == 0x30140133:  # mem_fill
                        n = int(stack.pop()) & 0xFFFFFFFF
                        val_b = int(stack.pop()) & 0xFF
                        d = int(stack.pop()) & 0xFFFFFFFF
                        mem.check_bounds(d, n, oob_name)
                        if n > 0:
                            mem.write(d, bytes([val_b]) * n, oob_name)
                    else:
                        raise RuntimeError(f"unhandled 0x3014 math_id {mid:#x}")

                # --- Bv32 / Bv64 / Bv128 Math ops (0x3013_xxxx) ---
                elif hi == 0x3013:
                    exec_bv(mid, mw, tmask, sem, ins.imm, stack)
                else:
                    raise RuntimeError(f"unknown math_id {mid:#x}")
            if not pushed_call:
                frames.pop()

        return stack

    def _exec_bv_math(
        self,
        mid: int,
        mw: int,
        tmask: int,
        sem: int,
        imm: object,
        stack: List[Val],
    ) -> None:
        # --- Bv32 (bv.rs 0x3013_0038..0043 + extended Wasm 0x3013_01xx) ---
        if (0x30130038 <= mid <= 0x30130043) or (0x30130100 <= mid <= 0x301301FF):
            if mid == 0x30130100:  # bv32_eqz
                stack.append(1 if (int(stack.pop()) & 0xFFFFFFFF) == 0 else 0)
            elif mid == H.C_BV32_EQ:  # bv32_eq (0x30130042)
                b, a = int(stack.pop()) & 0xFFFFFFFF, int(stack.pop()) & 0xFFFFFFFF
                stack.append(1 if a == b else 0)
            elif mid == 0x30130102:  # bv32_ne
                b, a = int(stack.pop()) & 0xFFFFFFFF, int(stack.pop()) & 0xFFFFFFFF
                stack.append(1 if a != b else 0)
            elif mid == 0x30130103:  # bv32_lt_s
                b, a = _s32(int(stack.pop())), _s32(int(stack.pop()))
                stack.append(1 if a < b else 0)
            elif mid == H.C_BV32_LTU:  # bv32_lt_u (0x30130043)
                b, a = int(stack.pop()) & 0xFFFFFFFF, int(stack.pop()) & 0xFFFFFFFF
                stack.append(1 if a < b else 0)
            elif mid == 0x30130105:  # bv32_gt_s
                b, a = _s32(int(stack.pop())), _s32(int(stack.pop()))
                stack.append(1 if a > b else 0)
            elif mid == 0x30130106:  # bv32_gt_u
                b, a = int(stack.pop()) & 0xFFFFFFFF, int(stack.pop()) & 0xFFFFFFFF
                stack.append(1 if a > b else 0)
            elif mid == 0x30130107:  # bv32_le_s
                b, a = _s32(int(stack.pop())), _s32(int(stack.pop()))
                stack.append(1 if a <= b else 0)
            elif mid == 0x30130108:  # bv32_le_u
                b, a = int(stack.pop()) & 0xFFFFFFFF, int(stack.pop()) & 0xFFFFFFFF
                stack.append(1 if a <= b else 0)
            elif mid == 0x30130109:  # bv32_ge_s
                b, a = _s32(int(stack.pop())), _s32(int(stack.pop()))
                stack.append(1 if a >= b else 0)
            elif mid == 0x3013010A:  # bv32_ge_u
                b, a = int(stack.pop()) & 0xFFFFFFFF, int(stack.pop()) & 0xFFFFFFFF
                stack.append(1 if a >= b else 0)
            elif mid == 0x30130110:  # bv32_clz
                stack.append(_clz(int(stack.pop()), 32))
            elif mid == 0x30130111:  # bv32_ctz
                stack.append(_ctz(int(stack.pop()), 32))
            elif mid == 0x30130112:  # bv32_popcnt
                stack.append(_popcnt(int(stack.pop()), 32))
            elif mid == H.C_BV32_ADD:  # bv32_add (0x30130038)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a + b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_SUB:  # bv32_sub (0x30130039)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a - b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_MUL:  # bv32_mul (0x3013003a)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a * b) & 0xFFFFFFFF)
            elif mid == 0x30130116:  # bv32_div_s_checked
                b, a = _s32(int(stack.pop())), _s32(int(stack.pop()))
                if b == 0 and (tmask & T_DIV_ZERO):
                    raise self._trap(1, "integer divide by zero")
                if a == -0x80000000 and b == -1 and (tmask & T_INT_OVERFLOW):
                    raise self._trap(2, "integer overflow")
                stack.append(_trunc_div_s(a, b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_DIVU:  # bv32_div_u (0x3013003b)
                b, a = int(stack.pop()) & 0xFFFFFFFF, int(stack.pop()) & 0xFFFFFFFF
                if b == 0 and (tmask & T_DIV_ZERO):
                    raise self._trap(1, "integer divide by zero")
                stack.append((a // b) & 0xFFFFFFFF)
            elif mid == 0x30130118:  # bv32_rem_s_checked
                b, a = _s32(int(stack.pop())), _s32(int(stack.pop()))
                if b == 0 and (tmask & T_DIV_ZERO):
                    raise self._trap(1, "integer divide by zero")
                if a == -0x80000000 and b == -1:
                    stack.append(0)
                else:
                    stack.append(_trunc_rem_s(a, b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_MODU:  # bv32_rem_u (0x3013003c)
                b, a = int(stack.pop()) & 0xFFFFFFFF, int(stack.pop()) & 0xFFFFFFFF
                if b == 0 and (tmask & T_DIV_ZERO):
                    raise self._trap(1, "integer divide by zero")
                stack.append((a % b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_AND:  # bv32_and (0x3013003d)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a & b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_OR:  # bv32_or (0x3013003e)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a | b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_XOR:  # bv32_xor (0x3013003f)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a ^ b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_SHL:  # bv32_shl (0x30130040)
                b, a = int(stack.pop()) & mw, int(stack.pop()) & 0xFFFFFFFF
                stack.append((a << b) & 0xFFFFFFFF)
            elif mid == 0x3013011E:  # bv32_shr_s
                b, a = int(stack.pop()) & mw, _s32(int(stack.pop()))
                stack.append((a >> b) & 0xFFFFFFFF)
            elif mid == H.C_BV32_SHRU:  # bv32_shr_u (0x30130041)
                b, a = int(stack.pop()) & mw, int(stack.pop()) & 0xFFFFFFFF
                stack.append((a >> b) & 0xFFFFFFFF)
            elif mid == 0x30130120:  # bv32_rotl
                b, a = int(stack.pop()) & mw, int(stack.pop()) & 0xFFFFFFFF
                stack.append(((a << b) | (a >> ((32 - b) & 31))) & 0xFFFFFFFF)
            elif mid == 0x30130121:  # bv32_rotr
                b, a = int(stack.pop()) & mw, int(stack.pop()) & 0xFFFFFFFF
                stack.append(((a >> b) | (a << ((32 - b) & 31))) & 0xFFFFFFFF)
            elif mid == 0x30130122:  # bv32_wrap_bv64
                stack.append(int(stack.pop()) & 0xFFFFFFFF)
            elif mid == 0x30130123:  # bv32_extend8_s
                stack.append(_sign_ext(int(stack.pop()), 8, 32))
            elif mid == 0x30130124:  # bv32_extend16_s
                stack.append(_sign_ext(int(stack.pop()), 16, 32))
            else:
                raise RuntimeError(f"unhandled bv32 math_id {mid:#x}")
            return

        # --- Bv64 (bv.rs 0x3013_0057..0062 + extended Wasm 0x3013_02xx) ---
        if (0x30130057 <= mid <= 0x30130062) or (0x30130200 <= mid <= 0x301302FF):
            if mid == 0x30130200:  # bv64_eqz
                stack.append(1 if (int(stack.pop()) & 0xFFFFFFFFFFFFFFFF) == 0 else 0)
            elif mid == H.C_BV64_EQ:  # bv64_eq (0x30130061)
                b, a = int(stack.pop()) & 0xFFFFFFFFFFFFFFFF, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append(1 if a == b else 0)
            elif mid == 0x30130202:  # bv64_ne
                b, a = int(stack.pop()) & 0xFFFFFFFFFFFFFFFF, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append(1 if a != b else 0)
            elif mid == 0x30130203:  # bv64_lt_s
                b, a = _s64(int(stack.pop())), _s64(int(stack.pop()))
                stack.append(1 if a < b else 0)
            elif mid == H.C_BV64_LTU:  # bv64_lt_u (0x30130062)
                b, a = int(stack.pop()) & 0xFFFFFFFFFFFFFFFF, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append(1 if a < b else 0)
            elif mid == 0x30130205:  # bv64_gt_s
                b, a = _s64(int(stack.pop())), _s64(int(stack.pop()))
                stack.append(1 if a > b else 0)
            elif mid == 0x30130206:  # bv64_gt_u
                b, a = int(stack.pop()) & 0xFFFFFFFFFFFFFFFF, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append(1 if a > b else 0)
            elif mid == 0x30130207:  # bv64_le_s
                b, a = _s64(int(stack.pop())), _s64(int(stack.pop()))
                stack.append(1 if a <= b else 0)
            elif mid == 0x30130208:  # bv64_le_u
                b, a = int(stack.pop()) & 0xFFFFFFFFFFFFFFFF, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append(1 if a <= b else 0)
            elif mid == 0x30130209:  # bv64_ge_s
                b, a = _s64(int(stack.pop())), _s64(int(stack.pop()))
                stack.append(1 if a >= b else 0)
            elif mid == 0x3013020A:  # bv64_ge_u
                b, a = int(stack.pop()) & 0xFFFFFFFFFFFFFFFF, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append(1 if a >= b else 0)
            elif mid == 0x30130210:  # bv64_clz
                stack.append(_clz(int(stack.pop()), 64))
            elif mid == 0x30130211:  # bv64_ctz
                stack.append(_ctz(int(stack.pop()), 64))
            elif mid == 0x30130212:  # bv64_popcnt
                stack.append(_popcnt(int(stack.pop()), 64))
            elif mid == H.C_BV64_ADD:  # bv64_add (0x30130057)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a + b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_SUB:  # bv64_sub (0x30130058)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a - b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_MUL:  # bv64_mul (0x30130059)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a * b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == 0x30130216:  # bv64_div_s_checked
                b, a = _s64(int(stack.pop())), _s64(int(stack.pop()))
                if b == 0 and (tmask & T_DIV_ZERO):
                    raise self._trap(1, "integer divide by zero")
                if a == -0x8000000000000000 and b == -1 and (tmask & T_INT_OVERFLOW):
                    raise self._trap(2, "integer overflow")
                stack.append(_trunc_div_s(a, b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_DIVU:  # bv64_div_u (0x3013005a)
                b, a = int(stack.pop()) & 0xFFFFFFFFFFFFFFFF, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                if b == 0 and (tmask & T_DIV_ZERO):
                    raise self._trap(1, "integer divide by zero")
                stack.append((a // b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == 0x30130218:  # bv64_rem_s_checked
                b, a = _s64(int(stack.pop())), _s64(int(stack.pop()))
                if b == 0 and (tmask & T_DIV_ZERO):
                    raise self._trap(1, "integer divide by zero")
                if a == -0x8000000000000000 and b == -1:
                    stack.append(0)
                else:
                    stack.append(_trunc_rem_s(a, b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_MODU:  # bv64_rem_u (0x3013005b)
                b, a = int(stack.pop()) & 0xFFFFFFFFFFFFFFFF, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                if b == 0 and (tmask & T_DIV_ZERO):
                    raise self._trap(1, "integer divide by zero")
                stack.append((a % b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_AND:  # bv64_and (0x3013005c)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a & b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_OR:  # bv64_or (0x3013005d)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a | b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_XOR:  # bv64_xor (0x3013005e)
                b, a = int(stack.pop()), int(stack.pop())
                stack.append((a ^ b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_SHL:  # bv64_shl (0x3013005f)
                b, a = int(stack.pop()) & mw, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append((a << b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == 0x3013021E:  # bv64_shr_s
                b, a = int(stack.pop()) & mw, _s64(int(stack.pop()))
                stack.append((a >> b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == H.C_BV64_SHRU:  # bv64_shr_u (0x30130060)
                b, a = int(stack.pop()) & mw, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append((a >> b) & 0xFFFFFFFFFFFFFFFF)
            elif mid == 0x30130220:  # bv64_rotl
                b, a = int(stack.pop()) & mw, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append(((a << b) | (a >> ((64 - b) & 63))) & 0xFFFFFFFFFFFFFFFF)
            elif mid == 0x30130221:  # bv64_rotr
                b, a = int(stack.pop()) & mw, int(stack.pop()) & 0xFFFFFFFFFFFFFFFF
                stack.append(((a >> b) | (a << ((64 - b) & 63))) & 0xFFFFFFFFFFFFFFFF)
            elif mid == 0x30130222:  # bv64_extend_bv32_s
                stack.append(_sign_ext(int(stack.pop()), 32, 64))
            elif mid == 0x30130223:  # bv64_extend_bv32_u
                stack.append(int(stack.pop()) & 0xFFFFFFFF)
            elif mid == 0x30130224:  # bv64_extend8_s
                stack.append(_sign_ext(int(stack.pop()), 8, 64))
            elif mid == 0x30130225:  # bv64_extend16_s
                stack.append(_sign_ext(int(stack.pop()), 16, 64))
            elif mid == 0x30130226:  # bv64_extend32_s
                stack.append(_sign_ext(int(stack.pop()), 32, 64))
            else:
                raise RuntimeError(f"unhandled bv64 math_id {mid:#x}")
            return

        # --- Bv128 SIMD (0x3013_03xx) ---
        if mid == 0x30130300:  # bv128_i8x16_shuffle
            b = bytes(stack.pop())  # type: ignore[arg-type]
            a = bytes(stack.pop())  # type: ignore[arg-type]
            lanes_b = bytes(imm)  # type: ignore[arg-type]
            both = a + b
            stack.append(bytes(both[idx] for idx in lanes_b))
            return
        if mid == 0x30130301:  # bv128_i8x16_swizzle
            s = bytes(stack.pop())  # type: ignore[arg-type]
            a = bytes(stack.pop())  # type: ignore[arg-type]
            stack.append(bytes(a[idx] if idx < 16 else 0 for idx in s))
            return
        if 0x30130302 <= mid <= 0x30130305:  # splats
            v = int(stack.pop())
            stack.append(_pack_lanes([v] * mw, mw))
            return
        if 0x30130310 <= mid <= 0x30130319:  # extract / replace lane
            lane = int(imm)  # type: ignore[arg-type]
            if mid in (0x30130312, 0x30130315, 0x30130317, 0x30130319):  # replace
                x = int(stack.pop())
                v = bytes(stack.pop())  # type: ignore[arg-type]
                lanes = _unpack_lanes(v, mw, False)
                lanes[lane] = x
                stack.append(_pack_lanes(lanes, mw))
            else:  # extract
                v = bytes(stack.pop())  # type: ignore[arg-type]
                signed = sem == 2
                lanes = _unpack_lanes(v, mw, signed)
                out_mask = 0xFFFFFFFFFFFFFFFF if mw == 2 else 0xFFFFFFFF
                stack.append(lanes[lane] & out_mask)
            return

        # SIMD comparisons: i8x16 (0x320..0x329), i16x8 (0x330..0x339), i32x4 (0x340..0x349)
        if 0x30130320 <= mid <= 0x30130349:
            sub = mid & 0xF
            b = bytes(stack.pop())  # type: ignore[arg-type]
            a = bytes(stack.pop())  # type: ignore[arg-type]
            signed = sem == 2
            la = _unpack_lanes(a, mw, signed)
            lb = _unpack_lanes(b, mw, signed)
            all1 = (1 << (128 // mw)) - 1
            if sub == 0:
                res = [all1 if x == y else 0 for x, y in zip(la, lb)]
            elif sub == 1:
                res = [all1 if x != y else 0 for x, y in zip(la, lb)]
            elif sub in (2, 3):
                res = [all1 if x < y else 0 for x, y in zip(la, lb)]
            elif sub in (4, 5):
                res = [all1 if x > y else 0 for x, y in zip(la, lb)]
            elif sub in (6, 7):
                res = [all1 if x <= y else 0 for x, y in zip(la, lb)]
            else:
                res = [all1 if x >= y else 0 for x, y in zip(la, lb)]
            stack.append(_pack_lanes(res, mw))
            return

        # Bitwise & any_true (bv.rs 0x3013_007c..007e + extended 0x3013_0350..0356)
        if mid in (H.C_BV128_AND, H.C_BV128_OR, H.C_BV128_XOR) or (0x30130350 <= mid <= 0x30130356):
            if mid == 0x30130350:  # not
                a = _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                stack.append(_int_v128(~a))
            elif mid == H.C_BV128_AND:  # and (0x3013007c)
                b, a = _v128_int(bytes(stack.pop())), _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                stack.append(_int_v128(a & b))
            elif mid == 0x30130352:  # andnot
                b, a = _v128_int(bytes(stack.pop())), _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                stack.append(_int_v128(a & (~b)))
            elif mid == H.C_BV128_OR:  # or (0x3013007d)
                b, a = _v128_int(bytes(stack.pop())), _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                stack.append(_int_v128(a | b))
            elif mid == H.C_BV128_XOR:  # xor (0x3013007e)
                b, a = _v128_int(bytes(stack.pop())), _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                stack.append(_int_v128(a ^ b))
            elif mid == 0x30130355:  # bitselect
                c = _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                v2 = _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                v1 = _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                stack.append(_int_v128((v1 & c) | (v2 & (~c))))
            elif mid == 0x30130356:  # any_true
                a = _v128_int(bytes(stack.pop()))  # type: ignore[arg-type]
                stack.append(1 if a != 0 else 0)
            return

        # Lane-wise arithmetic, shift, min/max, abs, neg, popcnt, all_true, bitmask
        if 0x30130360 <= mid <= 0x301303CF:
            # Determine lane group from ID block
            if mid < 0x30130380:
                nlanes, lbits = 16, 8
                off = mid - 0x30130360
                # i8x16: 0:abs 1:neg 2:popcnt 3:all_true 4:bitmask 5:shl 6:shr_s 7:shr_u
                #        8:add 9:add_sat_s 10:add_sat_u 11:sub 12:sub_sat_s 13:sub_sat_u
                #        14:min_s 15:min_u 16:max_s 17:max_u 18:avgr_u
                kind_map = (
                    "abs", "neg", "popcnt", "all_true", "bitmask", "shl", "shr_s", "shr_u",
                    "add", "add_sat_s", "add_sat_u", "sub", "sub_sat_s", "sub_sat_u",
                    "min_s", "min_u", "max_s", "max_u", "avgr_u",
                )
            elif mid < 0x301303A0:
                nlanes, lbits = 8, 16
                off = mid - 0x30130380
                kind_map = (
                    "abs", "neg", "all_true", "bitmask", "shl", "shr_s", "shr_u",
                    "add", "add_sat_s", "add_sat_u", "sub", "sub_sat_s", "sub_sat_u",
                    "mul", "min_s", "min_u", "max_s", "max_u", "avgr_u",
                )
            elif mid < 0x301303C0:
                nlanes, lbits = 4, 32
                off = mid - 0x301303A0
                kind_map = (
                    "abs", "neg", "all_true", "bitmask", "shl", "shr_s", "shr_u",
                    "add", "sub", "mul", "min_s", "min_u", "max_s", "max_u",
                )
            else:
                nlanes, lbits = 2, 64
                off = mid - 0x301303C0
                kind_map = (
                    "abs", "neg", "all_true", "bitmask", "shl", "shr_s", "shr_u",
                    "add", "sub", "mul", "eq", "ne", "lt_s", "gt_s", "le_s", "ge_s",
                )

            opk = kind_map[off]
            smin = -(1 << (lbits - 1))
            smax = (1 << (lbits - 1)) - 1
            umax = (1 << lbits) - 1

            if opk == "abs":
                la = _unpack_lanes(bytes(stack.pop()), nlanes, True)  # type: ignore[arg-type]
                stack.append(_pack_lanes([abs(x) for x in la], nlanes))
            elif opk == "neg":
                la = _unpack_lanes(bytes(stack.pop()), nlanes, False)  # type: ignore[arg-type]
                stack.append(_pack_lanes([-x for x in la], nlanes))
            elif opk == "popcnt":
                la = _unpack_lanes(bytes(stack.pop()), nlanes, False)  # type: ignore[arg-type]
                stack.append(_pack_lanes([x.bit_count() for x in la], nlanes))
            elif opk == "all_true":
                la = _unpack_lanes(bytes(stack.pop()), nlanes, False)  # type: ignore[arg-type]
                stack.append(1 if all(x != 0 for x in la) else 0)
            elif opk == "bitmask":
                la = _unpack_lanes(bytes(stack.pop()), nlanes, True)  # type: ignore[arg-type]
                bm = 0
                for i, x in enumerate(la):
                    if x < 0:
                        bm |= 1 << i
                stack.append(bm)
            elif opk in ("shl", "shr_s", "shr_u"):
                s = int(stack.pop()) & mw  # shift mask from exec_wasm_op.hol!
                la = _unpack_lanes(bytes(stack.pop()), nlanes, opk == "shr_s")  # type: ignore[arg-type]
                if opk == "shl":
                    stack.append(_pack_lanes([x << s for x in la], nlanes))
                else:
                    stack.append(_pack_lanes([x >> s for x in la], nlanes))
            else:
                b = bytes(stack.pop())  # type: ignore[arg-type]
                a = bytes(stack.pop())  # type: ignore[arg-type]
                signed = opk in ("add_sat_s", "sub_sat_s", "min_s", "max_s", "lt_s", "gt_s", "le_s", "ge_s")
                la = _unpack_lanes(a, nlanes, signed)
                lb = _unpack_lanes(b, nlanes, signed)
                if opk == "add":
                    res = [x + y for x, y in zip(la, lb)]
                elif opk == "sub":
                    res = [x - y for x, y in zip(la, lb)]
                elif opk == "mul":
                    res = [x * y for x, y in zip(la, lb)]
                elif opk == "add_sat_s":
                    res = [_clamp(x + y, smin, smax) for x, y in zip(la, lb)]
                elif opk == "add_sat_u":
                    res = [_clamp(x + y, 0, umax) for x, y in zip(la, lb)]
                elif opk == "sub_sat_s":
                    res = [_clamp(x - y, smin, smax) for x, y in zip(la, lb)]
                elif opk == "sub_sat_u":
                    res = [_clamp(x - y, 0, umax) for x, y in zip(la, lb)]
                elif opk in ("min_s", "min_u"):
                    res = [x if x < y else y for x, y in zip(la, lb)]
                elif opk in ("max_s", "max_u"):
                    res = [x if x > y else y for x, y in zip(la, lb)]
                elif opk == "avgr_u":
                    res = [(x + y + 1) >> 1 for x, y in zip(la, lb)]
                elif opk == "eq":
                    res = [umax if x == y else 0 for x, y in zip(la, lb)]
                elif opk == "ne":
                    res = [umax if x != y else 0 for x, y in zip(la, lb)]
                elif opk == "lt_s":
                    res = [umax if x < y else 0 for x, y in zip(la, lb)]
                elif opk == "gt_s":
                    res = [umax if x > y else 0 for x, y in zip(la, lb)]
                elif opk == "le_s":
                    res = [umax if x <= y else 0 for x, y in zip(la, lb)]
                elif opk == "ge_s":
                    res = [umax if x >= y else 0 for x, y in zip(la, lb)]
                else:
                    raise RuntimeError(f"unhandled SIMD opk {opk}")
                stack.append(_pack_lanes(res, nlanes))
            return

        raise RuntimeError(f"unhandled math_id {mid:#x}")


def load_and_instantiate(wasm_bytes: bytes, spec: HolWasmSpec, *, default_fuel: int = 2_000_000) -> WasmInstance:
    """Decode, validate, and instantiate a Wasm binary strictly via the .hol tables."""
    mod = decode_module(wasm_bytes, spec)
    validate_module(mod, spec)
    return WasmInstance(mod, spec, default_fuel=default_fuel)
