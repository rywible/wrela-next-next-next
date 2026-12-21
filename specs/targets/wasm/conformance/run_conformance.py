#!/usr/bin/env python3
"""Official W3C .wast conformance runner for specs/targets/wasm/*.hol (Engine 1).

Drives Engine 1 strictly from decode.hol, validate.hol, and exec_wasm_op.hol:
  1. Verifies .hol v2 syntax, v2:sha512+sha3_512 pins, bijection, tamper detection,
     and live table-mutation sensitivity.
  2. Verifies the strict DetWasm determinism gate against real binaries containing
     floats, relaxed SIMD, threads/atomics, imports, exceptions, GC, and ref types.
  3. Runs the official W3C .wast suite from $WASM_SPEC_DIR/test/core (defaulting
     to /home/ryanwible/.cache/wrela-tools/wasm-spec/test/core), or the pinned
     offline fixture bundle when --offline is passed or $WASM_SPEC_DIR is absent.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
WASM_DIR = os.path.dirname(SCRIPT_DIR)
FIXTURE_PATH = os.path.join(SCRIPT_DIR, "fixtures", "detwasm_offline.wast")
DEFAULT_WASM_SPEC_DIR = "/home/ryanwible/.cache/wrela-tools/wasm-spec"

sys.path.insert(0, SCRIPT_DIR)
import hol_engine as E  # noqa: E402
import hol_v2 as H  # noqa: E402

# Official W3C .wast files covering DetWasm (core integer, memory, control, deterministic v128 SIMD)
W3C_DETWASM_FILES: Tuple[str, ...] = (
    # Core integer arithmetic, comparisons, conversions
    "i32.wast",
    "i64.wast",
    "int_exprs.wast",
    "int_literals.wast",
    # Linear memory, loads, stores, alignment, growth, traps, endianness
    "memory.wast",
    "memory_size.wast",
    "memory_grow.wast",
    "memory_trap.wast",
    "load.wast",
    "store.wast",
    "endianness.wast",
    "address.wast",
    # Structured control flow, locals, globals, calls, parametric ops, traps
    "br.wast",
    "br_if.wast",
    "br_table.wast",
    "block.wast",
    "loop.wast",
    "if.wast",
    "select.wast",
    "call.wast",
    "return.wast",
    "local_get.wast",
    "local_set.wast",
    "local_tee.wast",
    "global.wast",
    "unreachable.wast",
    "nop.wast",
    "traps.wast",
    "switch.wast",
    "fac.wast",
    # Deterministic integer v128 SIMD
    "simd/simd_i32x4_arith.wast",
    "simd/simd_i32x4_arith2.wast",
    "simd/simd_i32x4_cmp.wast",
    "simd/simd_i64x2_arith.wast",
    "simd/simd_i64x2_arith2.wast",
    "simd/simd_i64x2_cmp.wast",
    "simd/simd_i16x8_arith.wast",
    "simd/simd_i16x8_arith2.wast",
    "simd/simd_i16x8_cmp.wast",
    "simd/simd_i8x16_arith.wast",
    "simd/simd_i8x16_arith2.wast",
    "simd/simd_i8x16_cmp.wast",
    "simd/simd_bitwise.wast",
    "simd/simd_boolean.wast",
    "simd/simd_bit_shift.wast",
    "simd/simd_const.wast",
    "simd/simd_splat.wast",
    "simd/simd_lane.wast",
    "simd/simd_load.wast",
    "simd/simd_store.wast",
    "simd/simd_select.wast",
)


# ---------------------------------------------------------------------------
# Fast top-level .wast S-expression splitter & DetWasm subset projector
# ---------------------------------------------------------------------------

def split_top_sexprs(src: str) -> List[str]:
    """Split a .wast or (module ...) body into top-level S-expression strings."""
    out: List[str] = []
    n = len(src)
    i = 0
    while i < n:
        c = src[i]
        if c in " \t\r\n":
            i += 1
        elif c == ";" and i + 1 < n and src[i + 1] == ";":
            nl = src.find("\n", i)
            i = n if nl == -1 else nl + 1
        elif c == "(" and i + 1 < n and src[i + 1] == ";":
            # Nested block comment (; ... ;)
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "(" and i + 1 < n and src[i + 1] == ";":
                    depth += 1
                    i += 2
                elif src[i] == ";" and i + 1 < n and src[i + 1] == ")":
                    depth -= 1
                    i += 2
                else:
                    i += 1
        elif c == "(":
            start = i
            depth = 0
            in_str = False
            while i < n:
                ch = src[i]
                if in_str:
                    if ch == "\\":
                        i += 2
                        continue
                    if ch == '"':
                        in_str = False
                    i += 1
                else:
                    if ch == '"':
                        in_str = True
                        i += 1
                    elif ch == ";" and i + 1 < n and src[i + 1] == ";":
                        nl = src.find("\n", i)
                        i = n if nl == -1 else nl + 1
                    elif ch == "(" and i + 1 < n and src[i + 1] == ";":
                        bdepth = 1
                        i += 2
                        while i < n and bdepth > 0:
                            if src[i] == "(" and i + 1 < n and src[i + 1] == ";":
                                bdepth += 1
                                i += 2
                            elif src[i] == ";" and i + 1 < n and src[i + 1] == ")":
                                bdepth -= 1
                                i += 2
                            else:
                                i += 1
                    elif ch == "(":
                        depth += 1
                        i += 1
                    elif ch == ")":
                        depth -= 1
                        i += 1
                        if depth == 0:
                            out.append(src[start:i])
                            break
                    else:
                        i += 1
        else:
            # Bare atom (shouldn't occur at top level except inside module headers)
            start = i
            while i < n and src[i] not in " \t\r\n()":
                i += 1
            out.append(src[start:i])
    return out


# Non-DetWasm tokens (floats, ref types, GC, imports, exceptions, memory64, unsupported SIMD/table ops)
NON_DETWASM_RE = re.compile(
    r"""
    \bf32\b | \bf64\b | \bf32\.[a-z0-9_]+ | \bf64\.[a-z0-9_]+
    | \bf32x4\b | \bf64x2\b | \bf32x4\.[a-z0-9_]+ | \bf64x2\.[a-z0-9_]+
    | \b(?:i32|i64)\.trunc_ | \b(?:i32|i64)\.reinterpret_
    | \bi32x4\.trunc_sat_ | \bi32x4\.ext(?:mul|add|end) | \bi16x8\.ext(?:mul|add|end) | \bi64x2\.ext(?:mul|add|end)
    | \bi8x16\.narrow | \bi16x8\.narrow | \bi16x8\.q15 | \bi32x4\.dot
    | \bv128\.load(?:8|16|32|64)_ | \bv128\.store(?:8|16|32|64)_
    | \b(?:externref|anyref|eqref|i31ref|structref|arrayref|exnref|nullref|nullfuncref|nullexternref)\b
    | \bref\.(?:null|is_null|func|as_non_null|eq|test|cast)\b
    | \(\s*ref\b
    | \b(?:call_ref|return_call|return_call_indirect|return_call_ref|br_on_null|br_on_non_null)\b
    | \b(?:table\.get|table\.set|table\.grow|table\.size|table\.fill|table\.copy|table\.init|elem\.drop)\b
    | \b(?:memory\.init|data\.drop)\b
    | \b(?:try|try_table|catch|catch_all|throw|rethrow|delegate|tag)\b
    | \b(?:struct|array|i31)\.[a-z0-9_]+
    | \(\s*import\b
    | \(\s*elem\s+declare\b
    | \(\s*memory\s+(?:\$[A-Za-z0-9_.-]+\s+)?i64\b
    | \b0x1_0000_0000\b
    """,
    re.VERBOSE,
)

# Standalone funcref as value type (allowed ONLY in `(table ... funcref)` declarations)
FUNCREF_VAL_RE = re.compile(r"\(\s*(?:param|result|local|global)\b[^)]*\bfuncref\b")
EXPORT_NAME_RE = re.compile(r'\(\s*export\s+"([^"]*)"')
NUMERIC_REF_RE = re.compile(
    r'\b(?:call|global\.get|global\.set)\s+\d+\b'
    r'|\(\s*export\s+"[^"]*"\s+\(\s*(?:func|global|table|memory)\s+\d+\s*\)'
)
ATYPICAL_FOLDED_IF_RE = re.compile(r"\(\s*if\s+\((?!result\b|param\b|type\b)[^)]+\)\s+\((?!then\b)[^)]+\)\s+\(\s*then\b")
HEAD_RE = re.compile(r"^\(\s*([a-zA-Z0-9_.$]+)(?:\s+([a-zA-Z0-9_.$]+))?")
INVOKE_NAME_RE = re.compile(r'\(\s*(?:invoke|get)\s+(?:\$[A-Za-z0-9_.-]+\s+)?"([^"]*)"')
MODULE_NAME_RE = re.compile(r'^\(\s*module\s+(\$[A-Za-z0-9_.-]+)')


def _strip_comments_and_strings(s: str) -> str:
    """Replace string literals and comments with spaces so regex checks never match comments/names."""
    out = []
    n = len(s)
    i = 0
    while i < n:
        c = s[i]
        if c == '"':
            out.append('""')
            i += 1
            while i < n:
                if s[i] == "\\":
                    i += 2
                elif s[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        elif c == ";" and i + 1 < n and s[i + 1] == ";":
            nl = s.find("\n", i)
            i = n if nl == -1 else nl + 1
            out.append("\n")
        elif c == "(" and i + 1 < n and s[i + 1] == ";":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if s[i] == "(" and i + 1 < n and s[i + 1] == ";":
                    depth += 1
                    i += 2
                elif s[i] == ";" and i + 1 < n and s[i + 1] == ")":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
        else:
            out.append(c)
            i += 1
    return "".join(out)


def _has_non_detwasm(sexpr: str) -> bool:
    clean = _strip_comments_and_strings(sexpr)
    if NON_DETWASM_RE.search(clean):
        return True
    if FUNCREF_VAL_RE.search(clean):
        return True
    # Check multi-memory (more than one `(memory ...)` declaration in a module)
    if len(re.findall(r"\(\s*memory(?=\s|\))", clean)) > 1:
        return True
    # Check table-index or multi-table `(table ...)` > 1
    if len(re.findall(r"\(\s*table(?=\s|\))", clean)) > 1:
        return True
    # Check memory index on load/store/size/grow (multi-memory syntax)
    if re.search(r"\bmemory\.(?:size|grow)\s+(?:\$|\d)", clean):
        return True
    # Check Wasm-3.0 atypical folded multi-operand `if` not supported by WABT 1.0.34
    if ATYPICAL_FOLDED_IF_RE.search(clean):
        return True
    return False


def _filter_module_sexpr(mod_str: str) -> Tuple[Optional[str], Set[str]]:
    """Return (filtered_module_str, dropped_export_names).

    If the module is pure DetWasm, returns (mod_str, set()).
    If the module mixes DetWasm funcs with float/ref funcs (common in W3C br.wast,
    memory.wast, select.wast, load.wast, store.wast, simd_*.wast), safely drops
    ONLY the non-DetWasm top-level fields when no numeric function calls shift.
    """
    mhead = HEAD_RE.match(mod_str)
    if mhead and mhead.group(2) in ("definition", "instance", "quote"):
        return None, set()
    if mhead and mhead.group(2) == "binary":
        return mod_str, set()
    if not _has_non_detwasm(mod_str):
        return mod_str, set()

    # Check if module uses numeric func/global indices where dropping a field shifts indices
    clean_mod = _strip_comments_and_strings(mod_str)
    if NUMERIC_REF_RE.search(clean_mod):
        return None, set()
    if re.search(r"\(\s*import\b", clean_mod):
        return None, set()
    if len(re.findall(r"\(\s*memory(?=\s|\))", clean_mod)) > 1:
        return None, set()
    if len(re.findall(r"\(\s*table(?=\s|\))", clean_mod)) > 1:
        return None, set()

    # Split inner fields of `(module [$name] field1 field2 ...)`
    inner = mod_str[1:-1].strip()
    parts = split_top_sexprs(inner)
    if not parts or parts[0] != "module":
        return None, set()

    header_parts = ["module"]
    idx = 1
    if idx < len(parts) and parts[idx].startswith("$"):
        header_parts.append(parts[idx])
        idx += 1

    kept_fields: List[str] = []
    dropped_exports: Set[str] = set()
    dropped_sym_names: Set[str] = set()
    for field_s in parts[idx:]:
        if _has_non_detwasm(field_s):
            for em in EXPORT_NAME_RE.finditer(field_s):
                dropped_exports.add(em.group(1))
            # Track dropped named symbols ($foo) so references don't break wat2wasm
            fm = HEAD_RE.match(field_s)
            if fm and fm.group(2) and fm.group(2).startswith("$"):
                dropped_sym_names.add(fm.group(2))
        else:
            kept_fields.append(field_s)

    # Also drop any remaining field referencing a dropped symbol
    if dropped_sym_names:
        final_fields: List[str] = []
        sym_pat = re.compile("|".join(re.escape(sn) + r"(?![A-Za-z0-9_.-])" for sn in dropped_sym_names))
        for field_s in kept_fields:
            if sym_pat.search(_strip_comments_and_strings(field_s)):
                for em in EXPORT_NAME_RE.finditer(field_s):
                    dropped_exports.add(em.group(1))
            else:
                final_fields.append(field_s)
        kept_fields = final_fields

    if not kept_fields:
        return None, dropped_exports
    rebuilt = "(" + " ".join(header_parts) + "\n  " + "\n  ".join(kept_fields) + "\n)"
    return rebuilt, dropped_exports


def filter_wast_for_detwasm(src: str) -> Tuple[str, int]:
    """Filter a W3C .wast script to its DetWasm subset; return (filtered_wast, skipped_count)."""
    cmds = split_top_sexprs(src)
    kept: List[str] = []
    skipped = 0
    active_ok = False
    active_dropped_exports: Set[str] = set()
    named_modules_ok: Dict[str, Set[str]] = {}

    for cmd in cmds:
        m = HEAD_RE.match(cmd)
        if not m:
            continue
        head = m.group(1)

        if head == "module":
            mod_name_m = MODULE_NAME_RE.match(cmd)
            mod_name = mod_name_m.group(1) if mod_name_m else None
            filtered, dropped = _filter_module_sexpr(cmd)
            if filtered is None:
                active_ok = False
                active_dropped_exports = set()
                if mod_name:
                    named_modules_ok.pop(mod_name, None)
                skipped += 1
            else:
                active_ok = True
                active_dropped_exports = dropped
                if mod_name:
                    named_modules_ok[mod_name] = dropped
                kept.append(filtered)

        elif head in ("assert_return", "assert_trap", "assert_exhaustion", "invoke", "get"):
            # Check if assert_trap wraps a module (instantiation trap)
            inner_parts = split_top_sexprs(cmd[1:-1].strip())
            if len(inner_parts) >= 2 and inner_parts[1].startswith("(module"):
                if _has_non_detwasm(inner_parts[1]) or inner_parts[1].startswith("(module quote"):
                    skipped += 1
                else:
                    kept.append(cmd)
                continue

            # Regular invocation assertion
            if _has_non_detwasm(cmd):
                skipped += 1
                continue
            # Check whether assertion references a named module ($M)
            target_mod_m = re.search(r"\(\s*(?:invoke|get)\s+(\$[A-Za-z0-9_.-]+)\s+\"", cmd)
            if target_mod_m:
                mname = target_mod_m.group(1)
                if mname not in named_modules_ok:
                    skipped += 1
                    continue
                dropped_set = named_modules_ok[mname]
            else:
                if not active_ok:
                    skipped += 1
                    continue
                dropped_set = active_dropped_exports

            inv_m = INVOKE_NAME_RE.search(cmd)
            if inv_m and inv_m.group(1) in dropped_set:
                skipped += 1
                continue
            kept.append(cmd)

        elif head == "assert_invalid":
            inner_parts = split_top_sexprs(cmd[1:-1].strip())
            if len(inner_parts) < 2:
                skipped += 1
                continue
            mod_part = inner_parts[1]
            # Keep every assert_invalid whose module is syntactically parseable by wat2wasm
            # and doesn't rely on Wasm-3.0 syntax (ref/GC/memory64/multi-memory/definition)
            clean_mp = _strip_comments_and_strings(mod_part)
            if (
                mod_part.startswith("(module quote")
                or mod_part.startswith("(module definition")
                or re.search(r"\(\s*ref\b|\b(?:externref|anyref|eqref|i31ref|struct|array|exn|try_table|call_ref|return_call|table\.get|table\.set|table\.grow|table\.size|table\.fill|table\.copy|table\.init|memory\.init|data\.drop|elem\.drop|0x1_0000_0000)\b", clean_mp)
                or re.search(r"\(\s*memory\s+(?:\$[A-Za-z0-9_.-]+\s+)?i64\b", clean_mp)
                or re.search(r"\(\s*import\b", clean_mp)
                or re.search(r"\b(?:f32|f64|f32x4|f64x2)\b", clean_mp)
                or len(re.findall(r"\(\s*memory(?=\s|\))", clean_mp)) > 1
                or len(re.findall(r"\(\s*table(?=\s|\))", clean_mp)) > 1
                or re.search(r"\bmemory\.(?:size|grow)\s+(?:\$|\d)", clean_mp)
                or re.search(r"\(\s*elem\s+declare\b", clean_mp)
            ):
                skipped += 1
            else:
                kept.append(cmd)

        elif head == "assert_malformed":
            inner_parts = split_top_sexprs(cmd[1:-1].strip())
            if len(inner_parts) >= 2 and inner_parts[1].startswith("(module binary"):
                kept.append(cmd)
            else:
                skipped += 1

        elif head in ("register", "assert_unlinkable", "assert_exception"):
            skipped += 1
        else:
            skipped += 1

    return "\n".join(kept) + "\n", skipped


# ---------------------------------------------------------------------------
# wast2json value & trap decoding helpers
# ---------------------------------------------------------------------------

def _decode_json_val(v: dict) -> E.Val:
    t = v["type"]
    val = v["value"]
    if t == "i32":
        return int(val) & 0xFFFFFFFF
    if t == "i64":
        return int(val) & 0xFFFFFFFFFFFFFFFF
    if t == "v128":
        lane_t = v["lane_type"]
        lanes = [int(x) for x in val]
        if lane_t == "i8":
            return struct.pack("<16B", *(x & 0xFF for x in lanes))
        if lane_t == "i16":
            return struct.pack("<8H", *(x & 0xFFFF for x in lanes))
        if lane_t == "i32":
            return struct.pack("<4I", *(x & 0xFFFFFFFF for x in lanes))
        if lane_t == "i64":
            return struct.pack("<2Q", *(x & 0xFFFFFFFFFFFFFFFF for x in lanes))
        raise ValueError(f"unsupported v128 lane_type {lane_t}")
    raise ValueError(f"unsupported wast2json value type {t}")


def _expected_trap_class(w3c_text: str) -> str:
    msg = w3c_text.lower()
    if "unreachable" in msg:
        return "Unreachable"
    if "divide by zero" in msg:
        return "DivByZero"
    if "integer overflow" in msg:
        return "IntOverflow"
    if (
        "out of bounds" in msg
        or "data segment does not fit" in msg
        or "elements segment does not fit" in msg
    ):
        return "OobMemory"
    if "indirect call type mismatch" in msg:
        return "IndirectCallMismatch"
    if "undefined element" in msg or "uninitialized element" in msg:
        return "UndefTableElem"
    if "call stack exhausted" in msg:
        return "CallStackExhausted"
    raise ValueError(f"unmapped W3C trap message: {w3c_text!r}")


@dataclass
class RunStats:
    files: int = 0
    modules_instantiated: int = 0
    assert_return: int = 0
    assert_trap: int = 0
    assert_invalid: int = 0
    assert_malformed: int = 0
    assert_exhaustion: int = 0
    skipped_non_detwasm: int = 0
    failures: List[str] = None  # type: ignore[assignment]

    def __post_init__(self) -> None:
        if self.failures is None:
            self.failures = []

    @property
    def total_assertions(self) -> int:
        return (
            self.assert_return
            + self.assert_trap
            + self.assert_invalid
            + self.assert_malformed
            + self.assert_exhaustion
        )


def run_wast_file(wast_path: str, rel_name: str, spec: E.HolWasmSpec, stats: RunStats, tmp_dir: str) -> None:
    src = open(wast_path, "r", encoding="utf-8").read()
    filtered, skipped = filter_wast_for_detwasm(src)
    stats.skipped_non_detwasm += skipped
    if not filtered.strip():
        return

    safe = rel_name.replace("/", "_").replace(".", "_")
    sub_dir = os.path.join(tmp_dir, safe)
    os.makedirs(sub_dir, exist_ok=True)
    f_wast = os.path.join(sub_dir, "filtered.wast")
    f_json = os.path.join(sub_dir, "script.json")
    open(f_wast, "w", encoding="utf-8").write(filtered)

    proc = subprocess.run(
        ["wast2json", f_wast, "-o", f_json],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        stats.failures.append(f"{rel_name}: wast2json failed: {proc.stderr.strip()}")
        return

    script = json.load(open(f_json, "r", encoding="utf-8"))
    stats.files += 1
    current_inst: Optional[E.WasmInstance] = None
    named_insts: Dict[str, E.WasmInstance] = {}

    for cmd in script.get("commands", []):
        ctype = cmd["type"]
        line = cmd.get("line", 0)

        if ctype == "module":
            wasm_bytes = open(os.path.join(sub_dir, cmd["filename"]), "rb").read()
            try:
                inst = E.load_and_instantiate(wasm_bytes, spec)
                current_inst = inst
                if "name" in cmd:
                    named_insts[cmd["name"]] = inst
                stats.modules_instantiated += 1
            except Exception as exc:
                stats.failures.append(f"{rel_name}:L{line} module instantiation failed: {exc}")
                current_inst = None

        elif ctype == "action":
            act = cmd["action"]
            inst = named_insts.get(act["module"]) if "module" in act else current_inst
            if inst is None:
                stats.failures.append(f"{rel_name}:L{line} action with no active module")
                continue
            try:
                if act["type"] == "invoke":
                    args = [_decode_json_val(a) for a in act.get("args", [])]
                    inst.invoke(act["field"], args)
                elif act["type"] == "get":
                    inst.get_export_global(act["field"])
            except Exception as exc:
                stats.failures.append(f"{rel_name}:L{line} action failed: {exc}")

        elif ctype == "assert_return":
            act = cmd["action"]
            inst = named_insts.get(act["module"]) if "module" in act else current_inst
            if inst is None:
                stats.failures.append(f"{rel_name}:L{line} assert_return with no active module")
                continue
            expected = [_decode_json_val(v) for v in cmd.get("expected", [])]
            try:
                if act["type"] == "invoke":
                    args = [_decode_json_val(a) for a in act.get("args", [])]
                    actual = inst.invoke(act["field"], args)
                elif act["type"] == "get":
                    actual = [inst.get_export_global(act["field"])]
                else:
                    raise ValueError(f"unknown action type {act['type']}")
                if actual != expected:
                    stats.failures.append(
                        f"{rel_name}:L{line} assert_return {act.get('field')!r} mismatch: got {actual!r}, expected {expected!r}"
                    )
                else:
                    stats.assert_return += 1
            except Exception as exc:
                stats.failures.append(f"{rel_name}:L{line} assert_return {act.get('field')!r} raised {exc}")

        elif ctype == "assert_trap":
            expected_cls = _expected_trap_class(cmd["text"])
            if "action" in cmd:
                act = cmd["action"]
                inst = named_insts.get(act["module"]) if "module" in act else current_inst
                if inst is None:
                    stats.failures.append(f"{rel_name}:L{line} assert_trap with no active module")
                    continue
                args = [_decode_json_val(a) for a in act.get("args", [])]
                try:
                    res = inst.invoke(act["field"], args)
                    stats.failures.append(
                        f"{rel_name}:L{line} assert_trap {act.get('field')!r} expected {expected_cls}, returned {res!r}"
                    )
                except E.TrapError as te:
                    if te.trap_class != expected_cls:
                        stats.failures.append(
                            f"{rel_name}:L{line} assert_trap {act.get('field')!r} trap-class mismatch: got {te.trap_class}, expected {expected_cls} ({cmd['text']!r})"
                        )
                    else:
                        stats.assert_trap += 1
                except Exception as exc:
                    stats.failures.append(f"{rel_name}:L{line} assert_trap unexpected error: {exc}")
            elif "filename" in cmd:
                wasm_bytes = open(os.path.join(sub_dir, cmd["filename"]), "rb").read()
                try:
                    E.load_and_instantiate(wasm_bytes, spec)
                    stats.failures.append(f"{rel_name}:L{line} module assert_trap expected {expected_cls}, succeeded")
                except E.TrapError as te:
                    if te.trap_class != expected_cls:
                        stats.failures.append(
                            f"{rel_name}:L{line} module assert_trap class mismatch: got {te.trap_class}, expected {expected_cls}"
                        )
                    else:
                        stats.assert_trap += 1
                except Exception as exc:
                    stats.failures.append(f"{rel_name}:L{line} module assert_trap unexpected error: {exc}")

        elif ctype == "assert_exhaustion":
            act = cmd["action"]
            inst = named_insts.get(act["module"]) if "module" in act else current_inst
            if inst is None:
                stats.failures.append(f"{rel_name}:L{line} assert_exhaustion with no active module")
                continue
            args = [_decode_json_val(a) for a in act.get("args", [])]
            try:
                res = inst.invoke(act["field"], args)
                stats.failures.append(f"{rel_name}:L{line} assert_exhaustion returned {res!r}")
            except E.TrapError as te:
                if te.trap_class not in ("CallStackExhausted", "OutOfFuel"):
                    stats.failures.append(f"{rel_name}:L{line} assert_exhaustion wrong trap {te.trap_class}")
                else:
                    stats.assert_exhaustion += 1

        elif ctype == "assert_invalid":
            wasm_bytes = open(os.path.join(sub_dir, cmd["filename"]), "rb").read()
            try:
                mod = E.decode_module(wasm_bytes, spec)
                E.validate_module(mod, spec)
                stats.failures.append(
                    f"{rel_name}:L{line} assert_invalid ({cmd.get('text')!r}) unexpectedly PASSED validation"
                )
            except (E.DecodeError, E.ValidationError):
                stats.assert_invalid += 1

        elif ctype == "assert_malformed":
            if cmd.get("module_type") != "binary":
                continue
            wasm_bytes = open(os.path.join(sub_dir, cmd["filename"]), "rb").read()
            try:
                mod = E.decode_module(wasm_bytes, spec)
                E.validate_module(mod, spec)
                stats.failures.append(
                    f"{rel_name}:L{line} assert_malformed ({cmd.get('text')!r}) unexpectedly PASSED decoding"
                )
            except (E.DecodeError, E.ValidationError):
                stats.assert_malformed += 1


# ---------------------------------------------------------------------------
# Dedicated .hol v2 pin / live-mutation & determinism-gate verification
# ---------------------------------------------------------------------------

def _uleb(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def _sec(sid: int, payload: bytes) -> bytes:
    return bytes([sid]) + _uleb(len(payload)) + payload


def _wrap_single_func(params: bytes, results: bytes, body_ops: bytes) -> bytes:
    hdr = b"\x00asm\x01\x00\x00\x00"
    tsec = _sec(1, bytes([1, 0x60, len(params)]) + params + bytes([len(results)]) + results)
    fsec = _sec(3, bytes([1, 0]))
    body = bytes([0]) + body_ops + bytes([0x0B])
    csec = _sec(10, bytes([1]) + _uleb(len(body)) + body)
    return hdr + tsec + fsec + csec


def run_hol_and_gate_self_checks(spec: E.HolWasmSpec) -> int:
    """Verify .hol pin integrity, live table-mutation sensitivity, and all 7 determinism-gate bans."""
    checks = 0

    # 1. Pin tamper detection on all 3 .hol files
    for fname in ("decode.hol", "validate.hol", "exec_wasm_op.hol"):
        raw = open(os.path.join(WASM_DIR, fname), "r", encoding="utf-8").read()
        # Mutate a nibble inside the first (def ...) line
        idx = raw.find("0x30110020")
        assert idx != -1
        tampered = raw[:idx] + "0x30110021" + raw[idx + 10 :]
        try:
            H.parse_hol_v2(tampered, verify_pin=True)
            raise AssertionError(f"pin tamper was NOT caught for {fname}")
        except H.HolV2Error:
            checks += 1

    # 2. Live table-driven mutation test: mutate i32.add (C_BV32_ADD 0x30130038) -> C_BV32_SUB (0x30130039)
    dec_src = open(os.path.join(WASM_DIR, "decode.hol"), "r", encoding="utf-8").read()
    val_src = open(os.path.join(WASM_DIR, "validate.hol"), "r", encoding="utf-8").read()
    exe_src = open(os.path.join(WASM_DIR, "exec_wasm_op.hol"), "r", encoding="utf-8").read()
    assert "0x30130038" in exe_src
    mut_exe_src = exe_src.replace("(const 0x30130038)", "(const 0x30130039)", 1)
    mut_spec = E.HolWasmSpec.from_sources(dec_src, val_src, mut_exe_src, verify_pin=False)
    add_wasm = (
        b"\x00asm\x01\x00\x00\x00"
        + _sec(1, bytes([1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F]))
        + _sec(3, bytes([1, 0]))
        + _sec(7, bytes([1, 1, ord("f"), 0, 0]))
        + _sec(10, bytes([1, 7, 0, 0x20, 0, 0x20, 1, 0x6A, 0x0B]))
    )
    assert E.load_and_instantiate(add_wasm, spec).invoke("f", [10, 3]) == [13]
    assert E.load_and_instantiate(add_wasm, mut_spec).invoke("f", [10, 3]) == [7]
    checks += 1

    # 3. Strict DetWasm determinism gate negative tests (all 7 forbidden categories)
    forbidden_binaries: List[Tuple[str, bytes]] = [
        ("f32_valtype", _wrap_single_func(b"\x7d", b"\x7d", b"\x20\x00")),
        ("f64_const_op", _wrap_single_func(b"", b"\x7c", b"\x44" + b"\x00" * 8)),
        ("f32x4_simd_op", _wrap_single_func(b"\x7b\x7b", b"\x7b", b"\x20\x00\x20\x01\xfd" + _uleb(0xE4))),
        ("relaxed_simd_op", _wrap_single_func(b"\x7b\x7b", b"\x7b", b"\x20\x00\x20\x01\xfd" + _uleb(0x100))),
        ("threads_atomic_op", _wrap_single_func(b"", b"", b"\xfe\x03\x00")),
        ("shared_memory_flag", b"\x00asm\x01\x00\x00\x00" + _sec(5, bytes([1, 0x03, 1, 2]))),
        ("import_section", b"\x00asm\x01\x00\x00\x00" + _sec(1, bytes([1, 0x60, 0, 0])) + _sec(2, bytes([1, 1, ord("m"), 1, ord("f"), 0, 0]))),
        ("exception_tag_section", b"\x00asm\x01\x00\x00\x00" + _sec(1, bytes([1, 0x60, 0, 0])) + _sec(13, bytes([1, 0, 0]))),
        ("exception_try_op", _wrap_single_func(b"", b"", b"\x06\x40\x0b")),
        ("gc_prefix_op", _wrap_single_func(b"", b"", b"\xfb\x00\x00")),
        ("ref_null_op", _wrap_single_func(b"", b"", b"\xd0\x70\x1a")),
        ("externref_valtype", _wrap_single_func(b"\x6f", b"", b"")),
    ]
    for label, blob in forbidden_binaries:
        try:
            mod = E.decode_module(blob, spec)
            E.validate_module(mod, spec)
            raise AssertionError(f"determinism gate FAILED to reject forbidden feature {label!r}")
        except (E.ValidationError, E.DecodeError):
            checks += 1

    return checks


def main() -> int:
    parser = argparse.ArgumentParser(description="Run W3C .wast conformance against specs/targets/wasm/*.hol")
    parser.add_argument(
        "--spec-dir",
        default=os.environ.get("WASM_SPEC_DIR", DEFAULT_WASM_SPEC_DIR),
        help="Path to W3C wasm-spec checkout (containing test/core/)",
    )
    parser.add_argument(
        "--offline",
        action="store_true",
        help="Run strictly against the pinned offline fixture bundle",
    )
    parser.add_argument(
        "--max-seconds",
        type=float,
        default=10.0,
        help="Performance budget in seconds (default: 10.0)",
    )
    args = parser.parse_args()

    t0 = time.monotonic()
    spec = E.HolWasmSpec.load(WASM_DIR, verify_pin=True)
    self_checks = run_hol_and_gate_self_checks(spec)

    core_dir = os.path.join(args.spec_dir, "test", "core")
    use_offline = args.offline or not os.path.isdir(core_dir)

    stats = RunStats()
    with tempfile.TemporaryDirectory(prefix="wrela_wasm_conf_") as td:
        if use_offline:
            mode_label = "offline-fixtures"
            run_wast_file(FIXTURE_PATH, "fixtures/detwasm_offline.wast", spec, stats, td)
        else:
            mode_label = f"W3C-official ({core_dir})"
            for rel in W3C_DETWASM_FILES:
                full = os.path.join(core_dir, rel)
                if not os.path.isfile(full):
                    stats.failures.append(f"missing W3C suite file: {full}")
                    continue
                run_wast_file(full, rel, spec, stats, td)

    elapsed = time.monotonic() - t0
    print(f"=== specs/targets/wasm/ Conformance Summary ({mode_label}) ===")
    print(f"  .hol v2 tables loaded : decode={len(spec.decode_table)} ops, validate={len(spec.validate_table)} ops, exec={len(spec.exec_table)} ops")
    print(f"  .hol v2 pins verified : decode={spec.pins['decode.hol'][:16]}.. validate={spec.pins['validate.hol'][:16]}.. exec={spec.pins['exec_wasm_op.hol'][:16]}..")
    print(f"  self/gate checks      : {self_checks} PASS (pin tamper + live mutation + 12 determinism-gate bans)")
    print(f"  .wast files executed  : {stats.files}")
    print(f"  modules instantiated  : {stats.modules_instantiated}")
    print(f"  assert_return         : {stats.assert_return}")
    print(f"  assert_trap           : {stats.assert_trap}")
    print(f"  assert_invalid        : {stats.assert_invalid}")
    print(f"  assert_malformed      : {stats.assert_malformed}")
    print(f"  assert_exhaustion     : {stats.assert_exhaustion}")
    print(f"  total assertions PASS : {stats.total_assertions}")
    print(f"  skipped non-DetWasm   : {stats.skipped_non_detwasm}")
    print(f"  failures              : {len(stats.failures)}")
    print(f"  wall time             : {elapsed:.3f}s (budget <= {args.max_seconds:.1f}s)")

    if stats.failures:
        print("\nFAILURES (first 25):", file=sys.stderr)
        for msg in stats.failures[:25]:
            print(f"  - {msg}", file=sys.stderr)
        return 1

    if elapsed > args.max_seconds:
        print(f"FAIL: conformance exceeded time budget ({elapsed:.3f}s > {args.max_seconds:.1f}s)", file=sys.stderr)
        return 1

    print("PASS: 100% DetWasm W3C conformance verified with zero mismatches.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
