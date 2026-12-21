"""Strict .hol v2 S-expression parser, canonical encoder, v2 pin verifier, and HOL-W checker.

Implements the locked .hol v2 specification from Stage 4 Milestone 2 ABI:
  - Types: 'k | bool | ind | (fun A B) | (T <ext_hex> A*)
  - Terms: (bvar i A) | (fvar id A) | (const <ext_hex> A*) | (app t u) | (lam A t)
  - Top-level forms:
      (def <ext_hex> <arity> <term>)
      (deftype <ext_hex> <arity> <abs_hex> <rep_hex> <wit_hex256>)
      (formula <name> <term>)
      (pin <256hex>)
  - Canonical binary encoding per §4.3, v2 dual digest = SHA-512 || SHA3-512 per §4.1.
"""

from __future__ import annotations

import hashlib
import struct
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple, Union

# ---------------------------------------------------------------------------
# Locked external ID constants (m2_locked_abi_spec.md §1.1 & §3.5)
# ---------------------------------------------------------------------------

TY_BOOL = 0
TY_FUN = 1
TY_IND = 2

CONST_EQ = 0
CONST_CHOICE = 1

# Locked kernel / byte-literal / foundational IDs (archive/theories/ at PR-47 ee20126)
C_BOOL_TRUE = 0x00000064   # holw_sdk::proof::C_TRUE (100)
C_BOOL_FALSE = 0x30000002  # archive/theories/src/logic.rs::C_FALSE

TY_PAIR = 0x30000022       # archive/theories/src/logic.rs::TY_PAIR
C_PAIR_MK = 0x30000025     # archive/theories/src/logic.rs::C_PAIR

TY_NAT = 0x30000104        # archive/theories/src/nat_list.rs::TY_NAT
C_NAT_ZERO = 0x30000107    # archive/theories/src/nat_list.rs::C_NAT_ZERO
C_NAT_SUC = 0x30000108     # archive/theories/src/nat_list.rs::C_NAT_SUC

TY_LIST = 0x30000123       # archive/theories/src/nat_list.rs::TY_LIST
C_LIST_NIL = 0x30000126    # archive/theories/src/nat_list.rs::C_NIL
C_LIST_CONS = 0x30000127   # archive/theories/src/nat_list.rs::C_CONS

TY_OPTION = 0x30030040     # archive/theories/src/godel_switch.rs::TY_OPTION

# Locked §3.5 reflection / byte-literal / Nat-byte primitives (chkvm.rs & prov_holw_v2.rs)
C_W32 = 0x30110013         # archive/theories/src/chkvm.rs::C_W32
C_NIB_BASE = 0x30110020    # 0x30110020..0x3011002f => nibbles 0..15 (prov_holw_v2.rs)
C_BNIL = 0x30120000        # archive/theories/src/prov_holw_v2.rs::C_BNIL
C_BCONS = 0x30120001       # archive/theories/src/prov_holw_v2.rs::C_BCONS
C_B8 = 0x30120002          # archive/theories/src/prov_holw_v2.rs::C_B8
C_NAT_ADD = 0x30120012     # archive/theories/src/prov_holw_v2.rs::C_NAT_ADD
C_NAT_MUL = 0x30120014     # archive/theories/src/prov_holw_v2.rs::C_NAT_MUL
C_BYTE_TO_NAT = 0x3012001E # archive/theories/src/prov_holw_v2.rs::C_BYTE_TO_NAT
C_NAT_OF_B8 = C_BYTE_TO_NAT
C_POW2_8 = 0x30120036      # archive/theories/src/prov_holw_v2.rs::C_POW2_8

# Proof combinators (archive/theories/src/proof_combinators.rs, 0x3016_xxxx)
TY_SUM = 0x30160010
TY_RESULT = TY_SUM
C_IS_SUM_REP = 0x30160011
C_ABS_SUM = 0x30160012
C_REP_SUM = 0x30160013
C_INL = 0x30160014
C_INR = 0x30160015
C_SUM_CASE = 0x30160016
C_FIX_LFP = 0x30160030
C_MONOTONE = 0x30160031

# Bitvector types & canonical ops (archive/theories/src/bv.rs, 0x3013_xxxx)
TY_BV8 = 0x30130010
TY_BV32 = 0x30130030
C_BV32_ADD = 0x30130038
C_BV32_SUB = 0x30130039
C_BV32_MUL = 0x3013003A
C_BV32_DIVU = 0x3013003B
C_BV32_MODU = 0x3013003C
C_BV32_AND = 0x3013003D
C_BV32_OR = 0x3013003E
C_BV32_XOR = 0x3013003F
C_BV32_SHL = 0x30130040
C_BV32_SHRU = 0x30130041
C_BV32_EQ = 0x30130042
C_BV32_LTU = 0x30130043

TY_BV64 = 0x30130050
C_BV64_ADD = 0x30130057
C_BV64_SUB = 0x30130058
C_BV64_MUL = 0x30130059
C_BV64_DIVU = 0x3013005A
C_BV64_MODU = 0x3013005B
C_BV64_AND = 0x3013005C
C_BV64_OR = 0x3013005D
C_BV64_XOR = 0x3013005E
C_BV64_SHL = 0x3013005F
C_BV64_SHRU = 0x30130060
C_BV64_EQ = 0x30130061
C_BV64_LTU = 0x30130062

TY_BV128 = 0x30130070
C_BV128_AND = 0x3013007C
C_BV128_OR = 0x3013007D
C_BV128_XOR = 0x3013007E

# LinMem type & canonical ops (archive/theories/src/linmem.rs, 0x3014_xxxx)
TY_LINMEM = 0x30140001
C_MEM_LOAD_U8 = 0x30140010
C_MEM_LOAD_LE4 = 0x30140011
C_MEM_LOAD_U32_LE = 0x30140012
C_MEM_LOAD_U64_LE = 0x30140013
C_MEM_STORE_U8 = 0x30140014
C_MEM_STORE_LE4 = 0x30140015
C_MEM_STORE_U32_LE = 0x30140016
C_MEM_STORE_U64_LE = 0x30140017
C_MEM_GROW_BOUNDED = 0x30140018

# Abstract VM combinators (archive/theories/src/abstract_vm.rs, 0x3017_0001..0006)
C_VM_STEP_N = 0x30170001
C_VM_IS_HALTED = 0x30170002
C_VM_STEP_HALTED = 0x30170003
C_VM_RUN_HALTED = 0x30170004
C_VM_STEP_COMPOSE = 0x30170005
C_VM_STEP_N_FN = 0x30170006

# DetWasm VM semantic types (0x3017_0100..0103, disjoint from abstract_vm.rs 0x3017_0001..0006)
TY_VMSTATE = 0x30170100
TY_VAL = 0x30170101
TY_TRAP = 0x30170102
TY_OUTCOME = 0x30170103

# Local conservative NAT_OF_U16 helper IDs defined in specs/targets/wasm/*.hol
WASM_NAT_OF_U16_IDS = frozenset((0x3019000F, 0x3019100F, 0x3019200F))

HOLFILE_DOMAIN_TAG = b"WRELA-V2-HOLFILE\x00"


# ---------------------------------------------------------------------------
# AST nodes
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TyVar:
    var_id: int


@dataclass(frozen=True)
class TyApp:
    ctor: int
    args: Tuple["HolType", ...] = ()


HolType = Union[TyVar, TyApp]


@dataclass(frozen=True)
class TmBVar:
    idx: int
    ty: HolType


@dataclass(frozen=True)
class TmFVar:
    var_id: int
    ty: HolType


@dataclass(frozen=True)
class TmConst:
    ext_id: int
    ty_args: Tuple[HolType, ...] = ()


@dataclass(frozen=True)
class TmApp:
    fn: "HolTerm"
    arg: "HolTerm"


@dataclass(frozen=True)
class TmLam:
    dom: HolType
    body: "HolTerm"


HolTerm = Union[TmBVar, TmFVar, TmConst, TmApp, TmLam]


@dataclass(frozen=True)
class DefForm:
    ext_id: int
    arity: int
    rhs: HolTerm


@dataclass(frozen=True)
class DefTypeForm:
    ext_id: int
    arity: int
    abs_ext: int
    rep_ext: int
    wit_hex: str


@dataclass(frozen=True)
class FormulaForm:
    name: str
    term: HolTerm


TopForm = Union[DefForm, DefTypeForm, FormulaForm]


@dataclass(frozen=True)
class HolFile:
    forms: Tuple[TopForm, ...]
    pin: str


class HolV2Error(ValueError):
    """Raised on any .hol v2 syntax, binder, typing, or pin violation."""


# ---------------------------------------------------------------------------
# Type helpers
# ---------------------------------------------------------------------------

T_BOOL = TyApp(TY_BOOL, ())
T_IND = TyApp(TY_IND, ())
T_NAT = TyApp(TY_NAT, ())


def t_fun(a: HolType, b: HolType) -> HolType:
    return TyApp(TY_FUN, (a, b))


def t_pair(a: HolType, b: HolType) -> HolType:
    return TyApp(TY_PAIR, (a, b))


def t_list(a: HolType) -> HolType:
    return TyApp(TY_LIST, (a,))


def t_res(a: HolType, b: HolType) -> HolType:
    return TyApp(TY_RESULT, (a, b))


# Exact compound type aliases matching archive/theories/src/{prov_holw_v2,chkvm}.rs
T_NIB = t_pair(t_pair(T_BOOL, T_BOOL), t_pair(T_BOOL, T_BOOL))
T_BYTE = t_pair(T_NIB, T_NIB)
T_BYTES = t_list(T_BYTE)
T_WORD32 = t_pair(t_pair(T_BYTE, T_BYTE), t_pair(T_BYTE, T_BYTE))

T_BV8 = TyApp(TY_BV8, ())
T_BV32 = TyApp(TY_BV32, ())
T_BV64 = TyApp(TY_BV64, ())
T_BV128 = TyApp(TY_BV128, ())
T_LINMEM = TyApp(TY_LINMEM, ())
T_VMSTATE = TyApp(TY_VMSTATE, ())
T_VAL = TyApp(TY_VAL, ())
T_TRAP = TyApp(TY_TRAP, ())
T_OUTCOME = TyApp(TY_OUTCOME, ())

T_VMOPSEM = t_fun(T_VMSTATE, T_OUTCOME)


def subst_ty(ty: HolType, mapping: Sequence[HolType]) -> HolType:
    if isinstance(ty, TyVar):
        if ty.var_id >= len(mapping):
            raise HolV2Error(f"type variable '{ty.var_id} out of arity {len(mapping)}")
        return mapping[ty.var_id]
    return TyApp(ty.ctor, tuple(subst_ty(a, mapping) for a in ty.args))


# ---------------------------------------------------------------------------
# Canonical printing (§5.6 round-trip)
# ---------------------------------------------------------------------------

def fmt_hex32(val: int) -> str:
    return f"0x{val:08x}"


def print_type(ty: HolType) -> str:
    if isinstance(ty, TyVar):
        return f"'{ty.var_id}"
    if ty.ctor == TY_BOOL and not ty.args:
        return "bool"
    if ty.ctor == TY_IND and not ty.args:
        return "ind"
    if ty.ctor == TY_FUN and len(ty.args) == 2:
        return f"(fun {print_type(ty.args[0])} {print_type(ty.args[1])})"
    if ty.args:
        args_s = " ".join(print_type(a) for a in ty.args)
        return f"(T {fmt_hex32(ty.ctor)} {args_s})"
    return f"(T {fmt_hex32(ty.ctor)})"


def print_term(tm: HolTerm) -> str:
    if isinstance(tm, TmBVar):
        return f"(bvar {tm.idx} {print_type(tm.ty)})"
    if isinstance(tm, TmFVar):
        return f"(fvar {tm.var_id} {print_type(tm.ty)})"
    if isinstance(tm, TmConst):
        if tm.ty_args:
            args_s = " ".join(print_type(a) for a in tm.ty_args)
            return f"(const {fmt_hex32(tm.ext_id)} {args_s})"
        return f"(const {fmt_hex32(tm.ext_id)})"
    if isinstance(tm, TmApp):
        return f"(app {print_term(tm.fn)} {print_term(tm.arg)})"
    if isinstance(tm, TmLam):
        return f"(lam {print_type(tm.dom)} {print_term(tm.body)})"
    raise HolV2Error(f"unknown term node: {tm!r}")


def print_form(form: TopForm) -> str:
    if isinstance(form, DefForm):
        return f"(def {fmt_hex32(form.ext_id)} {form.arity} {print_term(form.rhs)})"
    if isinstance(form, DefTypeForm):
        return (
            f"(deftype {fmt_hex32(form.ext_id)} {form.arity} "
            f"{fmt_hex32(form.abs_ext)} {fmt_hex32(form.rep_ext)} {form.wit_hex})"
        )
    if isinstance(form, FormulaForm):
        return f"(formula {form.name} {print_term(form.term)})"
    raise HolV2Error(f"unknown top-level form: {form!r}")


def print_hol_file(hf: HolFile) -> str:
    lines = [print_form(f) for f in hf.forms]
    lines.append(f"(pin {hf.pin})")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Canonical binary encoding (§4.3) and v2 dual-family pin (§4.1 / §5.6)
# ---------------------------------------------------------------------------

def canon_type(ty: HolType, out: bytearray) -> None:
    if isinstance(ty, TyVar):
        out.append(0x00)
        out.extend(struct.pack("<H", ty.var_id))
    else:
        out.append(0x01)
        out.extend(struct.pack("<IH", ty.ctor, len(ty.args)))
        for a in ty.args:
            canon_type(a, out)


def canon_term(tm: HolTerm, out: bytearray) -> None:
    stack: List[Tuple[int, object]] = [(0, tm)]
    while stack:
        kind, obj = stack.pop()
        if kind == 1:
            canon_type(obj, out)  # type: ignore[arg-type]
            continue
        node: HolTerm = obj  # type: ignore[assignment]
        if isinstance(node, TmBVar):
            out.append(0x10)
            out.extend(struct.pack("<I", node.idx))
            canon_type(node.ty, out)
        elif isinstance(node, TmFVar):
            out.append(0x11)
            out.extend(struct.pack("<I", node.var_id))
            canon_type(node.ty, out)
        elif isinstance(node, TmConst):
            out.append(0x12)
            out.extend(struct.pack("<IH", node.ext_id, len(node.ty_args)))
            for a in node.ty_args:
                canon_type(a, out)
        elif isinstance(node, TmApp):
            out.append(0x13)
            stack.append((0, node.arg))
            stack.append((0, node.fn))
        elif isinstance(node, TmLam):
            out.append(0x14)
            stack.append((0, node.body))
            stack.append((1, node.dom))
        else:
            raise HolV2Error(f"cannot canonical-encode {node!r}")


def compute_hol_pin(forms: Sequence[TopForm]) -> str:
    payload = bytearray(HOLFILE_DOMAIN_TAG)
    payload.extend(struct.pack("<I", len(forms)))
    for f in forms:
        if isinstance(f, DefForm):
            payload.append(0x01)
            payload.extend(struct.pack("<IH", f.ext_id, f.arity))
            canon_term(f.rhs, payload)
        elif isinstance(f, DefTypeForm):
            payload.append(0x02)
            payload.extend(struct.pack("<IHII", f.ext_id, f.arity, f.abs_ext, f.rep_ext))
            payload.extend(bytes.fromhex(f.wit_hex))
        elif isinstance(f, FormulaForm):
            nb = f.name.encode("utf-8")
            payload.append(0x03)
            payload.extend(struct.pack("<I", len(nb)))
            payload.extend(nb)
            canon_term(f.term, payload)
        else:
            raise HolV2Error(f"unsupported form in pin computation: {f!r}")
    h512 = hashlib.sha512(payload).hexdigest()
    h3 = hashlib.sha3_512(payload).hexdigest()
    return h512 + h3


# ---------------------------------------------------------------------------
# Strict S-expression tokenizer & parser (ignores ; comments completely)
# ---------------------------------------------------------------------------

def _tokenize(src: str) -> List[str]:
    tokens: List[str] = []
    n = len(src)
    i = 0
    while i < n:
        c = src[i]
        if c in " \t\r\n":
            i += 1
        elif c == ";":
            nl = src.find("\n", i)
            if nl == -1:
                break
            i = nl + 1
        elif c == "(" or c == ")":
            tokens.append(c)
            i += 1
        else:
            j = i
            while j < n and src[j] not in " \t\r\n();":
                j += 1
            tokens.append(src[i:j])
            i = j
    return tokens


def _parse_sexprs(tokens: List[str]) -> List[object]:
    stack: List[List[object]] = [[]]
    for tok in tokens:
        if tok == "(":
            lst: List[object] = []
            stack[-1].append(lst)
            stack.append(lst)
        elif tok == ")":
            if len(stack) == 1:
                raise HolV2Error("unmatched closing parenthesis")
            stack.pop()
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise HolV2Error("unclosed parenthesis in .hol v2 file")
    return stack[0]


def _parse_hex32(tok: object) -> int:
    if not isinstance(tok, str) or len(tok) != 10 or not tok.startswith("0x"):
        raise HolV2Error(f"expected 0xXXXXXXXX hex32, got {tok!r}")
    if tok != tok.lower():
        raise HolV2Error(f"hex32 must be lowercase: {tok!r}")
    try:
        return int(tok[2:], 16)
    except ValueError as e:
        raise HolV2Error(f"invalid hex32: {tok!r}") from e


def _parse_uint(tok: object, max_val: int) -> int:
    if not isinstance(tok, str) or not tok.isdigit():
        raise HolV2Error(f"expected unsigned int, got {tok!r}")
    v = int(tok, 10)
    if v < 0 or v > max_val:
        raise HolV2Error(f"integer {v} out of range [0, {max_val}]")
    return v


def _parse_hex256(tok: object) -> str:
    if not isinstance(tok, str) or len(tok) != 256 or tok != tok.lower():
        raise HolV2Error(f"expected 256 lowercase hex chars, got length {len(tok) if isinstance(tok, str) else 'non-str'}")
    try:
        bytes.fromhex(tok)
    except ValueError as e:
        raise HolV2Error("invalid hex256 digest") from e
    return tok


def _parse_type(sx: object) -> HolType:
    if isinstance(sx, str):
        if sx == "bool":
            return T_BOOL
        if sx == "ind":
            return T_IND
        if sx.startswith("'") and sx[1:].isdigit():
            vid = int(sx[1:], 10)
            if vid > 0xFFFF:
                raise HolV2Error(f"tyvar out of range: {sx}")
            return TyVar(vid)
        raise HolV2Error(f"invalid type atom: {sx!r}")
    if not isinstance(sx, list) or not sx:
        raise HolV2Error(f"invalid type form: {sx!r}")
    head = sx[0]
    if head == "fun":
        if len(sx) != 3:
            raise HolV2Error(f"(fun ...) expects 2 args, got {len(sx) - 1}")
        return TyApp(TY_FUN, (_parse_type(sx[1]), _parse_type(sx[2])))
    if head == "T":
        if len(sx) < 2:
            raise HolV2Error("(T ...) expects ctor ext_hex")
        ctor = _parse_hex32(sx[1])
        args = tuple(_parse_type(a) for a in sx[2:])
        return TyApp(ctor, args)
    raise HolV2Error(f"unknown type head: {head!r}")


def _parse_term(sx: object) -> HolTerm:
    if not isinstance(sx, list) or not sx:
        raise HolV2Error(f"expected term S-expression, got {sx!r}")
    head = sx[0]
    if head == "bvar":
        if len(sx) != 3:
            raise HolV2Error("(bvar idx ty) expects 2 args")
        return TmBVar(_parse_uint(sx[1], 0xFFFFFFFF), _parse_type(sx[2]))
    if head == "fvar":
        if len(sx) != 3:
            raise HolV2Error("(fvar id ty) expects 2 args")
        return TmFVar(_parse_uint(sx[1], 0xFFFFFFFF), _parse_type(sx[2]))
    if head == "const":
        if len(sx) < 2:
            raise HolV2Error("(const ext_hex ty*) expects ext_hex")
        ext_id = _parse_hex32(sx[1])
        ty_args = tuple(_parse_type(a) for a in sx[2:])
        return TmConst(ext_id, ty_args)
    if head == "app":
        if len(sx) != 3:
            raise HolV2Error("(app fn arg) expects 2 args")
        return TmApp(_parse_term(sx[1]), _parse_term(sx[2]))
    if head == "lam":
        if len(sx) != 3:
            raise HolV2Error("(lam dom body) expects 2 args")
        return TmLam(_parse_type(sx[1]), _parse_term(sx[2]))
    raise HolV2Error(f"unknown term head: {head!r}")


def parse_hol_v2(src: str, *, verify_pin: bool = True) -> HolFile:
    """Parse a .hol v2 file, optionally checking its v2:sha512+sha3_512 pin."""
    exprs = _parse_sexprs(_tokenize(src))
    if not exprs:
        raise HolV2Error("empty .hol v2 file")
    forms: List[TopForm] = []
    pin: Optional[str] = None
    for idx, sx in enumerate(exprs):
        if not isinstance(sx, list) or not sx:
            raise HolV2Error(f"invalid top-level form at index {idx}")
        head = sx[0]
        if head == "pin":
            if idx != len(exprs) - 1 or len(sx) != 2:
                raise HolV2Error("(pin <256hex>) must be the final 1-argument top-level form")
            pin = _parse_hex256(sx[1])
        elif head == "def":
            if len(sx) != 4:
                raise HolV2Error("(def ext arity term) expects 3 args")
            forms.append(DefForm(_parse_hex32(sx[1]), _parse_uint(sx[2], 64), _parse_term(sx[3])))
        elif head == "deftype":
            if len(sx) != 6:
                raise HolV2Error("(deftype ext arity abs rep wit) expects 5 args")
            forms.append(
                DefTypeForm(
                    _parse_hex32(sx[1]),
                    _parse_uint(sx[2], 64),
                    _parse_hex32(sx[3]),
                    _parse_hex32(sx[4]),
                    _parse_hex256(sx[5]),
                )
            )
        elif head == "formula":
            if len(sx) != 3 or not isinstance(sx[1], str):
                raise HolV2Error("(formula name term) expects 2 args")
            forms.append(FormulaForm(sx[1], _parse_term(sx[2])))
        else:
            raise HolV2Error(f"forbidden/unknown top-level form {head!r} (axioms are forbidden in specs/)")
    if pin is None:
        raise HolV2Error("missing final (pin <256hex>) form")
    hf = HolFile(tuple(forms), pin)
    if verify_pin:
        expected = compute_hol_pin(hf.forms)
        if hf.pin != expected:
            raise HolV2Error(f"v2 pin mismatch: file has {hf.pin[:24]}..., expected {expected[:24]}...")
    return hf


# ---------------------------------------------------------------------------
# HOL-W binder-consistency, closure, and type checking (m2_locked_abi_spec §1.5)
# ---------------------------------------------------------------------------

def check_closed_and_typed(
    term: HolTerm,
    arity: int,
    const_sigs: Dict[int, Tuple[int, HolType]],
) -> HolType:
    """Verify term has 0 fvars, bvar_depth == 0, consistent binders, and valid HOL-W type."""
    def check_ty_arity(ty: HolType) -> None:
        if isinstance(ty, TyVar):
            if ty.var_id >= arity:
                raise HolV2Error(f"type variable '{ty.var_id} >= arity {arity}")
        else:
            for a in ty.args:
                check_ty_arity(a)

    def infer(node: HolTerm, env: List[HolType]) -> HolType:
        if isinstance(node, TmFVar):
            raise HolV2Error(f"DefConst RHS must not contain free variable fvar({node.var_id})")
        if isinstance(node, TmBVar):
            check_ty_arity(node.ty)
            if node.idx >= len(env):
                raise HolV2Error(f"dangling bvar({node.idx}) at depth {len(env)}")
            bound_ty = env[len(env) - 1 - node.idx]
            if bound_ty != node.ty:
                raise HolV2Error(f"binder type mismatch on bvar({node.idx}): {node.ty} != {bound_ty}")
            return node.ty
        if isinstance(node, TmConst):
            for a in node.ty_args:
                check_ty_arity(a)
            if node.ext_id not in const_sigs:
                raise HolV2Error(f"unknown constant {fmt_hex32(node.ext_id)}")
            c_arity, c_ty = const_sigs[node.ext_id]
            if len(node.ty_args) != c_arity:
                raise HolV2Error(
                    f"const {fmt_hex32(node.ext_id)} arity mismatch: got {len(node.ty_args)}, expected {c_arity}"
                )
            return subst_ty(c_ty, node.ty_args) if c_arity else c_ty
        if isinstance(node, TmApp):
            tf = infer(node.fn, env)
            ta = infer(node.arg, env)
            if not (isinstance(tf, TyApp) and tf.ctor == TY_FUN and len(tf.args) == 2):
                raise HolV2Error(f"application of non-function type {print_type(tf)}")
            if tf.args[0] != ta:
                raise HolV2Error(
                    f"application arg type mismatch: expected {print_type(tf.args[0])}, got {print_type(ta)}"
                )
            return tf.args[1]
        if isinstance(node, TmLam):
            check_ty_arity(node.dom)
            env.append(node.dom)
            rt = infer(node.body, env)
            env.pop()
            return t_fun(node.dom, rt)
        raise HolV2Error(f"unknown node: {node!r}")

    return infer(term, [])


# ---------------------------------------------------------------------------
# Term constructors & decoders for table-driven execution
# ---------------------------------------------------------------------------

def mk_nib(n: int) -> HolTerm:
    assert 0 <= n <= 15
    return TmConst(C_NIB_BASE + n)


def mk_byte(b: int) -> HolTerm:
    assert 0 <= b <= 0xFF
    return TmApp(TmApp(TmConst(C_B8), mk_nib(b & 0xF)), mk_nib((b >> 4) & 0xF))


def mk_nat_of_u16_rhs() -> HolTerm:
    """Conservative 0x07 definition of Byte -> Byte -> Nat from prov_holw_v2.rs primitives."""
    lo_nat = TmApp(TmConst(C_BYTE_TO_NAT), TmBVar(1, T_BYTE))
    hi_nat = TmApp(TmConst(C_BYTE_TO_NAT), TmBVar(0, T_BYTE))
    hi_scaled = TmApp(TmApp(TmConst(C_NAT_MUL), TmConst(C_POW2_8)), hi_nat)
    return TmLam(T_BYTE, TmLam(T_BYTE, TmApp(TmApp(TmConst(C_NAT_ADD), lo_nat), hi_scaled)))


def mk_u16(v: int, u16_const_id: int = 0x3019000F) -> HolTerm:
    assert 0 <= v <= 0xFFFF
    return TmApp(TmApp(TmConst(u16_const_id), mk_byte(v & 0xFF)), mk_byte((v >> 8) & 0xFF))


def mk_bytes(bs: bytes) -> HolTerm:
    acc: HolTerm = TmConst(C_BNIL)
    for b in reversed(bs):
        acc = TmApp(TmApp(TmConst(C_BCONS), mk_byte(b)), acc)
    return acc


def mk_bool(v: bool) -> HolTerm:
    return TmConst(C_BOOL_TRUE if v else C_BOOL_FALSE)


def mk_list(elem_ty: HolType, items: Sequence[HolTerm]) -> HolTerm:
    acc: HolTerm = TmConst(C_LIST_NIL, (elem_ty,))
    cons = TmConst(C_LIST_CONS, (elem_ty,))
    for item in reversed(items):
        acc = TmApp(TmApp(cons, item), acc)
    return acc


def mk_pair(a_ty: HolType, b_ty: HolType, a: HolTerm, b: HolTerm) -> HolTerm:
    return TmApp(TmApp(TmConst(C_PAIR_MK, (a_ty, b_ty)), a), b)


def unfold_app(tm: HolTerm) -> Tuple[HolTerm, List[HolTerm]]:
    args: List[HolTerm] = []
    cur = tm
    while isinstance(cur, TmApp):
        args.append(cur.arg)
        cur = cur.fn
    args.reverse()
    return cur, args


def decode_nib(tm: HolTerm) -> int:
    if isinstance(tm, TmConst) and C_NIB_BASE <= tm.ext_id <= C_NIB_BASE + 15:
        return tm.ext_id - C_NIB_BASE
    raise HolV2Error(f"expected C_NIB_k, got {print_term(tm)}")


def decode_byte(tm: HolTerm) -> int:
    head, args = unfold_app(tm)
    if isinstance(head, TmConst) and head.ext_id == C_B8 and len(args) == 2:
        lo = decode_nib(args[0])
        hi = decode_nib(args[1])
        return lo | (hi << 4)
    raise HolV2Error(f"expected C_B8(lo, hi), got {print_term(tm)}")


def decode_u16(tm: HolTerm, u16_const_ids: Sequence[int] = ()) -> int:
    head, args = unfold_app(tm)
    allowed = u16_const_ids if u16_const_ids else WASM_NAT_OF_U16_IDS
    if isinstance(head, TmConst) and head.ext_id in allowed and len(args) == 2:
        lo = decode_byte(args[0])
        hi = decode_byte(args[1])
        return lo | (hi << 8)
    raise HolV2Error(f"expected NAT_OF_U16(lo, hi), got {print_term(tm)}")


def decode_bool(tm: HolTerm) -> bool:
    if isinstance(tm, TmConst):
        if tm.ext_id == C_BOOL_TRUE:
            return True
        if tm.ext_id == C_BOOL_FALSE:
            return False
    raise HolV2Error(f"expected BoolTrue/BoolFalse, got {print_term(tm)}")


def decode_bytes(tm: HolTerm) -> bytes:
    out = bytearray()
    cur = tm
    while True:
        if isinstance(cur, TmConst) and cur.ext_id == C_BNIL:
            return bytes(out)
        head, args = unfold_app(cur)
        if isinstance(head, TmConst) and head.ext_id == C_BCONS and len(args) == 2:
            out.append(decode_byte(args[0]))
            cur = args[1]
            continue
        raise HolV2Error(f"expected Bytes literal, got {print_term(cur)}")


def decode_list(tm: HolTerm) -> List[HolTerm]:
    items: List[HolTerm] = []
    cur = tm
    while True:
        if isinstance(cur, TmConst) and cur.ext_id == C_LIST_NIL:
            return items
        head, args = unfold_app(cur)
        if isinstance(head, TmConst) and head.ext_id == C_LIST_CONS and len(args) == 2:
            items.append(args[0])
            cur = args[1]
            continue
        raise HolV2Error(f"expected List literal, got {print_term(cur)}")


def decode_pair(tm: HolTerm) -> Tuple[HolTerm, HolTerm]:
    head, args = unfold_app(tm)
    if isinstance(head, TmConst) and head.ext_id == C_PAIR_MK and len(args) == 2:
        return args[0], args[1]
    raise HolV2Error(f"expected PairMk, got {print_term(tm)}")
