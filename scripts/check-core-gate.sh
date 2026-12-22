#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASE_REF=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --base) BASE_REF="${2:?missing ref after --base}"; shift 2 ;;
    -h|--help)
      echo "usage: check-core-gate.sh [--base <git-ref>]" >&2
      exit 0
      ;;
    *) echo "unknown arg: $1" >&2; exit 2 ;;
  esac
done

CORE_DIR="$ROOT_DIR/kernel"
CORE_SRC="$CORE_DIR/src"
CORE_LIB="$CORE_SRC/lib.rs"
CORE_MAIN="$CORE_SRC/main.rs"
TCB_LOCK="$ROOT_DIR/docs/tcb.lock"
CODEOWNERS="$ROOT_DIR/.github/CODEOWNERS"

for f in "$CORE_LIB" "$CORE_MAIN"; do
  if [[ ! -f "$f" ]]; then
    echo "FAIL: missing $f" >&2
    exit 1
  fi
  if ! grep -Eq '^[[:space:]]*#!\[forbid\(unsafe_code\)\][[:space:]]*$' "$f"; then
    echo "FAIL: $f must contain #![forbid(unsafe_code)]" >&2
    exit 1
  fi
done

if [[ -e "$CORE_DIR/build.rs" ]]; then
  echo "FAIL: forbidden build script $CORE_DIR/build.rs exists" >&2
  exit 1
fi

if grep -rnw --include='*.rs' 'unsafe' "$CORE_SRC"; then
  echo "FAIL: forbidden 'unsafe' token found in $CORE_SRC" >&2
  exit 1
fi

cargo metadata --manifest-path "$ROOT_DIR/Cargo.toml" --format-version 1 --no-deps | python3 -c '
import json
import os
import sys

root_dir = os.path.realpath(sys.argv[1])
core_src = os.path.realpath(os.path.join(root_dir, "kernel", "src"))

metadata = json.load(sys.stdin)
packages = [p for p in metadata.get("packages", []) if p.get("name") == "holw-core"]
if len(packages) != 1:
    print(f"FAIL: expected exactly 1 holw-core package in workspace, found {len(packages)}", file=sys.stderr)
    sys.exit(1)

pkg = packages[0]
deps = pkg.get("dependencies", [])
if len(deps) != 0:
    dep_names = [d.get("name", "<unknown>") for d in deps]
    print(f"FAIL: holw-core must have 0 dependencies, found {len(deps)}: {dep_names}", file=sys.stderr)
    sys.exit(1)

for target in pkg.get("targets", []):
    kinds = set(target.get("kind", []))
    raw_src_path = target.get("src_path", "")
    tname = target.get("name", "<unknown>")
    if "custom-build" in kinds:
        print(f"FAIL: forbidden custom-build script target in holw-core: {raw_src_path}", file=sys.stderr)
        sys.exit(1)
    if "proc-macro" in kinds:
        print(f"FAIL: forbidden proc-macro target in holw-core: {raw_src_path}", file=sys.stderr)
        sys.exit(1)
    if kinds & {"lib", "rlib", "dylib", "cdylib", "staticlib", "bin"}:
        src_path = os.path.realpath(raw_src_path)
        if not (src_path == core_src or src_path.startswith(core_src + os.sep)):
            print(
                f"FAIL: holw-core target {tname} escapes kernel/src/: {src_path}",
                file=sys.stderr,
            )
            sys.exit(1)
' "$ROOT_DIR"

python3 - "$ROOT_DIR" "$CORE_SRC" "$TCB_LOCK" "$CODEOWNERS" <<'PY'
import hashlib
import os
import re
import sys

try:
    import tomllib
except ImportError:
    tomllib = None

root_dir, core_src, tcb_lock, codeowners = sys.argv[1:5]

CHAR_LIT_RE = re.compile(
    r"""'(?:\\(?:['"\\nrt0]|x[0-9a-fA-F]{2}|u\{[0-9a-fA-F][0-9a-fA-F_]*\})|[^'\\\n\r\t])'"""
)
BYTE_LIT_RE = re.compile(
    r"""b'(?:\\(?:['"\\nrt0]|x[0-9a-fA-F]{2})|[\x20-\x26\x28-\x5b\x5d-\x7e])'"""
)

def is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch == "_"

def strip_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        prev_ident = i > 0 and is_ident_char(src[i - 1])
        if c == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif c == "/" and nxt == "*":
            i += 2
            depth = 1
            while i < n and depth > 0:
                if src[i:i+2] == "/*":
                    depth += 1
                    i += 2
                elif src[i:i+2] == "*/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        elif not prev_ident and c == "b" and nxt == "'":
            m = BYTE_LIT_RE.match(src, i)
            if m:
                out.append("b''")
                i = m.end()
            else:
                out.append(c)
                i += 1
        elif c == "'":
            m = CHAR_LIT_RE.match(src, i)
            if m:
                out.append("''")
                i = m.end()
            else:
                out.append(c)
                i += 1
        elif not prev_ident and ((c in ("b", "c") and nxt == "r") or c == "r"):
            r_pos = i + 1 if c in ("b", "c") else i
            hashes = 0
            j = r_pos + 1
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                i = j + 1
                end = '"' + ("#" * hashes)
                idx = src.find(end, i)
                if idx == -1:
                    out.append('""')
                    break
                out.append('""' + ("\n" * src[i:idx].count("\n")))
                i = idx + len(end)
            else:
                out.append(c)
                i += 1
        elif c == '"' or (not prev_ident and c in ("b", "c") and nxt == '"'):
            if c in ("b", "c"):
                i += 1
            i += 1
            out.append('""')
            while i < n:
                if src[i] == "\\":
                    if i + 1 < n and src[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)

def check_no_overflow_checks_disabled(obj, path_prefix=""):
    if isinstance(obj, dict):
        for k, v in obj.items():
            full_key = f"{path_prefix}.{k}" if path_prefix else k
            if k == "overflow-checks" and v is not True:
                print(
                    f"FAIL: root Cargo.toml disables overflow-checks at `{full_key} = {v!r}`",
                    file=sys.stderr,
                )
                sys.exit(1)
            check_no_overflow_checks_disabled(v, full_key)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            check_no_overflow_checks_disabled(item, f"{path_prefix}[{idx}]")

# 0. Root Cargo.toml and kernel/Cargo.toml manifest invariants
root_cargo_path = os.path.join(root_dir, "Cargo.toml")
core_cargo_path = os.path.join(root_dir, "kernel", "Cargo.toml")
required_ws_members = ("kernel",)

if tomllib is not None:
    try:
        with open(root_cargo_path, "rb") as f:
            root_toml = tomllib.load(f)
    except Exception as e:
        print(f"FAIL: failed to parse root Cargo.toml: {e}", file=sys.stderr)
        sys.exit(1)
    ws = root_toml.get("workspace")
    if not isinstance(ws, dict):
        print("FAIL: root Cargo.toml missing [workspace] table", file=sys.stderr)
        sys.exit(1)
    members = ws.get("members")
    if not isinstance(members, list):
        print("FAIL: root Cargo.toml missing [workspace].members list", file=sys.stderr)
        sys.exit(1)
    for req_member in required_ws_members:
        if req_member not in members:
            print(
                f"FAIL: root Cargo.toml [workspace].members missing required member {req_member!r}",
                file=sys.stderr,
            )
            sys.exit(1)
    excluded = ws.get("exclude", [])
    if isinstance(excluded, list):
        for req_member in required_ws_members:
            if req_member in excluded:
                print(
                    f"FAIL: root Cargo.toml [workspace].exclude must not exclude {req_member!r}",
                    file=sys.stderr,
                )
                sys.exit(1)
    default_members = ws.get("default-members")
    if isinstance(default_members, list):
        for req_member in required_ws_members:
            if req_member not in default_members:
                print(
                    f"FAIL: root Cargo.toml [workspace].default-members missing required member {req_member!r}",
                    file=sys.stderr,
                )
                sys.exit(1)
    check_no_overflow_checks_disabled(root_toml)

    try:
        with open(core_cargo_path, "rb") as f:
            core_toml = tomllib.load(f)
    except Exception as e:
        print(f"FAIL: failed to parse kernel/Cargo.toml: {e}", file=sys.stderr)
        sys.exit(1)
    core_pkg = core_toml.get("package")
    if not isinstance(core_pkg, dict):
        print("FAIL: kernel/Cargo.toml missing [package] table", file=sys.stderr)
        sys.exit(1)
    if core_pkg.get("build") not in (None, False):
        print(
            f"FAIL: forbidden build script hook in kernel/Cargo.toml: build = {core_pkg.get('build')!r}",
            file=sys.stderr,
        )
        sys.exit(1)
    core_lib = core_toml.get("lib")
    if isinstance(core_lib, dict):
        if core_lib.get("proc-macro"):
            print("FAIL: kernel/Cargo.toml must not enable proc-macro", file=sys.stderr)
            sys.exit(1)
        lib_path = core_lib.get("path")
        if lib_path is not None:
            norm_p = os.path.normpath(str(lib_path))
            if os.path.isabs(str(lib_path)) or norm_p.startswith("..") or not norm_p.startswith("src" + os.sep):
                print(f"FAIL: kernel/Cargo.toml [lib].path escapes kernel/src/: {lib_path!r}", file=sys.stderr)
                sys.exit(1)
    for section in ("bin", "example"):
        entries = core_toml.get(section, [])
        if isinstance(entries, list):
            for ent in entries:
                if isinstance(ent, dict) and ent.get("path") is not None:
                    ent_path = str(ent["path"])
                    norm_p = os.path.normpath(ent_path)
                    if os.path.isabs(ent_path) or norm_p.startswith("..") or not norm_p.startswith("src" + os.sep):
                        print(
                            f"FAIL: kernel/Cargo.toml [[{section}]].path escapes kernel/src/: {ent_path!r}",
                            file=sys.stderr,
                        )
                        sys.exit(1)
else:
    root_raw = "\n".join(l.split("#", 1)[0] for l in open(root_cargo_path, "r", encoding="utf-8"))
    if re.search(r"\boverflow-checks\s*=\s*false\b", root_raw):
        print("FAIL: root Cargo.toml must not contain overflow-checks = false", file=sys.stderr)
        sys.exit(1)
    m_mem = re.search(r"\[workspace\].*?\bmembers\s*=\s*\[(.*?)\]", root_raw, re.S)
    if not m_mem:
        print("FAIL: root Cargo.toml missing [workspace] members", file=sys.stderr)
        sys.exit(1)
    for req_member in required_ws_members:
        if f'"{req_member}"' not in m_mem.group(1):
            print(f"FAIL: root Cargo.toml missing required workspace member {req_member!r}", file=sys.stderr)
            sys.exit(1)
    core_raw = "\n".join(l.split("#", 1)[0] for l in open(core_cargo_path, "r", encoding="utf-8"))
    m_build = re.search(r"^\s*build\s*=\s*(.+)$", core_raw, re.M)
    if m_build and m_build.group(1).strip() != "false":
        print(f"FAIL: forbidden build script hook in kernel/Cargo.toml: {m_build.group(0).strip()}", file=sys.stderr)
        sys.exit(1)

def strip_cfg_test_blocks(code: str) -> str:
    lines = code.splitlines(keepends=True)
    out = []
    i = 0
    while i < len(lines):
        if re.match(r"^\s*#\[cfg\(test\)\]\s*$", lines[i]):
            i += 1
            depth = 0
            seen_brace = False
            while i < len(lines):
                line = lines[i]
                depth += line.count("{") - line.count("}")
                if "{" in line:
                    seen_brace = True
                i += 1
                if seen_brace and depth <= 0:
                    break
                if not seen_brace and ";" in line:
                    break
            continue
        out.append(lines[i])
        i += 1
    return "".join(out)

# 1. Non-test panic paths & escape-hatch visibility checks across kernel/src/*.rs
panic_patterns = [
    (r"\.unwrap\s*\(", ".unwrap("),
    (r"\.expect\s*\(", ".expect("),
    (r"\bpanic!\s*[\(\[\{]", "panic!"),
    (r"\btodo!\s*[\(\[\{]", "todo!"),
    (r"\bunimplemented!\s*[\(\[\{]", "unimplemented!"),
    (r"\bunreachable!\s*[\(\[\{]", "unreachable!"),
]
escape_patterns = [
    (r"\bpub\s+fn\s+kernel_mut\b", "pub fn kernel_mut"),
    (r"\bpub\s+fn\s+arena_mut\b", "pub fn arena_mut"),
    (r"\bpub\s+fn\s+execute_ops\b", "pub fn execute_ops"),
    (r"\bpub\s+consts\s*:", "pub consts:"),
    (r"\bpub\s+type_arities\s*:", "pub type_arities:"),
    (r"\bpub\s+fn\s+put_holb\b", "pub fn put_holb"),
    (r"\bpub\s+fn\s+put_wchk\b", "pub fn put_wchk"),
    (r"\bpub\s+fn\s+append_ledger_entry\b", "pub fn append_ledger_entry"),
    (r"\bpub\s+fn\s+remove_holb_if_new\b", "pub fn remove_holb_if_new"),
    (r"\bpub\s+fn\s+remove_wchk_if_new\b", "pub fn remove_wchk_if_new"),
]

include_escape_patterns = [
    (r"\binclude!\s*[\(\[\{]", "include!"),
    (r"\binclude_str!\s*[\(\[\{]", "include_str!"),
    (r"\binclude_bytes!\s*[\(\[\{]", "include_bytes!"),
    (r"#\s*!?\s*\[\s*path\s*=", "#[path = ...]"),
]

rs_files = []
for dirpath, _, filenames in os.walk(core_src):
    for fn in filenames:
        if fn.endswith(".rs"):
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, root_dir).replace(os.sep, "/")
            rs_files.append((rel, full))
rs_files.sort()

for rel, full in rs_files:
    raw = open(full, "r", encoding="utf-8").read()
    no_comments_or_strings = strip_comments_and_strings(raw)
    for pat, label in include_escape_patterns:
        for m in re.finditer(pat, no_comments_or_strings):
            lineno = no_comments_or_strings[:m.start()].count("\n") + 1
            print(f"FAIL: forbidden external-file inclusion `{label}` in {rel}:{lineno}", file=sys.stderr)
            sys.exit(1)
    stripped = strip_cfg_test_blocks(no_comments_or_strings)
    for pat, label in panic_patterns:
        for m in re.finditer(pat, stripped):
            lineno = stripped[:m.start()].count("\n") + 1
            print(f"FAIL: forbidden panic path `{label}` in {rel}:{lineno}", file=sys.stderr)
            sys.exit(1)
    for pat, label in escape_patterns:
        for m in re.finditer(pat, stripped):
            lineno = stripped[:m.start()].count("\n") + 1
            print(f"FAIL: forbidden escape hatch `{label}` in {rel}:{lineno}", file=sys.stderr)
            sys.exit(1)

# 2. Sole Layer-0 TCB invariants (PR-50): exact thin Rust bridge inventory,
#    retired Layer-1 / core_aeneas / specs-bridges / Rust specs-policy absence,
#    and zero Wasm axiom tokens anywhere in kernel/.
expected_bridge_rs = [
    "kernel/src/lib.rs",
    "kernel/src/main.rs",
    "kernel/src/seed.rs",
]
actual_bridge_rs = [rel for rel, _ in rs_files]
if actual_bridge_rs != expected_bridge_rs:
    print(
        f"FAIL: kernel/src/ thin Rust bridge inventory mismatch: got {actual_bridge_rs}, expected {expected_bridge_rs}",
        file=sys.stderr,
    )
    sys.exit(1)

retired_paths = [
    "verification/core_aeneas",
    "specs/bridges",
    "specs/policy/Cargo.toml",
    "specs/policy/src",
]
for rel in retired_paths:
    if os.path.exists(os.path.join(root_dir, rel)):
        print(f"FAIL: retired legacy path must not exist post-PR-50/PR-50b: {rel}", file=sys.stderr)
        sys.exit(1)

forbidden_wasm_tokens = (
    "WASM_EVAL_REFL",
    "WASM_SMALL_STEP",
    "WASM_BYTECODE_BRIDGE",
    "WasmAxiomKind",
)
wasm_token_re = re.compile(r"\b(?:" + "|".join(forbidden_wasm_tokens) + r")\b")
core_root = os.path.join(root_dir, "kernel")
for dirpath, dirnames, filenames in os.walk(core_root):
    dirnames[:] = [d for d in dirnames if d not in ("build", "target")]
    for fn in filenames:
        if not fn.endswith((".rs", ".c", ".h", ".toml", ".md")):
            continue
        full = os.path.join(dirpath, fn)
        rel = os.path.relpath(full, root_dir).replace(os.sep, "/")
        text = open(full, "r", encoding="utf-8", errors="ignore").read()
        m = wasm_token_re.search(text)
        if m:
            lineno = text[:m.start()].count("\n") + 1
            print(f"FAIL: forbidden retired Wasm axiom token `{m.group(0)}` in {rel}:{lineno}", file=sys.stderr)
            sys.exit(1)

# 3. Verify Layer-0 kernel/c99/core.h pins exact 0x07 foundational axiom mask.
core_h_raw = open(os.path.join(root_dir, "kernel", "c99", "core.h"), "r", encoding="utf-8").read()
for req_ax in ("AX_ETA = 1", "AX_CHOICE = 2", "AX_INFINITY = 4", "ALLOWED_AXIOMS = 7"):
    if req_ax not in core_h_raw:
        print(f"FAIL: kernel/c99/core.h missing required 0x07 axiom constant `{req_ax}`", file=sys.stderr)
        sys.exit(1)

# 4. Layer 0 (kernel/c99/) C99 strictness, <= 950 logic LOC cap, and dual-family lockfile verification
seed_dir = os.path.join(root_dir, "kernel", "c99")
seed_logic_files = [
    "kernel/c99/core.h",
    "kernel/c99/hol.c",
    "kernel/c99/vm.c",
    "kernel/c99/ledger.c",
    "kernel/c99/main.c",
]
seed_hash_files = [
    "kernel/c99/hash.h",
    "kernel/c99/hash.c",
]
seed_c_files = sorted(seed_logic_files + seed_hash_files)
seed_locked_files = sorted(seed_c_files + ["kernel/c99/Makefile"])

if not os.path.isdir(seed_dir):
    print(f"FAIL: missing Layer 0 directory {seed_dir}", file=sys.stderr)
    sys.exit(1)

for rel in seed_locked_files:
    if not os.path.isfile(os.path.join(root_dir, rel)):
        print(f"FAIL: missing required Layer 0 file {rel}", file=sys.stderr)
        sys.exit(1)

actual_seed_ch = sorted(
    f"kernel/c99/{fn}"
    for fn in os.listdir(seed_dir)
    if fn.endswith((".c", ".h")) and os.path.isfile(os.path.join(seed_dir, fn))
)
if actual_seed_ch != seed_c_files:
    print(
        f"FAIL: kernel/c99/ C/H file inventory mismatch: got {actual_seed_ch}, expected {seed_c_files}",
        file=sys.stderr,
    )
    sys.exit(1)

def strip_c_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if c == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif c == "/" and nxt == "*":
            i += 2
            while i < n:
                if src[i:i+2] == "*/":
                    i += 2
                    break
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif c in ('"', "'"):
            quote = c
            out.append(quote + quote)
            i += 1
            while i < n:
                if src[i] == "\\":
                    if i + 1 < n and src[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                elif src[i] == quote:
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)

seed_logic_loc = 0
for rel in seed_logic_files:
    with open(os.path.join(root_dir, rel), "r", encoding="utf-8") as f:
        for raw_line in f:
            s = raw_line.strip()
            if not s or s.startswith(("//", "/*", "*", "*/")):
                continue
            seed_logic_loc += 1

if seed_logic_loc > 950:
    print(
        f"FAIL: Layer 0 kernel/c99/ logic LOC {seed_logic_loc} exceeds hard cap 950",
        file=sys.stderr,
    )
    sys.exit(1)

c_banned_patterns = [
    (r"\bmalloc\b", "malloc"),
    (r"\bcalloc\b", "calloc"),
    (r"\brealloc\b", "realloc"),
    (r"\bfree\b", "free"),
    (r"\b__int128\b", "__int128"),
    (r"\b_Static_assert\b", "_Static_assert"),
    (r"\bgoto\b", "goto"),
    (r"\bunion\b", "union"),
    (r"\bfloat\b", "float"),
    (r"\bdouble\b", "double"),
    (r"\brestrict\b", "restrict"),
    (r"\b(?:__asm__|__asm|asm)\b", "inline asm"),
    (r"\bqsort\b", "qsort"),
]
allowed_core_sys_headers = {"stdint.h", "stddef.h", "string.h"}
allowed_main_sys_headers = allowed_core_sys_headers | {"stdio.h", "stdlib.h"}
allowed_local_headers = {"core.h", "hash.h"}

for rel in seed_c_files:
    raw = open(os.path.join(root_dir, rel), "r", encoding="utf-8").read()
    stripped_c = strip_c_comments_and_strings(raw)
    for pat, label in c_banned_patterns:
        m = re.search(pat, stripped_c)
        if m:
            lineno = stripped_c[:m.start()].count("\n") + 1
            print(f"FAIL: forbidden C99 construct `{label}` in {rel}:{lineno}", file=sys.stderr)
            sys.exit(1)
    for lineno, line in enumerate(raw.splitlines(), 1):
        m_sys = re.match(r"^\s*#\s*include\s*<([^>]+)>", line)
        if m_sys:
            hdr = m_sys.group(1).strip()
            allowed_set = allowed_main_sys_headers if rel == "kernel/c99/main.c" else allowed_core_sys_headers
            if hdr not in allowed_set:
                print(f"FAIL: forbidden system header <{hdr}> in {rel}:{lineno}", file=sys.stderr)
                sys.exit(1)
        m_loc = re.match(r'^\s*#\s*include\s*"([^"]+)"', line)
        if m_loc:
            hdr = m_loc.group(1).strip()
            if hdr not in allowed_local_headers:
                print(f"FAIL: forbidden local header \"{hdr}\" in {rel}:{lineno}", file=sys.stderr)
                sys.exit(1)

mk_path = os.path.join(seed_dir, "Makefile")
mk_lines = open(mk_path, "r", encoding="utf-8").read().splitlines()
cflags_line = ""
cur_target = None
for lineno, raw_line in enumerate(mk_lines, 1):
    line = raw_line.split("#", 1)[0]
    if not line.strip():
        continue
    if line.startswith("\t"):
        if cur_target != "test":
            for flag in ("WRELA_TEST_WEAK_HASH", "WRELA_TEST_CUSTOM_PIN"):
                if flag in line:
                    print(
                        f"FAIL: test-only flag `{flag}` forbidden in non-test Makefile target `{cur_target}` (line {lineno})",
                        file=sys.stderr,
                    )
                    sys.exit(1)
    else:
        m_tgt = re.match(r"^([^:=\s][^:=]*):(?!=)", line)
        if m_tgt:
            cur_target = m_tgt.group(1).strip()
        else:
            cur_target = None
            if re.match(r"^\s*CFLAGS\b", line):
                cflags_line += " " + line
            for flag in ("WRELA_TEST_WEAK_HASH", "WRELA_TEST_CUSTOM_PIN"):
                if flag in line:
                    print(
                        f"FAIL: test-only flag `{flag}` forbidden at Makefile top level (line {lineno})",
                        file=sys.stderr,
                    )
                    sys.exit(1)

for req_flag in ("-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2"):
    if req_flag not in cflags_line:
        print(f"FAIL: kernel/c99/Makefile CFLAGS missing required flag `{req_flag}`", file=sys.stderr)
        sys.exit(1)

# 5. PR-50b Category-2 C99 launcher LOC caps and pinned .hol contract coverage
def count_c_nbnc(rel_path: str) -> int:
    raw = open(os.path.join(root_dir, rel_path), "r", encoding="utf-8").read()
    stripped = strip_c_comments_and_strings(raw)
    return sum(1 for ln in stripped.splitlines() if ln.strip())

launcher_caps = [
    ("specs/policy/launcher.c", 160, True),
    ("specs/policy/hash_abi.h", 55, True),
    ("specs/targets/wasm/effect_launcher.c", 80, False),
]
launcher_stats = []
for rel_path, cap, required in launcher_caps:
    full_path = os.path.join(root_dir, rel_path)
    if not os.path.isfile(full_path):
        if required:
            print(f"FAIL: missing required PR-50b C99 file {rel_path}", file=sys.stderr)
            sys.exit(1)
        continue
    nbnc = count_c_nbnc(rel_path)
    if nbnc > cap:
        print(f"FAIL: {rel_path} nbnc LOC {nbnc} exceeds PR-50b hard cap {cap}", file=sys.stderr)
        sys.exit(1)
    launcher_stats.append(f"{os.path.basename(rel_path)}={nbnc}/{cap}")

contracts_dir = os.path.join(root_dir, "specs", "contracts")
if not os.path.isdir(contracts_dir):
    print(f"FAIL: missing specs/contracts directory {contracts_dir}", file=sys.stderr)
    sys.exit(1)
wrela_contracts = sorted(
    fn for fn in os.listdir(contracts_dir)
    if fn.endswith(".wrela") and os.path.isfile(os.path.join(contracts_dir, fn))
)
if not wrela_contracts:
    print("FAIL: expected at least one specs/contracts/*.wrela contract", file=sys.stderr)
    sys.exit(1)
pin_line_re = re.compile(r"^\(pin [0-9a-f]{256}\)$")
for wfn in wrela_contracts:
    stem = wfn[:-len(".wrela")]
    hol_rel = f"specs/contracts/{stem}.hol"
    hol_full = os.path.join(contracts_dir, f"{stem}.hol")
    if not os.path.isfile(hol_full):
        print(f"FAIL: contract specs/contracts/{wfn} is missing pinned sibling {hol_rel}", file=sys.stderr)
        sys.exit(1)
    non_empty = [ln.strip() for ln in open(hol_full, "r", encoding="utf-8") if ln.strip()]
    if not non_empty or not pin_line_re.match(non_empty[-1]):
        last_repr = non_empty[-1] if non_empty else "<empty>"
        print(
            f"FAIL: pinned contract {hol_rel} must end with '(pin <256hex>)', got: {last_repr!r}",
            file=sys.stderr,
        )
        sys.exit(1)

# 6. Thin Rust bridge (SHA-256) + sole Layer-0 C99 (v2:sha512+sha3_512) lockfile verification (docs/tcb.lock)
if not os.path.isfile(tcb_lock):
    print(f"FAIL: missing TCB lockfile {tcb_lock}", file=sys.stderr)
    sys.exit(1)

expected_v1_files = sorted(["kernel/Cargo.toml"] + [rel for rel, _ in rs_files])
lock_v1 = {}
lock_v2 = {}
seen_v2_header = False
for lineno, raw_line in enumerate(open(tcb_lock, "r", encoding="utf-8"), 1):
    line = raw_line.strip()
    if not line:
        continue
    if line == "# v2:sha512+sha3_512":
        seen_v2_header = True
        continue
    if line.startswith("#"):
        continue
    m1 = re.match(r"^([0-9a-f]{64})  (\S+)$", line)
    if m1:
        digest, rel = m1.group(1), m1.group(2)
        if rel in lock_v1 or rel in lock_v2:
            print(f"FAIL: duplicate entry in docs/tcb.lock: {rel}", file=sys.stderr)
            sys.exit(1)
        lock_v1[rel] = digest
        continue
    m2 = re.match(r"^([0-9a-f]{128}) ([0-9a-f]{128})  (\S+)$", line)
    if m2:
        if not seen_v2_header:
            print(f"FAIL: v2 digest at docs/tcb.lock:{lineno} before '# v2:sha512+sha3_512' header", file=sys.stderr)
            sys.exit(1)
        d512, d3_512, rel = m2.group(1), m2.group(2), m2.group(3)
        if rel in lock_v1 or rel in lock_v2:
            print(f"FAIL: duplicate entry in docs/tcb.lock: {rel}", file=sys.stderr)
            sys.exit(1)
        lock_v2[rel] = (d512, d3_512)
        continue
    print(f"FAIL: malformed docs/tcb.lock line {lineno}: {line}", file=sys.stderr)
    sys.exit(1)

if sorted(lock_v1.keys()) != expected_v1_files:
    missing = sorted(set(expected_v1_files) - set(lock_v1.keys()))
    extra = sorted(set(lock_v1.keys()) - set(expected_v1_files))
    print(f"FAIL: docs/tcb.lock Layer 1 inventory mismatch (missing={missing}, extra={extra})", file=sys.stderr)
    sys.exit(1)

if sorted(lock_v2.keys()) != seed_locked_files:
    missing = sorted(set(seed_locked_files) - set(lock_v2.keys()))
    extra = sorted(set(lock_v2.keys()) - set(seed_locked_files))
    print(f"FAIL: docs/tcb.lock Layer 0 inventory mismatch (missing={missing}, extra={extra})", file=sys.stderr)
    sys.exit(1)

for rel in expected_v1_files:
    data = open(os.path.join(root_dir, rel), "rb").read()
    actual = hashlib.sha256(data).hexdigest()
    expected = lock_v1[rel]
    if actual != expected:
        print(f"FAIL: Layer 1 lockfile hash mismatch for {rel}: expected {expected}, got {actual}", file=sys.stderr)
        sys.exit(1)

for rel in seed_locked_files:
    data = open(os.path.join(root_dir, rel), "rb").read()
    actual_512 = hashlib.sha512(data).hexdigest()
    actual_3_512 = hashlib.sha3_512(data).hexdigest()
    exp_512, exp_3_512 = lock_v2[rel]
    if actual_512 != exp_512 or actual_3_512 != exp_3_512:
        print(
            f"FAIL: Layer 0 lockfile dual-digest mismatch for {rel}: "
            f"sha512 got {actual_512} (expected {exp_512}), sha3_512 got {actual_3_512} (expected {exp_3_512})",
            file=sys.stderr,
        )
        sys.exit(1)

# 7. CODEOWNERS coverage check
if not os.path.isfile(codeowners):
    print(f"FAIL: missing {codeowners}", file=sys.stderr)
    sys.exit(1)
co_lines = [l.strip() for l in open(codeowners, "r", encoding="utf-8") if l.strip() and not l.strip().startswith("#")]
required_paths = [
    "/kernel/",
    "/specs/",
    "/AGENTS.md",
    "/.agents/",
    "/.githooks/",
    "/scripts/check-core-gate.sh",
    "/scripts/check-scope-isolation.sh",
    "/scripts/test-scope-isolation.sh",
    "/scripts/check-arch-gate.sh",
    "/scripts/test-arch-gate.sh",
    "/scripts/merge-to-main.sh",
    "/docs/tcb.lock",
    "/.github/workflows/",
    "/.github/CODEOWNERS",
]
for req in required_paths:
    if not any(l.split()[0] in (req, req.lstrip("/")) and len(l.split()) >= 2 for l in co_lines):
        print(f"FAIL: .github/CODEOWNERS missing required TCB ownership entry for {req}", file=sys.stderr)
        sys.exit(1)

print(
    f"PASS: sole Layer-0 C99 TCB gate verified "
    f"({len(seed_locked_files)} kernel/c99 v2 files, {seed_logic_loc}/950 logic LOC, 0x07 axioms; "
    f"{len(expected_v1_files)} thin Rust bridge files, 0 panic paths, 0 escape hatches; "
    f"{', '.join(launcher_stats)}; {len(wrela_contracts)} pinned .hol contracts)."
)
PY

env -u CFLAGS make -s -C "$ROOT_DIR/kernel/c99"

if [[ -n "$BASE_REF" ]]; then
  "$ROOT_DIR/scripts/check-scope-isolation.sh" "$BASE_REF"
fi
