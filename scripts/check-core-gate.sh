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

CORE_DIR="$ROOT_DIR/core"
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
import sys

metadata = json.load(sys.stdin)
packages = [p for p in metadata.get("packages", []) if p.get("name") == "holw-core"]
if len(packages) != 1:
    print(f"FAIL: expected exactly 1 holw-core package in workspace, found {len(packages)}", file=sys.stderr)
    sys.exit(1)

deps = packages[0].get("dependencies", [])
if len(deps) != 0:
    dep_names = [d.get("name", "<unknown>") for d in deps]
    print(f"FAIL: holw-core must have 0 dependencies, found {len(deps)}: {dep_names}", file=sys.stderr)
    sys.exit(1)
'

python3 - "$ROOT_DIR" "$CORE_SRC" "$TCB_LOCK" "$CODEOWNERS" <<'PY'
import hashlib
import os
import re
import sys

root_dir, core_src, tcb_lock, codeowners = sys.argv[1:5]

def strip_comments_and_strings(src: str) -> str:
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
        elif c == '"' or (c == "b" and nxt == '"'):
            if c == "b":
                i += 1
            i += 1
            out.append('""')
            while i < n:
                if src[i] == "\\":
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        elif c == "r" and (nxt == "#" or nxt == '"'):
            hashes = 0
            j = i + 1
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                i = j + 1
                end = '"' + ("#" * hashes)
                idx = src.find(end, i)
                if idx == -1:
                    break
                out.append("\n" * src[i:idx].count("\n"))
                i = idx + len(end)
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)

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

# 1. Non-test panic paths & escape-hatch visibility checks across core/src/*.rs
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
    stripped = strip_cfg_test_blocks(strip_comments_and_strings(raw))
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

# 2. Exact 6-bit ALLOWED_FOUNDATIONAL_AXIOMS check
rel_src = strip_comments_and_strings(open(os.path.join(core_src, "relation.rs"), encoding="utf-8").read())
m_ax = re.search(r"pub\s+const\s+ALLOWED_FOUNDATIONAL_AXIOMS\s*:\s*u32\s*=\s*([^;]+);", rel_src)
if not m_ax:
    print("FAIL: ALLOWED_FOUNDATIONAL_AXIOMS definition not found in core/src/relation.rs", file=sys.stderr)
    sys.exit(1)
expected_ax_terms = [
    "AxiomSet::HOL_ETA.0",
    "AxiomSet::HOL_CHOICE.0",
    "AxiomSet::HOL_INFINITY.0",
    "AxiomSet::WASM_EVAL_REFL.0",
    "AxiomSet::WASM_SMALL_STEP.0",
    "AxiomSet::WASM_BYTECODE_BRIDGE.0",
]
got_ax_terms = [t.strip() for t in m_ax.group(1).split("|")]
if got_ax_terms != expected_ax_terms:
    print(f"FAIL: ALLOWED_FOUNDATIONAL_AXIOMS mismatch: {got_ax_terms} != {expected_ax_terms}", file=sys.stderr)
    sys.exit(1)

hol_src = strip_comments_and_strings(open(os.path.join(core_src, "hol.rs"), encoding="utf-8").read())
m_ax_impl = re.search(r"impl\s+AxiomSet\s*\{(.*?)\n\}", hol_src, re.S)
if not m_ax_impl:
    print("FAIL: impl AxiomSet not found in core/src/hol.rs", file=sys.stderr)
    sys.exit(1)
ax_consts = re.findall(r"pub\s+const\s+([A-Z0-9_]+)\s*:\s*Self\s*=\s*Self\(([^)]+)\);", m_ax_impl.group(1))
expected_ax_consts = [
    ("EMPTY", "0"),
    ("HOL_ETA", "1 << 0"),
    ("HOL_CHOICE", "1 << 1"),
    ("HOL_INFINITY", "1 << 2"),
    ("WASM_EVAL_REFL", "1 << 3"),
    ("WASM_SMALL_STEP", "1 << 4"),
    ("WASM_BYTECODE_BRIDGE", "1 << 5"),
]
if [(k, " ".join(v.split())) for k, v in ax_consts] != expected_ax_consts:
    print(f"FAIL: AxiomSet bit definitions mismatch: {ax_consts}", file=sys.stderr)
    sys.exit(1)

# 3. Exact 18-variant ProofOp enum check (including byte and block reflection)
m_op = re.search(r"pub\s+enum\s+ProofOp\s*\{(.*?)\n\}", hol_src, re.S)
if not m_op:
    print("FAIL: pub enum ProofOp not found in core/src/hol.rs", file=sys.stderr)
    sys.exit(1)
body = m_op.group(1)
# Split top-level comma-separated variants (ignoring commas inside () or {})
variants = []
cur = []
depth = 0
for ch in body:
    if ch in "({":
        depth += 1
        cur.append(ch)
    elif ch in ")}":
        depth -= 1
        cur.append(ch)
    elif ch == "," and depth == 0:
        tok = "".join(cur).strip()
        if tok:
            variants.append(re.split(r"[\s(\{]", tok, maxsplit=1)[0])
        cur = []
    else:
        cur.append(ch)
tok = "".join(cur).strip()
if tok:
    variants.append(re.split(r"[\s(\{]", tok, maxsplit=1)[0])

expected_variants = [
    "Refl", "Trans", "MkComb", "Abs", "Beta", "Assume", "EqMp", "DeductAntisym",
    "InstType", "InstTerm", "DefConst", "DefType", "FoundationalAxiom", "RefThm", "WasmEval",
    "WasmBridge", "WasmBytes", "WasmStepRefl",
]
if variants != expected_variants:
    print(f"FAIL: ProofOp variants mismatch ({len(variants)}): {variants} != {expected_variants}", file=sys.stderr)
    sys.exit(1)

# 4. Layer 1 SHA-256 lockfile verification (docs/tcb.lock)
if not os.path.isfile(tcb_lock):
    print(f"FAIL: missing Layer 1 lockfile {tcb_lock}", file=sys.stderr)
    sys.exit(1)

expected_files = sorted(["core/Cargo.toml"] + [rel for rel, _ in rs_files])
lock_entries = {}
for lineno, raw_line in enumerate(open(tcb_lock, "r", encoding="utf-8"), 1):
    line = raw_line.strip()
    if not line or line.startswith("#"):
        continue
    m = re.match(r"^([0-9a-f]{64})  (\S+)$", line)
    if not m:
        print(f"FAIL: malformed docs/tcb.lock line {lineno}: {line}", file=sys.stderr)
        sys.exit(1)
    digest, rel = m.group(1), m.group(2)
    if rel in lock_entries:
        print(f"FAIL: duplicate entry in docs/tcb.lock: {rel}", file=sys.stderr)
        sys.exit(1)
    lock_entries[rel] = digest

if sorted(lock_entries.keys()) != expected_files:
    missing = sorted(set(expected_files) - set(lock_entries.keys()))
    extra = sorted(set(lock_entries.keys()) - set(expected_files))
    print(f"FAIL: docs/tcb.lock inventory mismatch (missing={missing}, extra={extra})", file=sys.stderr)
    sys.exit(1)

for rel in expected_files:
    data = open(os.path.join(root_dir, rel), "rb").read()
    actual = hashlib.sha256(data).hexdigest()
    expected = lock_entries[rel]
    if actual != expected:
        print(f"FAIL: Layer 1 lockfile hash mismatch for {rel}: expected {expected}, got {actual}", file=sys.stderr)
        sys.exit(1)

# 5. CODEOWNERS coverage check
if not os.path.isfile(codeowners):
    print(f"FAIL: missing {codeowners}", file=sys.stderr)
    sys.exit(1)
co_lines = [l.strip() for l in open(codeowners, "r", encoding="utf-8") if l.strip() and not l.strip().startswith("#")]
required_paths = [
    "/core/",
    "/scripts/check-core-gate.sh",
    "/scripts/check-scope-isolation.sh",
    "/docs/tcb.lock",
    "/specs/",
    "/.github/workflows/",
]
for req in required_paths:
    if not any(l.split()[0] in (req, req.lstrip("/")) and len(l.split()) >= 2 for l in co_lines):
        print(f"FAIL: .github/CODEOWNERS missing required TCB ownership entry for {req}", file=sys.stderr)
        sys.exit(1)

print(f"PASS: Layer 1 TCB gate verified ({len(expected_files)} locked files, 6 axioms, 18 ProofOps, 0 panic paths, 0 escape hatches).")
PY

if [[ -n "$BASE_REF" ]]; then
  "$ROOT_DIR/scripts/check-scope-isolation.sh" "$BASE_REF"
fi
