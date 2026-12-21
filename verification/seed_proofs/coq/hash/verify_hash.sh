#!/usr/bin/env bash
# Offline verification script for Stage 4 PR-51 Shard 1:
# Coq/CompCert Clight verification of core/seed/hash.c (FIPS 180-4 SHA-512 + FIPS 202 SHA3-512 + HashV2).
#
# Checks:
#   1. Zero source drift: `clightgen -normalize -std=c99 core/seed/hash.c` matches `hash_clight.v` byte-for-byte.
#   2. Zero proof escapes: no Admitted / Axiom / Parameter / Conjecture / Unsafe across all .v files.
#   3. Clean parallel rebuild (`make clean && make -j 6`) with every `coqc` bounded by `timeout 90`.
#   4. `Print Assumptions` audit on all top-level theorems: closed or standard Coq/CompCert axioms only.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="${REPO_ROOT:-$(cd "$SCRIPT_DIR/../../../.." && pwd)}"

export PATH="$HOME/.local/bin:$PATH"
if ! command -v coqc >/dev/null 2>&1 || ! command -v clightgen >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1; then
    eval "$(opam env --switch=wrela-compcert 2>/dev/null || opam env)"
  fi
fi

CC_DIR="${CC_DIR:-$HOME/.cache/wrela-tools/CompCert}"
if [[ ! -d "$CC_DIR/cfrontend" ]]; then
  echo "FAIL: CompCert Coq libraries not found at CC_DIR='$CC_DIR'" >&2
  exit 1
fi

for bin in coqc clightgen make timeout; do
  if ! command -v "$bin" >/dev/null 2>&1; then
    echo "FAIL: required binary '$bin' not found on PATH" >&2
    exit 1
  fi
done

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [1/4] Checking clightgen reproducibility against core/seed/hash.c ==="
if [[ ! -f "$REPO_ROOT/core/seed/hash.c" ]]; then
  echo "FAIL: cannot find $REPO_ROOT/core/seed/hash.c (set REPO_ROOT if running standalone)" >&2
  exit 1
fi
(
  cd "$REPO_ROOT"
  timeout 90 clightgen -normalize -std=c99 -o "$TMP_DIR/hash_clight_regen.v" core/seed/hash.c
)
if ! diff -u "$SCRIPT_DIR/hash_clight.v" "$TMP_DIR/hash_clight_regen.v"; then
  echo "FAIL: hash_clight.v drifted from clightgen -normalize -std=c99 core/seed/hash.c" >&2
  exit 1
fi
echo "PASS: hash_clight.v matches clightgen -normalize -std=c99 core/seed/hash.c byte-for-byte."

echo "=== [2/4] Checking for forbidden proof escapes ==="
if grep -En '\b(Admitted|Axiom|Parameter|Conjecture|Unsafe)\b' "$SCRIPT_DIR"/*.v; then
  echo "FAIL: forbidden escape keyword found in .v sources" >&2
  exit 1
fi
echo "PASS: zero Admitted/Axiom/Parameter/Conjecture/Unsafe across all .v sources."

echo "=== [3/4] Running clean parallel Coq build (make clean && make -j 6) ==="
T_START="$(date +%s)"
make -C "$SCRIPT_DIR" CC_DIR="$CC_DIR" clean
make -C "$SCRIPT_DIR" CC_DIR="$CC_DIR" -j 6
T_END="$(date +%s)"
ELAPSED=$((T_END - T_START))
echo "PASS: clean parallel Coq rebuild succeeded in ${ELAPSED}s."

echo "=== [4/4] Running Print Assumptions audit on all top-level theorems ==="
COQFLAGS=(
  -R "$CC_DIR/lib" compcert.lib
  -R "$CC_DIR/common" compcert.common
  -R "$CC_DIR/x86_64" compcert.x86_64
  -R "$CC_DIR/x86" compcert.x86
  -R "$CC_DIR/backend" compcert.backend
  -R "$CC_DIR/cfrontend" compcert.cfrontend
  -R "$CC_DIR/driver" compcert.driver
  -R "$CC_DIR/cparser" compcert.cparser
  -R "$CC_DIR/export" compcert.export
  -R "$CC_DIR/flocq" Flocq
  -R "$CC_DIR/MenhirLib" MenhirLib
  -R "$SCRIPT_DIR" WrelaHash
)

cat > "$TMP_DIR/audit_assumptions.v" <<'EOF'
From WrelaHash Require Import ByteOps Sha512Spec Sha3Spec HashV2Spec ClightMem
                              Sha512Clight Sha3Clight HashClightProof.

Print Assumptions sha512_stream_eq_spec.
Print Assumptions sha3_512_stream_eq_spec.
Print Assumptions hv2_stream_eq_spec.
Print Assumptions init_mem_hash_globals_valid.
Print Assumptions sha512_compress_correct.
Print Assumptions sha512_init_correct.
Print Assumptions sha512_update_correct.
Print Assumptions sha512_final_correct.
Print Assumptions keccak_f1600_correct.
Print Assumptions sha3_512_init_correct.
Print Assumptions sha3_512_update_correct.
Print Assumptions sha3_512_final_correct.
Print Assumptions hv2_init_correct.
Print Assumptions hv2_update_correct.
Print Assumptions hv2_final_correct.
Print Assumptions hv2_hash_correct.
Print Assumptions hv2_streaming_correct.
Print Assumptions sha512_streaming_correct.
Print Assumptions sha3_512_streaming_correct.
Print Assumptions hv2_hash_nist_abc.
EOF

ASSUMP_OUT="$TMP_DIR/assumptions.txt"
timeout 90 coqc "${COQFLAGS[@]}" "$TMP_DIR/audit_assumptions.v" > "$ASSUMP_OUT"
cat "$ASSUMP_OUT"

python3 - "$ASSUMP_OUT" <<'PY'
import re
import sys

text = open(sys.argv[1], "r", encoding="utf-8").read()
allowed = {
    "Classical_Prop.classic",
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "ProofIrrelevance.proof_irrelevance",
    "Axioms.proof_irr",
    "Eqdep.Eq_rect_eq.eq_rect_eq",
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
    "Events.builtin_functions_sem",
    "Events.runtime_functions_sem",
    "Events.extcall_malloc_sem",
    "Events.extcall_free_sem",
    "Events.extcall_memcpy_sem",
    "Events.extcall_annot_sem",
    "Events.extcall_annot_val_sem",
    "Events.extcall_debug_sem",
    "Events.extcall_profiling_sem",
    "Events.extcall_sem",
}

bad = []
sections = 0
in_axioms = False
for raw_line in text.splitlines():
    line = raw_line.strip()
    if not line:
        continue
    if line == "Closed under the global context":
        sections += 1
        in_axioms = False
        continue
    if line == "Axioms:":
        sections += 1
        in_axioms = True
        continue
    if in_axioms and ":" in line:
        name = line.split(":", 1)[0].strip()
        if re.match(r"^[A-Za-z0-9_.']+$", name):
            if name not in allowed:
                bad.append(line)

if sections != 20:
    print(f"FAIL: expected 20 Print Assumptions sections, saw {sections}", file=sys.stderr)
    sys.exit(1)

if bad:
    print("FAIL: unexpected non-standard assumptions detected:", file=sys.stderr)
    for b in bad:
        print(f"  {b}", file=sys.stderr)
    sys.exit(1)

print(f"PASS: all {sections} Print Assumptions outputs are closed or standard Coq/CompCert axioms only.")
PY

echo "=== ALL CHECKS PASSED (${ELAPSED}s clean build) ==="
