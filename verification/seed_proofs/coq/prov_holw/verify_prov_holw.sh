#!/usr/bin/env bash
# Stage 4 PR-51 Shard 5 verification script:
#   1. Rejects Admitted / Axiom / Parameter / Conjecture / admit / sorry / Unsafe across all .v files.
#   2. Runs a clean parallel (-j 4) timeout-bounded (90s/file) coqc build and enforces <= 45s total.
#   3. Runs Print Assumptions on all key Obligation (c1) & (c2) theorems and verifies:
#        - encode_pkg_injective, encode_pkg_prefix_free, hol_derivable_well_typed: ZERO axioms
#        - hol_derivable_sound_val, hol_derivable_sound, hol_derivable_sound_closed, prov_holw_sound:
#          ONLY Coq stdlib ClassicalEpsilon / Classical_Prop / FunctionalExtensionality (ZERO local axioms).
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

COQC="${COQC:-coqc}"
JOBS="${JOBS:-4}"
MAX_BUILD_SECS="${MAX_BUILD_SECS:-45}"

VFILES=(Syntax.v Typing.v Encode.v Derivable.v Semantics.v Soundness.v ProvHolw.v)

echo "[1/3] Static forbidden-construct scan across ${#VFILES[@]} Coq files..."
python3 - "${VFILES[@]}" <<'PY'
import re, sys

def strip_coq_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if src[i:i+2] == "(*":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "*)":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

pat = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|admit|sorry|Unsafe)\b")
hits = []
for fn in sys.argv[1:]:
    code = strip_coq_comments(open(fn, "r", encoding="utf-8").read())
    for m in pat.finditer(code):
        lineno = code[:m.start()].count("\n") + 1
        hits.append(f"{fn}:{lineno}: {m.group(0)}")
if hits:
    print("FAIL: forbidden proof escape hatch found in Coq sources:", file=sys.stderr)
    for h in hits:
        print(f"  {h}", file=sys.stderr)
    sys.exit(1)
PY
echo "PASS: 0 occurrences of Admitted/Axiom/Parameter/Conjecture/admit/sorry/Unsafe."

echo "[2/3] Clean parallel Coq build (make -j ${JOBS}, 90s per-file timeout)..."
make clean >/dev/null
START_NS="$(date +%s%N)"
make -j "${JOBS}" COQC="${COQC}" TIMEOUT="timeout 90" all
END_NS="$(date +%s%N)"
ELAPSED_MS=$(( (END_NS - START_NS) / 1000000 ))
ELAPSED_S=$(( ELAPSED_MS / 1000 ))
echo "PASS: clean Coq build succeeded in ${ELAPSED_MS} ms ($(( ELAPSED_MS / 1000 )).$(printf '%03d' $(( ELAPSED_MS % 1000 )))s)."
if [[ "${ELAPSED_S}" -gt "${MAX_BUILD_SECS}" ]]; then
  echo "FAIL: build time ${ELAPSED_S}s exceeded budget ${MAX_BUILD_SECS}s." >&2
  exit 1
fi

echo "[3/3] Checking Print Assumptions for all Obligation (c1) and (c2) theorems..."
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

check_closed() {
  local thm="$1"
  cat > "${TMP_DIR}/check_${thm}.v" <<EOF
From ProvHolw Require Import ProvHolw.
Print Assumptions ${thm}.
EOF
  local out
  out="$(timeout 90 "${COQC}" -Q . ProvHolw "${TMP_DIR}/check_${thm}.v")"
  echo "--- Print Assumptions ${thm} ---"
  echo "${out}"
  if [[ "${out}" != "Closed under the global context" ]]; then
    echo "FAIL: expected ${thm} to be closed under global context, got:" >&2
    echo "${out}" >&2
    exit 1
  fi
}

check_stdlib_only() {
  local thm="$1"
  cat > "${TMP_DIR}/check_${thm}.v" <<EOF
From ProvHolw Require Import ProvHolw.
Print Assumptions ${thm}.
EOF
  local out
  out="$(timeout 90 "${COQC}" -Q . ProvHolw "${TMP_DIR}/check_${thm}.v")"
  echo "--- Print Assumptions ${thm} ---"
  echo "${out}"
  python3 - "$thm" "$out" <<'PY'
import re, sys

thm, text = sys.argv[1], sys.argv[2]
allowed = {
    "Classical_Prop.classic",
    "ClassicalEpsilon.constructive_indefinite_description",
    "FunctionalExtensionality.functional_extensionality_dep",
}
if text.strip() == "Closed under the global context":
    sys.exit(0)
lines = text.splitlines()
if not lines or lines[0].strip() != "Axioms:":
    print(f"FAIL: unexpected Print Assumptions output for {thm}:\n{text}", file=sys.stderr)
    sys.exit(1)
found = []
for line in lines[1:]:
    m = re.match(r"^([A-Za-z0-9_.']+)\s*:", line)
    if m:
        found.append(m.group(1))
disallowed = [a for a in found if a not in allowed]
if disallowed:
    print(f"FAIL: disallowed axioms in {thm}: {disallowed}", file=sys.stderr)
    sys.exit(1)
if not found:
    print(f"FAIL: failed to parse axioms from Print Assumptions output for {thm}", file=sys.stderr)
    sys.exit(1)
PY
}

check_closed encode_pkg_injective
check_closed encode_pkg_prefix_free
check_closed canon_type_prefix_free
check_closed canon_term_prefix_free
check_closed hol_derivable_well_typed

check_stdlib_only exists_valid_model
check_stdlib_only hol_derivable_sound_val
check_stdlib_only hol_derivable_sound
check_stdlib_only hol_derivable_sound_closed
check_stdlib_only prov_holw_sound

echo "PASS: all Stage 4 PR-51 Shard 5 Coq theorems verified cleanly."
