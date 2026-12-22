#!/usr/bin/env bash
# Stage 4 Milestone 3 (PR-51): Unified dual-prover offline verification harness
# for frozen core/seed/ (Coq 8.20.1 / CompCert Clight + independent Lean 4.37.1).
#
# Enforces:
#   1. Comment- and string-aware forbidden-construct static scan across all
#      hand-written Coq .v files (excluding *_clight.v) and all Lean 4 .lean files.
#   2. CompCert `clightgen -normalize -std=c99` byte-for-byte zero-drift check
#      against core/seed/{hash,vm,hol,ledger}.c.
#   3. Coq/CompCert Clight full clean rebuild + `Print Assumptions` audit across
#      all 4 suites (coq/hash, coq/vm, coq/prov_holw, coq/hol_ledger).
#   4. Lean 4 full clean rebuild (`lake clean && lake build`) + `#print axioms`
#      audit across all 4 modules (Hash, Vm, ProvHolw, HolLedger), verifying every
#      audited theorem depends strictly on a subset of
#      {propext, Classical.choice, Quot.sound}.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="${REPO_ROOT:-$(cd "$SCRIPT_DIR/../.." && pwd)}"
CC_DIR="${CC_DIR:-$HOME/.cache/wrela-tools/CompCert}"
COMPCERT_DIR="${COMPCERT_DIR:-$CC_DIR}"
PARALLEL_COQ="${PARALLEL_COQ:-1}"
PRINT_ALL_AXIOMS="${PRINT_ALL_AXIOMS:-0}"

export REPO_ROOT CC_DIR COMPCERT_DIR

# Add standard user toolchain locations if present.
if [[ -d "$HOME/.local/bin" ]]; then
  export PATH="$HOME/.local/bin:$PATH"
fi
if [[ -d "$HOME/.elan/bin" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v coqc >/dev/null 2>&1 || ! command -v clightgen >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1; then
    eval "$(opam env --switch=wrela-compcert 2>/dev/null || opam env)"
  fi
fi

for bin in coqc clightgen make lean lake awk grep diff timeout; do
  if ! command -v "$bin" >/dev/null 2>&1; then
    echo "FAIL: required binary '$bin' not found on PATH" >&2
    exit 1
  fi
done

if [[ ! -d "$CC_DIR/cfrontend" ]]; then
  echo "FAIL: CompCert Coq libraries not found at CC_DIR='$CC_DIR'" >&2
  exit 1
fi

for cfile in hash.c vm.c hol.c ledger.c; do
  if [[ ! -f "$REPO_ROOT/core/seed/$cfile" ]]; then
    echo "FAIL: missing frozen C source $REPO_ROOT/core/seed/$cfile" >&2
    exit 1
  fi
done

COQC_VER="$(coqc --version | head -n 1)"
if command -v ccomp >/dev/null 2>&1; then
  CCOMP_VER="$(ccomp --version | head -n 1)"
else
  CCOMP_VER="clightgen ($(command -v clightgen))"
fi
LEAN_VER="$(lean --version | head -n 1)"
LAKE_VER="$(lake --version | head -n 1)"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

TOTAL_START_NS="$(date +%s%N)"

echo "========================================================================"
echo "Stage 4 M3 (PR-51) Unified Dual-Prover Verification Harness"
echo "  REPO_ROOT : $REPO_ROOT"
echo "  CC_DIR    : $CC_DIR"
echo "  coqc      : $COQC_VER"
echo "  compcert  : $CCOMP_VER"
echo "  lean      : $LEAN_VER"
echo "  lake      : $LAKE_VER"
echo "========================================================================"

# ----------------------------------------------------------------------------
# [1/4] Comment- & string-aware forbidden-construct static scan
# ----------------------------------------------------------------------------
echo ""
echo "=== [1/4] Forbidden-construct static scan (Coq .v + Lean 4 .lean) ==="

COQ_FILES=()
while IFS= read -r f; do
  COQ_FILES+=("$f")
done < <(find "$SCRIPT_DIR/coq" -name '*.v' ! -name '*_clight.v' | sort)

LEAN_FILES=()
while IFS= read -r f; do
  LEAN_FILES+=("$f")
done < <(find "$SCRIPT_DIR/lean4" -name '*.lean' ! -path '*/.lake/*' | sort)

if [[ "${#COQ_FILES[@]}" -eq 0 ]] || [[ "${#LEAN_FILES[@]}" -eq 0 ]]; then
  echo "FAIL: expected non-empty Coq (${#COQ_FILES[@]}) and Lean (${#LEAN_FILES[@]}) file sets" >&2
  exit 1
fi

COQ_HITS="$(awk '
function strip_coq(line,   i, n, c, c2, out) {
  n = length(line); out = ""
  for (i = 1; i <= n; i++) {
    c = substr(line, i, 1)
    c2 = substr(line, i, 2)
    if (in_str) {
      if (c == "\"") {
        if (substr(line, i+1, 1) == "\"") { i++ } else { in_str = 0 }
      }
    } else if (depth > 0) {
      if (c2 == "(*") { depth++; i++ }
      else if (c2 == "*)") { depth--; i++ }
      else if (c == "\"") { in_str = 1 }
    } else {
      if (c2 == "(*") { depth++; i++ }
      else if (c == "\"") { in_str = 1; out = out " " }
      else { out = out c }
    }
  }
  return out
}
FNR == 1 { depth = 0; in_str = 0 }
{
  s = strip_coq($0)
  if (s ~ /(^|[^A-Za-z0-9_])(sorry|Admitted|axiom|Axiom|Axioms|Parameter|Parameters|Conjecture|unsafe|Unsafe|admit)([^A-Za-z0-9_]|$)/) {
    printf "%s:%d: %s\n", FILENAME, FNR, s
  }
}
' "${COQ_FILES[@]}")"

if [[ -n "$COQ_HITS" ]]; then
  echo "FAIL: forbidden proof escape found in Coq .v sources:" >&2
  echo "$COQ_HITS" >&2
  exit 1
fi

LEAN_HITS="$(awk '
function strip_lean(line,   i, j, n, c, c2, out) {
  n = length(line); out = ""
  for (i = 1; i <= n; i++) {
    c = substr(line, i, 1)
    c2 = substr(line, i, 2)
    if (in_str) {
      if (c == "\\") { i++ }
      else if (c == "\"") { in_str = 0 }
    } else if (depth > 0) {
      if (c2 == "/-") { depth++; i++ }
      else if (c2 == "-/") { depth--; i++ }
    } else {
      if (c2 == "--") { break }
      else if (c2 == "/-") { depth++; i++ }
      else if (c == "\"") { in_str = 1; out = out " " }
      else if (c2 == "'\''\\") {
        for (j = i + 3; j <= n; j++) {
          if (substr(line, j, 1) == "'\''") { i = j; out = out " "; break }
        }
      }
      else if (c == "'\''" && i + 2 <= n && substr(line, i+1, 1) != "'\''" && substr(line, i+2, 1) == "'\''") {
        i += 2; out = out " "
      }
      else { out = out c }
    }
  }
  return out
}
FNR == 1 { depth = 0; in_str = 0 }
{
  s = strip_lean($0)
  if (s ~ /(^|[^A-Za-z0-9_])(sorry|Admitted|axiom|Axiom|Parameter|unsafe|opaque|native_decide|implemented_by|extern)([^A-Za-z0-9_]|$)/) {
    printf "%s:%d: %s\n", FILENAME, FNR, s
  }
}
' "${LEAN_FILES[@]}")"

if [[ -n "$LEAN_HITS" ]]; then
  echo "FAIL: forbidden proof escape found in Lean 4 .lean sources:" >&2
  echo "$LEAN_HITS" >&2
  exit 1
fi

echo "PASS: static scan clean across ${#COQ_FILES[@]} Coq .v files and ${#LEAN_FILES[@]} Lean 4 .lean files (0 escapes)."

# ----------------------------------------------------------------------------
# [2/4] CompCert clightgen (-normalize -std=c99) zero-drift check
# ----------------------------------------------------------------------------
echo ""
echo "=== [2/4] CompCert clightgen (-normalize -std=c99) zero-drift check (4/4 C files) ==="
CLIGHT_START_NS="$(date +%s%N)"

check_clight_pair() {
  local c_rel="$1"
  local v_abs="$2"
  local tag="$3"
  local out_v="$TMP_DIR/${tag}_regen.v"
  (
    cd "$REPO_ROOT"
    timeout 90 clightgen -normalize -std=c99 -o "$out_v" "$c_rel"
  )
  if ! diff -u "$v_abs" "$out_v" > "$TMP_DIR/${tag}_diff.txt"; then
    echo "FAIL: $v_abs drifted from clightgen -normalize -std=c99 $c_rel" >&2
    head -n 40 "$TMP_DIR/${tag}_diff.txt" >&2
    return 1
  fi
}

check_clight_pair "core/seed/hash.c"   "$SCRIPT_DIR/coq/hash/hash_clight.v"         "hash"   & P_CL1=$!
check_clight_pair "core/seed/vm.c"     "$SCRIPT_DIR/coq/vm/vm_clight.v"             "vm"     & P_CL2=$!
check_clight_pair "core/seed/hol.c"    "$SCRIPT_DIR/coq/hol_ledger/hol_clight.v"    "hol"    & P_CL3=$!
check_clight_pair "core/seed/ledger.c" "$SCRIPT_DIR/coq/hol_ledger/ledger_clight.v" "ledger" & P_CL4=$!

CLIGHT_FAIL=0
wait "$P_CL1" || CLIGHT_FAIL=1
wait "$P_CL2" || CLIGHT_FAIL=1
wait "$P_CL3" || CLIGHT_FAIL=1
wait "$P_CL4" || CLIGHT_FAIL=1
if [[ "$CLIGHT_FAIL" -ne 0 ]]; then
  exit 1
fi

CLIGHT_END_NS="$(date +%s%N)"
CLIGHT_MS="$(( (CLIGHT_END_NS - CLIGHT_START_NS) / 1000000 ))"
printf "PASS: 4/4 CompCert clightgen zero-drift checks matched byte-for-byte (%d.%03ds).\n" \
  "$(( CLIGHT_MS / 1000 ))" "$(( CLIGHT_MS % 1000 ))"

# ----------------------------------------------------------------------------
# [3/4] Coq/CompCert Clight full build + Print Assumptions audit (4/4 suites)
# ----------------------------------------------------------------------------
echo ""
echo "=== [3/4] Coq/CompCert Clight full build + Print Assumptions audit (4/4 suites) ==="
COQ_START_NS="$(date +%s%N)"

COQ_SUITES=(
  "hash:$SCRIPT_DIR/coq/hash/verify_hash.sh"
  "vm:$SCRIPT_DIR/coq/vm/verify_vm.sh"
  "prov_holw:$SCRIPT_DIR/coq/prov_holw/verify_prov_holw.sh"
  "hol_ledger:$SCRIPT_DIR/coq/hol_ledger/verify_hol_ledger.sh"
)

run_coq_suite() {
  local name="$1"
  local script="$2"
  local log="$TMP_DIR/coq_${name}.log"
  local t0 t1 ms
  t0="$(date +%s%N)"
  if bash "$script" > "$log" 2>&1; then
    t1="$(date +%s%N)"
    ms="$(( (t1 - t0) / 1000000 ))"
    printf "%d\n" "$ms" > "$TMP_DIR/coq_${name}.ms"
    return 0
  else
    t1="$(date +%s%N)"
    ms="$(( (t1 - t0) / 1000000 ))"
    printf "%d\n" "$ms" > "$TMP_DIR/coq_${name}.ms"
    return 1
  fi
}

COQ_PIDS=()
COQ_NAMES=()
for entry in "${COQ_SUITES[@]}"; do
  name="${entry%%:*}"
  script="${entry#*:}"
  COQ_NAMES+=("$name")
  if [[ "$PARALLEL_COQ" -eq 1 ]]; then
    run_coq_suite "$name" "$script" &
    COQ_PIDS+=($!)
  else
    if ! run_coq_suite "$name" "$script"; then
      echo "FAIL: Coq suite '$name' failed. Full log:" >&2
      cat "$TMP_DIR/coq_${name}.log" >&2
      exit 1
    fi
  fi
done

if [[ "$PARALLEL_COQ" -eq 1 ]]; then
  COQ_FAIL=0
  for i in "${!COQ_PIDS[@]}"; do
    name="${COQ_NAMES[$i]}"
    if ! wait "${COQ_PIDS[$i]}"; then
      echo "FAIL: Coq suite '$name' failed. Full log:" >&2
      cat "$TMP_DIR/coq_${name}.log" >&2
      COQ_FAIL=1
    fi
  done
  if [[ "$COQ_FAIL" -ne 0 ]]; then
    exit 1
  fi
fi

for name in "${COQ_NAMES[@]}"; do
  ms="$(cat "$TMP_DIR/coq_${name}.ms")"
  summary="$(grep -E '^PASS:.*(Print Assumptions|verified cleanly)' "$TMP_DIR/coq_${name}.log" | tail -n 1 || true)"
  printf "  [PASS] coq/%-10s (%d.%03ds) %s\n" "$name" "$(( ms / 1000 ))" "$(( ms % 1000 ))" "$summary"
done

COQ_END_NS="$(date +%s%N)"
COQ_MS="$(( (COQ_END_NS - COQ_START_NS) / 1000000 ))"
printf "PASS: 4/4 Coq/CompCert Clight suites built and passed Print Assumptions audit (%d.%03ds).\n" \
  "$(( COQ_MS / 1000 ))" "$(( COQ_MS % 1000 ))"

# ----------------------------------------------------------------------------
# [4/4] Lean 4 full build + #print axioms audit (4/4 modules)
# ----------------------------------------------------------------------------
echo ""
echo "=== [4/4] Lean 4 full build + #print axioms audit (4/4 modules) ==="
LEAN_START_NS="$(date +%s%N)"

LEAN_LOG="$TMP_DIR/lean_build.log"
(
  cd "$SCRIPT_DIR/lean4"
  lake clean
  lake build
) > "$LEAN_LOG" 2>&1 || {
  echo "FAIL: Lean 4 lake build failed. Output:" >&2
  cat "$LEAN_LOG" >&2
  exit 1
}

LEAN_MODS=(
  "SeedProofs/Hash.lean"
  "SeedProofs/Vm.lean"
  "SeedProofs/ProvHolw.lean"
  "SeedProofs/HolLedger.lean"
)

EXPECTED_AXIOM_CHECKS=0
for mod in "${LEAN_MODS[@]}"; do
  c="$(grep -cE '^[[:space:]]*#print[[:space:]]+axioms[[:space:]]+' "$SCRIPT_DIR/lean4/$mod")"
  EXPECTED_AXIOM_CHECKS=$((EXPECTED_AXIOM_CHECKS + c))
done

AXIOM_AUDIT_OUT="$TMP_DIR/lean_axiom_audit.txt"
awk -v expected="$EXPECTED_AXIOM_CHECKS" '
function check_axioms_block(block,   line, n, i, ax) {
  total++
  print block
  line = block
  sub(/^.*depends on axioms:[[:space:]]*\[/, "", line)
  sub(/\][[:space:]]*$/, "", line)
  n = split(line, arr, ",")
  for (i = 1; i <= n; i++) {
    ax = arr[i]
    gsub(/^[[:space:]]+|[[:space:]]+$/, "", ax)
    if (ax == "") continue
    if (ax != "propext" && ax != "Classical.choice" && ax != "Quot.sound") {
      bad++
      printf "DISALLOWED AXIOM: %s (in: %s)\n", ax, block > "/dev/stderr"
    }
    seen[ax] = 1
  }
}
in_axioms_block {
  axioms_buf = axioms_buf " " $0
  if ($0 ~ /\]/) {
    in_axioms_block = 0
    check_axioms_block(axioms_buf)
    axioms_buf = ""
  }
  next
}
/^[[:space:]]*info:.*does not depend on any axioms[[:space:]]*$/ ||
/^[[:space:]]*'\''[^'\'']+'\'' does not depend on any axioms[[:space:]]*$/ {
  total++
  closed++
  print $0
  next
}
/depends on axioms:[[:space:]]*\[/ {
  if ($0 ~ /depends on axioms:[[:space:]]*\[[^\]]*\]/) {
    check_axioms_block($0)
  } else {
    in_axioms_block = 1
    axioms_buf = $0
  }
  next
}
END {
  if (in_axioms_block) {
    printf "FAIL: unclosed depends on axioms block: %s\n", axioms_buf > "/dev/stderr"
    exit 1
  }
  if (bad > 0) {
    exit 1
  }
  if (total != expected) {
    printf "FAIL: expected %d #print axioms reports, saw %d\n", expected, total > "/dev/stderr"
    exit 1
  }
  printf "SUMMARY total=%d closed=%d std_only=%d\n", total, closed, (total - closed)
}
' "$LEAN_LOG" > "$AXIOM_AUDIT_OUT" || {
  echo "FAIL: Lean 4 #print axioms audit failed." >&2
  exit 1
}

if [[ "$PRINT_ALL_AXIOMS" -eq 1 ]]; then
  grep -v '^SUMMARY ' "$AXIOM_AUDIT_OUT"
fi

SUMMARY_LINE="$(grep '^SUMMARY ' "$AXIOM_AUDIT_OUT")"
LEAN_TOTAL="${SUMMARY_LINE#*total=}"; LEAN_TOTAL="${LEAN_TOTAL%% *}"
LEAN_CLOSED="${SUMMARY_LINE#*closed=}"; LEAN_CLOSED="${LEAN_CLOSED%% *}"
LEAN_STD="${SUMMARY_LINE#*std_only=}"; LEAN_STD="${LEAN_STD%% *}"

for mod in "${LEAN_MODS[@]}"; do
  mod_name="${mod%.lean}"
  mod_ns="${mod_name//\//.}"
  mod_count="$(grep -c "'${mod_ns}\." "$AXIOM_AUDIT_OUT" || true)"
  printf "  [PASS] %-22s (%d theorems audited, axioms <= {propext, Classical.choice, Quot.sound})\n" \
    "$mod_ns" "$mod_count"
done

LEAN_END_NS="$(date +%s%N)"
LEAN_MS="$(( (LEAN_END_NS - LEAN_START_NS) / 1000000 ))"
printf "PASS: 4/4 Lean 4 modules built and passed #print axioms audit (%d theorems: %d closed, %d std-only; %d.%03ds).\n" \
  "$LEAN_TOTAL" "$LEAN_CLOSED" "$LEAN_STD" "$(( LEAN_MS / 1000 ))" "$(( LEAN_MS % 1000 ))"

# ----------------------------------------------------------------------------
# Final summary
# ----------------------------------------------------------------------------
TOTAL_END_NS="$(date +%s%N)"
TOTAL_MS="$(( (TOTAL_END_NS - TOTAL_START_NS) / 1000000 ))"

echo ""
echo "========================================================================"
printf "ALL PR-51 DUAL-PROVER CHECKS PASSED in %d.%03ds\n" "$(( TOTAL_MS / 1000 ))" "$(( TOTAL_MS % 1000 ))"
echo "  Tool versions : $COQC_VER | $CCOMP_VER | $LEAN_VER"
echo "  Suites passed : 4/4 Coq/CompCert Clight, 4/4 Lean 4"
echo "  Clight drift  : 4/4 byte-for-byte identical (hash.c, vm.c, hol.c, ledger.c)"
echo "  Lean axioms   : $LEAN_TOTAL/$LEAN_TOTAL <= {propext, Classical.choice, Quot.sound}"
echo "========================================================================"
