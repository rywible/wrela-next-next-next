#!/usr/bin/env bash
# Offline Coq/CompCert verification harness for core/seed/vm.c (PR-51 Shard 3).
# Checks:
#   1. Exact clightgen (-normalize -std=c99) reproducibility of vm_clight.v from core/seed/vm.c
#   2. Zero Admitted / Axiom / Parameter / Conjecture / admit in all *.v files
#   3. Clean build of all 7 Coq proof modules with timeout 90 coqc (budget <= 45s)
#   4. Print Assumptions audit (pure VmSpec theorems closed; Clight theorems only standard Coq/CompCert axioms)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="${REPO_ROOT:-$(cd "$SCRIPT_DIR/../../../.." && pwd)}"
COMPCERT_DIR="${COMPCERT_DIR:-$HOME/.cache/wrela-tools/CompCert}"
JOBS="${JOBS:-6}"
MAX_COMPILE_SECS="${MAX_COMPILE_SECS:-45}"

export PATH="$HOME/.local/bin:$PATH"
if ! command -v coqc >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1; then
    eval "$(opam env --switch=wrela-compcert)"
  fi
fi

command -v clightgen >/dev/null 2>&1 || { echo "ERROR: clightgen not found in PATH" >&2; exit 1; }
command -v coqc >/dev/null 2>&1 || { echo "ERROR: coqc not found in PATH" >&2; exit 1; }
[[ -d "$COMPCERT_DIR/cfrontend" ]] || { echo "ERROR: CompCert directory not found: $COMPCERT_DIR" >&2; exit 1; }
[[ -f "$REPO_ROOT/core/seed/vm.c" ]] || { echo "ERROR: core/seed/vm.c not found under REPO_ROOT: $REPO_ROOT" >&2; exit 1; }

COQFLAGS=(
  -R "$COMPCERT_DIR/lib" compcert.lib
  -R "$COMPCERT_DIR/common" compcert.common
  -R "$COMPCERT_DIR/x86_64" compcert.x86_64
  -R "$COMPCERT_DIR/x86" compcert.x86
  -R "$COMPCERT_DIR/backend" compcert.backend
  -R "$COMPCERT_DIR/cfrontend" compcert.cfrontend
  -R "$COMPCERT_DIR/driver" compcert.driver
  -R "$COMPCERT_DIR/cparser" compcert.cparser
  -R "$COMPCERT_DIR/export" compcert.export
  -R "$COMPCERT_DIR/flocq" Flocq
  -R "$COMPCERT_DIR/MenhirLib" MenhirLib
  -R "$SCRIPT_DIR" WrelaVm
)

TMPDIR_WORK="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

cd "$SCRIPT_DIR"

echo "== [1/4] Checking clightgen (-normalize -std=c99) parity against core/seed/vm.c =="
(cd "$REPO_ROOT" && clightgen -normalize -std=c99 -o "$TMPDIR_WORK/vm_clight.v" core/seed/vm.c)
diff -u "$SCRIPT_DIR/vm_clight.v" "$TMPDIR_WORK/vm_clight.v"
echo "PASS: vm_clight.v matches core/seed/vm.c byte-for-byte."

echo "== [2/4] Scanning *.v for Admitted/Axiom/Parameter/Conjecture/admit =="
if grep -rnE '\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|admit)\b' "$SCRIPT_DIR"/*.v; then
  echo "ERROR: Forbidden proof keyword detected." >&2
  exit 1
fi
echo "PASS: Zero forbidden proof keywords."

echo "== [3/4] Clean Coq/CompCert build (max -j $JOBS, timeout 90s/file, budget <= ${MAX_COMPILE_SECS}s) =="
make clean >/dev/null
START_NS="$(date +%s%N)"
make -j "$JOBS" COMPCERT_DIR="$COMPCERT_DIR" REPO_ROOT="$REPO_ROOT"
END_NS="$(date +%s%N)"
ELAPSED_MS="$(( (END_NS - START_NS) / 1000000 ))"
ELAPSED_SECS="$(( ELAPSED_MS / 1000 ))"
ELAPSED_REM="$(( ELAPSED_MS % 1000 ))"
printf "PASS: Full coq/vm build succeeded in %d.%03ds.\n" "$ELAPSED_SECS" "$ELAPSED_REM"
if (( ELAPSED_MS > MAX_COMPILE_SECS * 1000 )); then
  echo "ERROR: Total compile time (${ELAPSED_SECS}.${ELAPSED_REM}s) exceeded ${MAX_COMPILE_SECS}s budget." >&2
  exit 1
fi

echo "== [4/4] Auditing Print Assumptions across all exported theorems =="
cat > "$TMPDIR_WORK/CheckAssumptions.v" <<'EOF'
Require Import WrelaVm.VmSpec WrelaVm.VmClightHelpers WrelaVm.VmClightStep2 WrelaVm.VmClightProof.

(* Pure VmSpec theorems: expected Closed under the global context *)
Print Assumptions vm_run_detailed_status_eq.
Print Assumptions vm_run_ro_frame.
Print Assumptions vm_run_mem_hi_zero_invariant.
Print Assumptions vm_run_fuel_bound.
Print Assumptions vm_run_max_chk_fuel_bound.
Print Assumptions vm_run_compose.
Print Assumptions vm_run_loop_ind.

(* CompCert Clight helper & VM refinement theorems: zero local axioms *)
Print Assumptions f_le_rd16_correct.
Print Assumptions f_le_rd32_correct.
Print Assumptions f_le_rd64_correct.
Print Assumptions f_le_wr16_correct.
Print Assumptions f_le_wr32_correct.
Print Assumptions f_le_wr64_correct.
Print Assumptions f_vm_ret_correct.
Print Assumptions step_loop_body_oof.
Print Assumptions step_loop_body_pos.
Print Assumptions vm_loop_correct.
Print Assumptions f_vm_run_detailed_correct.
Print Assumptions f_vm_run_refines_vm_run_spec.
Print Assumptions f_vm_run_max_chk_fuel_safe.
EOF

ASSUMP_OUT="$TMPDIR_WORK/assumptions.txt"
timeout 90 coqc "${COQFLAGS[@]}" "$TMPDIR_WORK/CheckAssumptions.v" > "$ASSUMP_OUT"
cat "$ASSUMP_OUT"

# Verify pure VmSpec theorems (first 7) are strictly closed and Clight theorems (13) have only standard axioms
CLOSED_COUNT="$(grep -c '^Closed under the global context$' "$ASSUMP_OUT" || true)"
AXIOMS_HDR_COUNT="$(grep -c '^Axioms:$' "$ASSUMP_OUT" || true)"
if [[ "$CLOSED_COUNT" -ne 7 ]] || [[ "$AXIOMS_HDR_COUNT" -ne 13 ]]; then
  echo "ERROR: Expected 7 closed VmSpec theorems and 13 Clight theorem blocks, found closed=$CLOSED_COUNT axioms_hdr=$AXIOMS_HDR_COUNT." >&2
  exit 1
fi
if grep -qE '^(Section Variables|Opaque constants):' "$ASSUMP_OUT"; then
  echo "ERROR: Unexpected Section Variables or Opaque constants in Print Assumptions." >&2
  exit 1
fi

# Verify no unexpected/local axioms exist anywhere in Print Assumptions output
BAD_AXIOMS="$(
  grep -v '^Axioms:$' "$ASSUMP_OUT" \
    | grep -E '^[A-Za-z0-9_.]+\s*:' \
    | sed 's/\s*:.*$//' \
    | sort -u \
    | grep -Ev '^(Classical_Prop\.classic|ClassicalDedekindReals\.sig_not_dec|ClassicalDedekindReals\.sig_forall_dec|FunctionalExtensionality\.functional_extensionality_dep|Events\.external_functions_sem|Events\.inline_assembly_sem|ProofIrrelevance\.proof_irrelevance)$' \
    || true
)"
if [[ -n "$BAD_AXIOMS" ]]; then
  echo "ERROR: Unexpected/non-standard axioms found:" >&2
  echo "$BAD_AXIOMS" >&2
  exit 1
fi

echo "PASS: All Print Assumptions verified (7/7 VmSpec closed, 13/13 Clight theorems zero local axioms)."
