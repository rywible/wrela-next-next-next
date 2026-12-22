#!/usr/bin/env bash
# Offline verification script for Stage 4 PR-51 Shard 7:
# Coq/CompCert Clight kernel soundness verification of core/seed/{hol,ledger}.c (Obligation (d)).
#
# Checks:
#   1. Zero source drift: `clightgen -normalize -std=c99` matches `hol_clight.v` and `ledger_clight.v` byte-for-byte.
#   2. Zero proof escapes: no Admitted/Axiom/Axioms/Parameter/Parameters/Conjecture/admit/sorry/Unsafe in any .v file.
#   3. Clean parallel rebuild (`make clean && make -j 4`, timeout 90s/file, total <= 60s).
#   4. `Print Assumptions` audit confirming ZERO local axioms (only closed or standard Coq/CompCert axioms).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="${REPO_ROOT:-$(cd "$SCRIPT_DIR/../../../.." && pwd)}"
CC_DIR="${CC_DIR:-$HOME/.cache/wrela-tools/CompCert}"
JOBS="${JOBS:-4}"
MAX_BUILD_SECS="${MAX_BUILD_SECS:-60}"

export PATH="$HOME/.local/bin:$PATH"
if ! command -v coqc >/dev/null 2>&1 || ! command -v clightgen >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1; then
    eval "$(opam env --switch=wrela-compcert 2>/dev/null || opam env)"
  fi
fi

if [[ ! -d "$CC_DIR/cfrontend" ]]; then
  echo "FAIL: CompCert Coq libraries not found at CC_DIR='$CC_DIR'" >&2
  exit 1
fi

for bin in coqc clightgen make timeout python3; do
  if ! command -v "$bin" >/dev/null 2>&1; then
    echo "FAIL: required binary '$bin' not found on PATH" >&2
    exit 1
  fi
done

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [1/4] Checking clightgen (-normalize -std=c99) parity against core/seed/{hol,ledger}.c ==="
if [[ ! -f "$REPO_ROOT/core/seed/hol.c" ]] || [[ ! -f "$REPO_ROOT/core/seed/ledger.c" ]]; then
  echo "FAIL: cannot find core/seed/{hol,ledger}.c under REPO_ROOT='$REPO_ROOT'" >&2
  exit 1
fi
(
  cd "$REPO_ROOT"
  timeout 90 clightgen -normalize -std=c99 -o "$TMP_DIR/hol_clight_regen.v" core/seed/hol.c
  timeout 90 clightgen -normalize -std=c99 -o "$TMP_DIR/ledger_clight_regen.v" core/seed/ledger.c
)
diff -u "$SCRIPT_DIR/hol_clight.v" "$TMP_DIR/hol_clight_regen.v"
diff -u "$SCRIPT_DIR/ledger_clight.v" "$TMP_DIR/ledger_clight_regen.v"
echo "PASS: hol_clight.v and ledger_clight.v match clightgen -normalize -std=c99 byte-for-byte."

echo "=== [2/4] Scanning all .v sources for forbidden proof escapes (comment-stripped) ==="
python3 - "$SCRIPT_DIR"/hol_clight.v "$SCRIPT_DIR"/ledger_clight.v "$SCRIPT_DIR"/HolModel.v "$SCRIPT_DIR"/HolSoundness.v "$SCRIPT_DIR"/LedgerSoundness.v "$SCRIPT_DIR"/ClightBridge.v <<'PY'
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
    print("FAIL: forbidden proof escape keyword found:", file=sys.stderr)
    for h in hits:
        print(f"  {h}", file=sys.stderr)
    sys.exit(1)
PY
echo "PASS: 0 occurrences of Admitted/Axiom/Axioms/Parameter/Parameters/Conjecture/admit/sorry/Unsafe."

echo "=== [3/4] Running clean parallel Coq build (make clean && make -j ${JOBS}, budget <= ${MAX_BUILD_SECS}s) ==="
make -C "$SCRIPT_DIR" CC_DIR="$CC_DIR" clean >/dev/null
START_NS="$(date +%s%N)"
make -C "$SCRIPT_DIR" CC_DIR="$CC_DIR" -j "${JOBS}" TIMEOUT="timeout 90" all
END_NS="$(date +%s%N)"
ELAPSED_MS=$(( (END_NS - START_NS) / 1000000 ))
ELAPSED_S=$(( ELAPSED_MS / 1000 ))
ELAPSED_REM=$(( ELAPSED_MS % 1000 ))
printf "PASS: clean parallel Coq rebuild succeeded in %d.%03ds.\n" "$ELAPSED_S" "$ELAPSED_REM"
if (( ELAPSED_MS > MAX_BUILD_SECS * 1000 )); then
  echo "FAIL: build time ${ELAPSED_S}.${ELAPSED_REM}s exceeded ${MAX_BUILD_SECS}s budget." >&2
  exit 1
fi

echo "=== [4/4] Running Print Assumptions audit on all exported Obligation (d) & Clight theorems ==="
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
  -R "$SCRIPT_DIR" WrelaHolLedger
)

cat > "$TMP_DIR/audit_assumptions.v" <<'COQEOF'
From WrelaHolLedger Require Import HolModel HolSoundness LedgerSoundness ClightBridge.

(* HolModel core theorems *)
Print Assumptions encode_pkg_injective.
Print Assumptions false_never_holds.
Print Assumptions extend_model_const.
Print Assumptions extend_model_type.
Print Assumptions HolDerivable_sound.
Print Assumptions C_PROV_HOLW_sem_sound.

(* HolSoundness theorems (14 ProofOps, reflection, rollback, collision guards #1 & #2) *)
Print Assumptions core_c_new_invariant.
Print Assumptions hol_insert_thm_collision_guard.
Print Assumptions hol_insert_thm_preserves_invariant.
Print Assumptions hol_exec_op_preserves_invariant.
Print Assumptions hol_exec_op_rejects_bad_axiom.
Print Assumptions hol_reg_chk_body_collision_guard.
Print Assumptions hol_reg_chk_body_checks_pin.
Print Assumptions hol_reg_chk_body_checks_shape.
Print Assumptions hol_reg_chk_body_checks_non_vacuous.
Print Assumptions hol_reg_chk_body_preserves_invariant.
Print Assumptions hol_admit_chk_body_preserves_invariant.
Print Assumptions hol_rollback_exact.
Print Assumptions hol_rollback_preserves_invariant.
Print Assumptions pinned_reflect_checker_sound.

(* LedgerSoundness theorems (transactions, replay, all 4 §4.6 collision guards, trace soundness) *)
Print Assumptions commit_tx_rollback_exact.
Print Assumptions commit_tx_preserves_invariant.
Print Assumptions core_c_admit_preserves_invariant.
Print Assumptions core_c_register_checker_preserves_invariant.
Print Assumptions core_c_replay_preserves_invariant.
Print Assumptions core_c_replay_collision_guard.
Print Assumptions cas_put_collision_guard.
Print Assumptions cas_read_collision_guard.
Print Assumptions all_four_collision_guards.
Print Assumptions adversarial_zero_oracle_collision_guards.
Print Assumptions kernel_trace_invariant.
Print Assumptions kernel_trace_sound.
Print Assumptions kernel_never_admits_false.
Print Assumptions kernel_holb_trace_sound_unconditional.

(* ClightBridge theorems (pin/ABI/constants + CompCert Clight.step2 operational refinement) *)
Print Assumptions hol_clight_pin_exact.
Print Assumptions hol_clight_root_exts_exact.
Print Assumptions hol_clight_domain_tags_exact.
Print Assumptions ledger_clight_domain_tags_exact.
Print Assumptions hol_clight_abi_struct_layout.
Print Assumptions clight_security_constants_verified.
Print Assumptions f_hol_mark_clight_correct.
Print Assumptions f_hol_rollback_counters_clight_correct.
Print Assumptions f_core_c_last_vm_clight_correct.
Print Assumptions f_core_c_has_thm_clight_correct.
Print Assumptions f_hol_admit_chk_body_clight_unknown.
Print Assumptions f_hol_admit_chk_body_clight_reject.
Print Assumptions f_hol_admit_chk_body_clight_accept.
Print Assumptions f_rd_u8_clight_oob.
Print Assumptions f_rd_u8_clight_ok.
Print Assumptions f_core_c_admit_clight_reject_bad_kind.
Print Assumptions f_core_c_admit_clight_delegate.
Print Assumptions f_core_c_register_checker_clight_correct.
COQEOF

ASSUMP_OUT="$TMP_DIR/assumptions.txt"
timeout 90 coqc "${COQFLAGS[@]}" "$TMP_DIR/audit_assumptions.v" > "$ASSUMP_OUT"
cat "$ASSUMP_OUT"

python3 - "$ASSUMP_OUT" <<'PY'
import re, sys

text = open(sys.argv[1], "r", encoding="utf-8").read()
allowed = {
    "Classical_Prop.classic",
    "ClassicalEpsilon.constructive_indefinite_description",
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
closed = 0
in_axioms = False
for raw_line in text.splitlines():
    line = raw_line.strip()
    if not line:
        continue
    if line == "Closed under the global context":
        sections += 1
        closed += 1
        in_axioms = False
        continue
    if line == "Axioms:":
        sections += 1
        in_axioms = True
        continue
    if line.startswith("Section Variables:") or line.startswith("Opaque constants:"):
        bad.append(line)
        continue
    if in_axioms and ":" in line:
        name = line.split(":", 1)[0].strip()
        if re.match(r"^[A-Za-z0-9_.']+$", name):
            if name not in allowed:
                bad.append(line)

expected = 52
if sections != expected:
    print(f"FAIL: expected {expected} Print Assumptions sections, saw {sections}", file=sys.stderr)
    sys.exit(1)

if bad:
    print("FAIL: unexpected non-standard assumptions detected:", file=sys.stderr)
    for b in bad:
        print(f"  {b}", file=sys.stderr)
    sys.exit(1)

print(f"PASS: all {sections} Print Assumptions outputs verified ({closed} closed, {sections - closed} standard Coq/CompCert axioms only, ZERO local axioms).")
PY

printf "=== ALL CHECKS PASSED (%d.%03ds clean build) ===\n" "$ELAPSED_S" "$ELAPSED_REM"
