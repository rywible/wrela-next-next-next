#!/usr/bin/env bash
# Mechanical boundary and write-zone check for Wrela RSI Step 1 (builder) and Step 2 (curator).
# Tightened in Stage 4 PR-46c / PR-50 / PR-50b: delegates sole Layer-0 C99 core/seed/ TCB,
# zero-edge specs/->archive/|tools/ DAG, per-commit isolation, and scratch checks to
# scripts/check-arch-gate.sh --fast, blocks edits to kernel governance paths
# (AGENTS.md, .agents/, .githooks/, .github/, gate/merge scripts) from builder/curator
# zones, and forbids Coq/CompCert/Lean/Aeneas subprocess invocations outside verification/.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)"
BASE_REF=""
ZONE="builder"
ALLOW_SPECS=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --base) BASE_REF="${2:?missing ref after --base}"; shift 2 ;;
    --zone) ZONE="${2:?missing zone after --zone}"; shift 2 ;;
    --allow-specs) ALLOW_SPECS=1; shift ;;
    -h|--help)
      echo "usage: check-rsi-boundaries.sh [--base <git-ref>] [--zone builder|curator] [--allow-specs]" >&2
      exit 0
      ;;
    *) echo "unknown arg: $1" >&2; exit 2 ;;
  esac
done

case "$ZONE" in
  builder|curator) ;;
  *) echo "FAIL: --zone must be 'builder' or 'curator' (got '$ZONE')" >&2; exit 2 ;;
esac

cd "$ROOT_DIR"

# 1. Run unified architecture gate (--fast): enforces check-core-gate.sh, per-commit
#    write-zone isolation, cargo metadata zone DAG, zero committed 3b scratch, and
#    proof-assistant subprocess bans.
if [[ -n "$BASE_REF" ]]; then
  "$ROOT_DIR/scripts/check-arch-gate.sh" --base "$BASE_REF" --fast
else
  "$ROOT_DIR/scripts/check-arch-gate.sh" --fast
fi

# 2. Enforce zone-specific file boundaries across branch commits, working tree, and untracked files.
KERNEL_PROTECTED_RE='^(core/|docs/tcb\.(lock|md)$|AGENTS\.md$|\.agents/|\.githooks/|\.github/|verification/|rust-toolchain\.toml$|scripts/(check-core-gate|check-scope-isolation|test-scope-isolation|check-arch-gate|test-arch-gate|merge-to-main|verify-kseed-release)\.sh$)'

changed="$({
  if [[ -n "$BASE_REF" ]]; then
    git diff --name-only "$BASE_REF"...HEAD
  fi
  git diff --name-only HEAD
  git diff --cached --name-only HEAD
  git ls-files --others --exclude-standard -- \
    core/ docs/tcb.lock docs/tcb.md AGENTS.md .agents/ .githooks/ .github/ \
    verification/ rust-toolchain.toml scripts/ specs/ archive/ tools/ tests/
} | sort -u)"

if echo "$changed" | grep -Eq "$KERNEL_PROTECTED_RE"; then
  echo "FAIL: RSI diff (zone=$ZONE) modified protected kernel/governance files:" >&2
  echo "$changed" | grep -E "$KERNEL_PROTECTED_RE" >&2
  exit 1
fi

if [[ "$ZONE" == "builder" ]]; then
  if [[ "$ALLOW_SPECS" -eq 0 ]] && echo "$changed" | grep -Eq '^specs/'; then
    echo "FAIL: builder zone modified specs/ without --allow-specs:" >&2
    echo "$changed" | grep -E '^specs/' >&2
    exit 1
  fi
  if echo "$changed" | grep -Eq '^archive/catalog/curated/'; then
    echo "FAIL: builder zone (Step 1) must not edit archive/catalog/curated/ (use Step 2 blind curator):" >&2
    echo "$changed" | grep -E '^archive/catalog/curated/' >&2
    exit 1
  fi
elif [[ "$ZONE" == "curator" ]]; then
  non_curated="$(echo "$changed" | grep -Ev '^(archive/catalog/curated/|$)' || true)"
  if [[ -n "$non_curated" ]]; then
    echo "FAIL: curator zone (Step 2) may edit ONLY archive/catalog/curated/:" >&2
    echo "$non_curated" >&2
    exit 1
  fi
fi

# 3. Forbid Lean, Coq, CompCert, Charon, and Aeneas subprocess invocations outside verification/.
if grep -rnE 'Command::new\s*\(\s*"(lean|lake|elan|coqc|ccomp|clightgen|charon|aeneas)"\s*\)' archive/ tools/ core/ specs/ 2>/dev/null; then
  echo "FAIL: forbidden proof-assistant subprocess invocation (lean/lake/elan/coqc/ccomp/clightgen/charon/aeneas) outside verification/" >&2
  exit 1
fi

# 4. Forbid newly introduced conditional checker bridge bypasses in RSI diffs.
if [[ -n "$BASE_REF" ]]; then
  if { git diff "$BASE_REF"...HEAD -- archive/ tools/; git diff HEAD -- archive/ tools/; } | grep -E '^\+' | grep -Eq 'allow_checker_bridge|conditional_bridge\s*:\s*true'; then
    echo "FAIL: RSI diff introduces conditional checker bridge bypass" >&2
    exit 1
  fi
fi

echo "PASS: Wrela RSI boundary checks clean (zone=$ZONE)."
