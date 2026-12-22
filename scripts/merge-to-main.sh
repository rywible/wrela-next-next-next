#!/usr/bin/env bash
# Stage 4 (PR-46c): Verified merge helper into `main`.
# Guarantees the exact tree merged into `main` passes `scripts/check-arch-gate.sh --base main --full --stamp-tree`,
# so `.githooks/pre-merge-commit` and `.githooks/reference-transaction` see a bit-identical tree receipt.
set -euo pipefail

BRANCH=""
MERGE_MSG=""

usage() {
  echo "usage: merge-to-main.sh <branch> [--message <commit-message>]" >&2
  exit 2
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --message|-m)
      [[ $# -ge 2 ]] || usage
      MERGE_MSG="$2"
      shift 2
      ;;
    -h|--help)
      usage
      ;;
    -*)
      echo "FAIL: unknown option: $1" >&2
      usage
      ;;
    *)
      if [[ -z "$BRANCH" ]]; then
        BRANCH="$1"
        shift
      else
        usage
      fi
      ;;
  esac
done

[[ -n "$BRANCH" ]] || usage

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

MAIN_OID="$(git rev-parse --verify --quiet refs/heads/main)" || {
  echo "FAIL: local branch 'main' does not exist" >&2
  exit 1
}
BRANCH_OID="$(git rev-parse --verify --quiet "${BRANCH}^{commit}")" || {
  echo "FAIL: branch or ref '$BRANCH' does not resolve to a commit" >&2
  exit 1
}

if [[ "$BRANCH" == "main" || "$BRANCH_OID" == "$MAIN_OID" ]]; then
  echo "FAIL: '$BRANCH' has no new commits ahead of 'main'" >&2
  exit 1
fi

# Require clean working tree & index so the verified tree is unambiguous.
if ! git diff --quiet HEAD || ! git diff --cached --quiet HEAD; then
  echo "FAIL: working tree or index has uncommitted tracked changes; commit or stash them first." >&2
  exit 1
fi
untracked_zone="$(git ls-files --others --exclude-standard -- \
  kernel/ specs/ archive/ tools/ tests/ scripts/ .githooks/ .github/ .agents/ AGENTS.md docs/ 2>/dev/null || true)"
if [[ -n "$untracked_zone" ]]; then
  echo "FAIL: untracked files exist in governed directories; remove or commit them before merging:" >&2
  echo "$untracked_zone" >&2
  exit 1
fi

# Require main to be an ancestor of <branch> so `git merge --no-ff <branch>` produces
# a merge commit whose tree OID is 100% bit-identical to `<branch>^{tree}`.
if ! git merge-base --is-ancestor refs/heads/main "$BRANCH_OID"; then
  echo "FAIL: '$BRANCH' has diverged from 'main'." >&2
  echo "Rebase '$BRANCH' onto 'main' (or merge 'main' into '$BRANCH') first so the tested tree OID matches the merge commit tree 1-to-1." >&2
  exit 1
fi

CUR_BRANCH="$(git symbolic-ref --quiet --short HEAD 2>/dev/null || true)"
CUR_WORKTREE="$(pwd -P)"

# Fail early if `main` is already checked out in a different worktree.
if [[ "$CUR_BRANCH" != "main" ]]; then
  other_main_wt="$(git worktree list --porcelain | awk -v cur="$CUR_WORKTREE" '
    /^worktree / { wt = substr($0, 10) }
    /^branch refs\/heads\/main$/ { if (wt != cur) print wt }
  ')"
  if [[ -n "$other_main_wt" ]]; then
    echo "FAIL: 'main' is already checked out in another worktree: $other_main_wt" >&2
    echo "Run ./scripts/merge-to-main.sh $BRANCH from that worktree." >&2
    exit 1
  fi
fi

ORIG_REF="${CUR_BRANCH:-$(git rev-parse HEAD)}"
RESTORE_ON_ERR=0
cleanup_on_err() {
  local rc=$?
  if [[ "$rc" -ne 0 && "$RESTORE_ON_ERR" -eq 1 ]]; then
    git checkout -q "$ORIG_REF" 2>/dev/null || true
  fi
}
trap cleanup_on_err EXIT

# Check out the target branch (or detached commit if ref is not a local branch) so
# check-arch-gate.sh --full --stamp-tree builds and tests the exact tree to be merged.
if [[ "$(git rev-parse HEAD)" != "$BRANCH_OID" ]]; then
  RESTORE_ON_ERR=1
  if git show-ref --verify --quiet "refs/heads/${BRANCH}"; then
    git checkout -q "$BRANCH"
  else
    git checkout -q --detach "$BRANCH_OID"
  fi
fi

"$ROOT_DIR/scripts/check-arch-gate.sh" --base main --full --stamp-tree

git checkout -q main
RESTORE_ON_ERR=0

msg="${MERGE_MSG:-merge: ${BRANCH}}"
git merge --no-ff "$BRANCH" -m "$msg"

NEW_MAIN="$(git rev-parse HEAD)"
NEW_TREE="$(git rev-parse "HEAD^{tree}")"
COMMON_GIT_DIR="$(cd "$(git rev-parse --git-common-dir)" && pwd)"
echo "PASS: merged '${BRANCH}' into 'main' (commit=${NEW_MAIN}, tree=${NEW_TREE}, receipt=${COMMON_GIT_DIR}/wrela-gate-pass/${NEW_TREE})."

hooks_path="$(git config --get core.hooksPath 2>/dev/null || true)"
if [[ "$hooks_path" != ".githooks" ]]; then
  echo "NOTE: local git hooks are not yet enabled; activate with: git config core.hooksPath .githooks"
fi
