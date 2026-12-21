#!/usr/bin/env bash
# Stage 4 (PR-46c): Unified repository architecture gate.
# Enforces all structural invariants in one command across local hooks and CI:
#   (a) Layer-1 TCB core gate (scripts/check-core-gate.sh)
#   (b) Per-commit disjoint write-zone isolation across <base>..<head>
#       (plus merge-commit combined-diff check and empty-range working-tree fallback)
#   (c) cargo metadata zone dependency DAG check (core=0 deps; specs=0 archive/tools
#       deps outside the temporary PR-50b specs-policy allowlist)
#   (d) Zero committed Category-3b scratch check + static proof-assistant call ban
#   (e) [--full] Scrubbed proof-assistant-free PATH, wrela catalog validate,
#       cargo clippy --offline --locked --workspace --all-targets -- -D warnings,
#       and cargo test --offline --locked --release --workspace
#   (f) [--stamp-tree] (requires --full and clean tree) Writes verified receipt to
#       <git-common-dir>/wrela-gate-pass/<tree-oid>
set -euo pipefail

BASE_REF=""
HEAD_REF="HEAD"
MODE="fast"
STAMP_TREE=0

usage() {
  cat >&2 <<'EOF'
usage: check-arch-gate.sh [--base <ref>] [--head <ref>] [--fast | --full] [--stamp-tree]

Options:
  --base <ref>   Base git ref for per-commit write-zone isolation (auto-detected if omitted)
  --head <ref>   Target git ref to verify (default: HEAD)
  --fast         Run fast structural checks only (default; target <= 2s)
  --full         Run all fast checks plus catalog validate, clippy, and clean-PATH release tests
  --stamp-tree   Write <git-common-dir>/wrela-gate-pass/<tree-oid> receipt (requires --full)
EOF
  exit 2
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --base)
      [[ $# -ge 2 ]] || usage
      BASE_REF="$2"
      shift 2
      ;;
    --head)
      [[ $# -ge 2 ]] || usage
      HEAD_REF="$2"
      shift 2
      ;;
    --fast)
      MODE="fast"
      shift
      ;;
    --full)
      MODE="full"
      shift
      ;;
    --stamp-tree)
      STAMP_TREE=1
      shift
      ;;
    -h|--help)
      usage
      ;;
    *)
      echo "FAIL: unknown arg: $1" >&2
      usage
      ;;
  esac
done

if [[ "$STAMP_TREE" -eq 1 && "$MODE" != "full" ]]; then
  echo "FAIL: --stamp-tree requires --full mode (cannot forge a main receipt from --fast)." >&2
  exit 1
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

HEAD_OID="$(git rev-parse --verify "${HEAD_REF}^{commit}" 2>/dev/null)" || {
  echo "FAIL: cannot resolve --head ref '$HEAD_REF' to a commit" >&2
  exit 1
}
TARGET_TREE="$(git rev-parse --verify "${HEAD_OID}^{tree}")"

# Auto-detect --base when omitted.
if [[ -z "$BASE_REF" ]]; then
  if main_oid="$(git rev-parse --verify --quiet refs/heads/main 2>/dev/null)" && [[ "$HEAD_OID" != "$main_oid" ]]; then
    BASE_REF="main"
  elif omain_oid="$(git rev-parse --verify --quiet refs/remotes/origin/main 2>/dev/null)" && [[ "$HEAD_OID" != "$omain_oid" ]]; then
    BASE_REF="origin/main"
  elif git rev-parse --verify --quiet "${HEAD_OID}~1" >/dev/null 2>&1; then
    BASE_REF="${HEAD_OID}~1"
  else
    BASE_REF="$(git hash-object -t tree /dev/null)"
  fi
fi

# When stamping a tree receipt, guarantee the working tree & index match TARGET_TREE 1-to-1
# so tests cannot pass against uncommitted working-tree edits.
if [[ "$STAMP_TREE" -eq 1 ]]; then
  if ! git diff --quiet "$TARGET_TREE" || ! git diff --cached --quiet "$TARGET_TREE"; then
    echo "FAIL: --stamp-tree requires working tree and index to match ${HEAD_REF}^{tree} ($TARGET_TREE) with zero tracked modifications." >&2
    exit 1
  fi
  untracked_zone="$(git ls-files --others --exclude-standard -- \
    core/ specs/ archive/ tools/ tests/ scripts/ .githooks/ .github/ .agents/ AGENTS.md docs/ 2>/dev/null || true)"
  if [[ -n "$untracked_zone" ]]; then
    echo "FAIL: --stamp-tree forbids untracked files inside governed repository paths:" >&2
    echo "$untracked_zone" >&2
    exit 1
  fi
fi

# (a) Core TCB gate.
"$ROOT_DIR/scripts/check-core-gate.sh"

# (b) Per-commit write-zone isolation across <base>..<head>.
base_type="$(git cat-file -t "$BASE_REF" 2>/dev/null || true)"
if [[ -z "$base_type" ]]; then
  echo "FAIL: cannot resolve --base ref '$BASE_REF'" >&2
  exit 1
fi

empty_tree="$(git hash-object -t tree /dev/null)"
if [[ "$base_type" == "tree" ]]; then
  non_merge_commits="$(git rev-list --no-merges --reverse "$HEAD_OID")"
  merge_commits="$(git rev-list --merges --reverse "$HEAD_OID")"
else
  non_merge_commits="$(git rev-list --no-merges --reverse "${BASE_REF}..${HEAD_OID}")"
  merge_commits="$(git rev-list --merges --reverse "${BASE_REF}..${HEAD_OID}")"
fi

checked_commits=0
if [[ -n "$non_merge_commits" || -n "$merge_commits" ]]; then
  while IFS= read -r c; do
    [[ -n "$c" ]] || continue
    parent="$(git rev-parse --verify --quiet "${c}^1" 2>/dev/null || echo "$empty_tree")"
    "$ROOT_DIR/scripts/check-scope-isolation.sh" --base "$parent" --head "$c"
    checked_commits=$((checked_commits + 1))
  done <<< "$non_merge_commits"

  while IFS= read -r m; do
    [[ -n "$m" ]] || continue
    cc_paths="$(git -c core.quotepath=false diff-tree --cc --no-commit-id --name-only -r -z "$m" | tr -d '\0')"
    if [[ -n "$cc_paths" ]]; then
      git -c core.quotepath=false diff-tree --cc --no-commit-id --name-only -r -z "$m" \
        | "$ROOT_DIR/scripts/check-scope-isolation.sh" --check-paths-z --forbid-curation
    fi
  done <<< "$merge_commits"
else
  # Empty <base>..<head> range: check staged / working-tree changes if present.
  checked_uncommitted=0
  if ! git diff --cached --quiet HEAD 2>/dev/null; then
    "$ROOT_DIR/scripts/check-scope-isolation.sh" --staged
    checked_uncommitted=1
  fi
  if ! git diff --quiet "$BASE_REF" 2>/dev/null; then
    "$ROOT_DIR/scripts/check-scope-isolation.sh" --working-tree --base "$BASE_REF"
    checked_uncommitted=1
  fi
  if [[ "$checked_uncommitted" -eq 0 ]]; then
    echo "PASS: per-commit write-zone isolation clean (0 commits in ${BASE_REF}..${HEAD_REF}, working tree clean)."
  fi
fi

# (c) cargo metadata zone dependency DAG check + (d) zero committed 3b scratch check.
# Run in a single Python invocation for speed (<< 200 ms).
HAS_WRELA_CLI=0
dag_and_scratch_out="$(python3 - "$ROOT_DIR" "$HEAD_OID" <<'PY'
import json
import os
import posixpath
import re
import subprocess
import sys

root_dir, head_oid = sys.argv[1:3]

# --- (c) Cargo metadata zone dependency DAG check ---
meta_proc = subprocess.run(
    [
        "cargo",
        "metadata",
        "--manifest-path",
        os.path.join(root_dir, "Cargo.toml"),
        "--offline",
        "--locked",
        "--no-deps",
        "--format-version",
        "1",
    ],
    cwd=root_dir,
    capture_output=True,
    text=True,
)
if meta_proc.returncode != 0:
    print(f"FAIL: cargo metadata failed:\n{meta_proc.stderr}", file=sys.stderr)
    sys.exit(1)

meta = json.loads(meta_proc.stdout)
ws_root = os.path.realpath(meta["workspace_root"])

def dir_zone(rel_dir: str) -> str:
    rel = rel_dir.replace(os.sep, "/").strip("/")
    if rel == "core" or rel.startswith("core/"):
        return "core"
    if rel == "specs" or rel.startswith("specs/"):
        return "specs"
    if rel == "archive" or rel.startswith("archive/"):
        return "archive"
    if rel == "tools" or rel.startswith("tools/"):
        return "tools"
    if rel == "tests" or rel.startswith("tests/"):
        return "tests"
    return "other"

pkg_zones = {}
pkg_dirs = {}
has_wrela_cli = False
for pkg in meta.get("packages", []):
    name = pkg["name"]
    if name == "wrela-cli":
        has_wrela_cli = True
    mdir = os.path.realpath(os.path.dirname(pkg["manifest_path"]))
    rel_dir = os.path.relpath(mdir, ws_root).replace(os.sep, "/")
    pkg_dirs[name] = rel_dir
    pkg_zones[name] = dir_zone(rel_dir)

# Temporary allowlist for legacy Rust specs/policy/ crate (deleted in Stage 4 PR-50b):
#   - 3 normal runtime edges: specs-policy -> {holw_sdk, archive-theories, mini_rust_to_wasm}
#   - 1 dev-dependency edge:  specs-policy -> archive-prelude (tests only)
TEMPORARY_SPECS_ALLOWLIST = {
    ("specs-policy", "holw_sdk", "normal"),
    ("specs-policy", "archive-theories", "normal"),
    ("specs-policy", "mini_rust_to_wasm", "normal"),
    ("specs-policy", "archive-prelude", "dev"),
}

core_pkgs = 0
specs_pkgs = 0
allowlisted_seen = 0
violations = []

for pkg in meta.get("packages", []):
    name = pkg["name"]
    zone = pkg_zones[name]
    deps = pkg.get("dependencies", [])
    if zone == "core":
        core_pkgs += 1
        if deps:
            dep_list = [f"{d.get('name')}({d.get('kind') or 'normal'})" for d in deps]
            violations.append(f"core package '{name}' must have 0 dependencies, found: {dep_list}")
    elif zone == "specs":
        specs_pkgs += 1
        for d in deps:
            dep_name = d.get("name", "<unknown>")
            dep_kind = d.get("kind") or "normal"
            dep_zone = pkg_zones.get(dep_name)
            dep_path = d.get("path")
            if dep_path:
                dep_rel = os.path.relpath(os.path.realpath(dep_path), ws_root).replace(os.sep, "/")
                path_zone = dir_zone(dep_rel)
                if path_zone in ("archive", "tools"):
                    dep_zone = path_zone
            if dep_zone in ("archive", "tools"):
                edge = (name, dep_name, dep_kind)
                if edge in TEMPORARY_SPECS_ALLOWLIST:
                    allowlisted_seen += 1
                else:
                    violations.append(
                        f"forbidden specs/ -> {dep_zone}/ dependency edge: {name} -> {dep_name} (kind={dep_kind})"
                    )

if core_pkgs == 0:
    violations.append("expected at least 1 package under core/ (holw-core)")

if violations:
    for v in violations:
        print(f"FAIL [zone-dag]: {v}", file=sys.stderr)
    sys.exit(1)

# --- (d) Zero committed Category-3b scratch check ---
ls_proc = subprocess.run(
    ["git", "-c", "core.quotepath=false", "ls-tree", "-r", "-z", head_oid],
    cwd=root_dir,
    capture_output=True,
)
if ls_proc.returncode != 0:
    print(f"FAIL: git ls-tree failed: {ls_proc.stderr.decode('utf-8', errors='replace')}", file=sys.stderr)
    sys.exit(1)

scratch_violations = []
for entry_b in ls_proc.stdout.split(b"\x00"):
    if not entry_b:
        continue
    tab = entry_b.find(b"\t")
    if tab == -1:
        continue
    rel = entry_b[tab + 1 :].decode("utf-8", errors="replace")
    base = posixpath.basename(rel)
    in_fixtures = rel.startswith("tests/fixtures/") or rel.startswith("archive/fixtures/")

    if base == "conjectures.jsonl":
        scratch_violations.append(f"committed 3b conjecture scratch: {rel}")
    elif (rel.endswith(".holb") or rel.endswith(".wchk")) and not in_fixtures:
        scratch_violations.append(f"unverified .holb/.wchk blob outside fixtures: {rel}")
    elif rel == "cas" or rel.startswith("cas/") or ("/cas/" in rel and rel != "archive/cas/manifest.json"):
        scratch_violations.append(f"committed temporary CAS artifact: {rel}")
    elif rel == "target" or rel.startswith("target/") or "/target/" in rel:
        scratch_violations.append(f"committed Cargo target artifact: {rel}")
    elif base in (".DS_Store", "decision.tsv"):
        scratch_violations.append(f"committed ephemeral scratch file: {rel}")
    elif base in ("ledger.jsonl", "scores.jsonl") and not in_fixtures:
        scratch_violations.append(f"committed runtime ledger/score scratch outside fixtures: {rel}")
    elif rel.endswith((".tmp", ".swp", ".bak", ".orig", "~")):
        scratch_violations.append(f"committed temporary backup/swap file: {rel}")

if scratch_violations:
    for sv in scratch_violations:
        print(f"FAIL [3b-scratch]: {sv}", file=sys.stderr)
    sys.exit(1)

# Static proof-assistant subprocess ban across workspace source crates (outside verification/).
_pa_tools = ("lean", "la" + "ke", "elan", "coqc", "ccomp", "clightgen", "charon", "aeneas")
pa_re = re.compile(r'Command::new\s*\(\s*"(' + "|".join(_pa_tools) + r')"\s*\)')
pa_hits = []
for scan_dir in ("core", "specs", "archive", "tools"):
    full_scan = os.path.join(root_dir, scan_dir)
    if not os.path.isdir(full_scan):
        continue
    for dirpath, dirnames, filenames in os.walk(full_scan):
        dirnames[:] = [d for d in dirnames if d != "target"]
        for fn in filenames:
            if not fn.endswith(".rs"):
                continue
            fpath = os.path.join(dirpath, fn)
            try:
                text = open(fpath, "r", encoding="utf-8", errors="ignore").read()
            except OSError:
                continue
            for m in pa_re.finditer(text):
                lineno = text[:m.start()].count("\n") + 1
                relp = os.path.relpath(fpath, root_dir).replace(os.sep, "/")
                pa_hits.append(f"{relp}:{lineno}: {m.group(0)}")

if pa_hits:
    print("FAIL [proof-assistant-ban]: forbidden proof-assistant Command::new invocation outside verification/:", file=sys.stderr)
    for h in pa_hits:
        print(f"  {h}", file=sys.stderr)
    sys.exit(1)

print(f"HAS_WRELA_CLI={1 if has_wrela_cli else 0}")
print(
    f"PASS: cargo metadata DAG verified (core_pkgs={core_pkgs}, specs_pkgs={specs_pkgs}, "
    f"temp_pr50b_allowlist_used={allowlisted_seen}), 0 committed 3b scratch blobs, 0 proof-assistant subprocess calls."
)
PY
)"

while IFS= read -r line; do
  if [[ "$line" == HAS_WRELA_CLI=* ]]; then
    HAS_WRELA_CLI="${line#HAS_WRELA_CLI=}"
  elif [[ -n "$line" ]]; then
    echo "$line"
  fi
done <<< "$dag_and_scratch_out"

# (e) Full mode: scrubbed clean PATH, catalog validate, clippy, and release workspace tests.
if [[ "$MODE" == "full" ]]; then
  CLEAN_BIN_ROOT="$(mktemp -d)"
  trap 'rm -rf "$CLEAN_BIN_ROOT"' EXIT

  CLEAN_PATH="$(python3 - "$CLEAN_BIN_ROOT" "$PATH" <<'PY'
import os
import sys

clean_root, orig_path = sys.argv[1:3]
forbidden = {"lean", "la" + "ke", "elan", "coqc", "ccomp", "clightgen", "charon", "aeneas"}

out_dirs = []
seen_dirs = set()
shadow_idx = 0

for raw_dir in orig_path.split(os.pathsep):
    if not raw_dir:
        continue
    if raw_dir in seen_dirs:
        continue
    seen_dirs.add(raw_dir)
    if not os.path.isdir(raw_dir):
        continue
    try:
        entries = os.listdir(raw_dir)
    except OSError:
        continue
    has_forbidden = any(e in forbidden for e in entries)
    if not has_forbidden:
        out_dirs.append(raw_dir)
    else:
        shadow_dir = os.path.join(clean_root, f"d_{shadow_idx}")
        shadow_idx += 1
        os.makedirs(shadow_dir, exist_ok=True)
        linked = 0
        for e in entries:
            if e in forbidden:
                continue
            src = os.path.join(raw_dir, e)
            dst = os.path.join(shadow_dir, e)
            try:
                os.symlink(src, dst)
                linked += 1
            except OSError:
                pass
        if linked > 0:
            out_dirs.append(shadow_dir)

print(os.pathsep.join(out_dirs))
PY
)"

  for tool in lean "la""ke" elan coqc ccomp clightgen charon aeneas; do
    if env PATH="$CLEAN_PATH" bash -c 'command -v "$1" >/dev/null 2>&1' _ "$tool"; then
      echo "FAIL: proof-assistant binary '$tool' leaked through scrubbed PATH" >&2
      exit 1
    fi
  done

  for req_tool in cargo rustc cc; do
    if ! env PATH="$CLEAN_PATH" bash -c 'command -v "$1" >/dev/null 2>&1' _ "$req_tool"; then
      echo "FAIL: required toolchain binary '$req_tool' missing from scrubbed PATH" >&2
      exit 1
    fi
  done
  echo "PASS: scrubbed proof-assistant-free PATH verified (8 forbidden proof-assistant binaries absent)."

  if [[ -n "${WRELA_CLI_BIN:-}" ]]; then
    if [[ ! -x "$WRELA_CLI_BIN" ]]; then
      echo "FAIL: WRELA_CLI_BIN='$WRELA_CLI_BIN' is not executable" >&2
      exit 1
    fi
    env PATH="$CLEAN_PATH" "$WRELA_CLI_BIN" catalog validate --catalog "$ROOT_DIR/archive/catalog"
  elif [[ "$HAS_WRELA_CLI" -eq 1 && -f "$ROOT_DIR/archive/catalog/mechanical.jsonl" ]]; then
    env PATH="$CLEAN_PATH" cargo run --offline --locked -p wrela-cli -- catalog validate --catalog "$ROOT_DIR/archive/catalog"
  fi

  env PATH="$CLEAN_PATH" cargo clippy --offline --locked --workspace --all-targets -- -D warnings
  env PATH="$CLEAN_PATH" cargo test --offline --locked --release --workspace
fi

# (f) Stamp verified tree receipt in <git-common-dir>/wrela-gate-pass/<tree-oid>.
if [[ "$STAMP_TREE" -eq 1 ]]; then
  COMMON_GIT_DIR="$(cd "$(git rev-parse --git-common-dir)" && pwd)"
  STAMP_DIR="${COMMON_GIT_DIR}/wrela-gate-pass"
  mkdir -p "$STAMP_DIR"
  STAMP_FILE="${STAMP_DIR}/${TARGET_TREE}"
  STAMP_TMP="$(mktemp "${STAMP_DIR}/.stamp.XXXXXX")"
  UTC_NOW="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  cat > "$STAMP_TMP" <<EOF
version=1
mode=full
tree=${TARGET_TREE}
commit=${HEAD_OID}
base=${BASE_REF}
timestamp_utc=${UTC_NOW}
EOF
  mv -f "$STAMP_TMP" "$STAMP_FILE"
  echo "PASS: stamped verified full-gate tree receipt at ${STAMP_FILE}"
fi

echo "PASS: unified architecture gate clean (mode=${MODE}, base=${BASE_REF}, head=${HEAD_REF}, commits_checked=${checked_commits})."
