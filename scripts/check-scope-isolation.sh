#!/usr/bin/env bash
# Stage 4 (PR-43, tightened in PR-46c): Mechanical disjoint write-zone isolation gate.
# Enforces that every diff touches at most one non-neutral write zone:
#   kernel | specs | archive-proofs | catalog-curation
# Supports:
#   check-scope-isolation.sh <base-ref>
#   check-scope-isolation.sh --base <base-ref> [--head <head-ref>]
#   check-scope-isolation.sh --staged
#   check-scope-isolation.sh --working-tree [--base <base-ref>]
#   check-scope-isolation.sh --check-paths-z [--forbid-curation]
# Uses --no-renames --raw -z (no path stripping) so cross-zone moves, symlinks,
# and trailing-whitespace filenames cannot bypass classification or validation.
# When catalog-curation is touched, enforces that every curated card at the
# target commit/index has a canonical <domain>/<thm_hash_16>.json path, valid
# status/superseded_by, pre-existing base thm_hash, and globally unique active
# canonical_name.
set -euo pipefail

MODE="commits"
BASE_REF=""
HEAD_REF="HEAD"
HEAD_EXPLICIT=0
FORBID_CURATION=0

usage() {
  cat >&2 <<'EOF'
usage:
  check-scope-isolation.sh [--base] <base-ref> [--head <head-ref>]
  check-scope-isolation.sh --staged
  check-scope-isolation.sh --working-tree [--base <base-ref>]
  check-scope-isolation.sh --check-paths-z [--forbid-curation]
EOF
  exit 2
}

if [[ $# -eq 0 ]]; then
  usage
fi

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
      HEAD_EXPLICIT=1
      shift 2
      ;;
    --staged)
      MODE="staged"
      shift
      ;;
    --working-tree)
      MODE="working-tree"
      shift
      ;;
    --check-paths-z)
      MODE="paths-z"
      shift
      ;;
    --forbid-curation)
      FORBID_CURATION=1
      shift
      ;;
    -h|--help)
      usage
      ;;
    -*)
      echo "unknown arg: $1" >&2
      usage
      ;;
    *)
      if [[ -z "$BASE_REF" && "$MODE" == "commits" ]]; then
        BASE_REF="$1"
        shift
      else
        echo "unexpected positional arg: $1" >&2
        usage
      fi
      ;;
  esac
done

if [[ "$MODE" == "commits" && -z "$BASE_REF" ]]; then
  usage
fi
if [[ "$MODE" == "working-tree" && -z "$BASE_REF" ]]; then
  BASE_REF="HEAD"
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

python3 - "$ROOT_DIR" "$MODE" "$BASE_REF" "$HEAD_REF" "$HEAD_EXPLICIT" "$FORBID_CURATION" <<'PY'
import json
import os
import posixpath
import re
import subprocess
import sys

root_dir, mode, base_ref, head_ref, head_explicit_s, forbid_curation_s = sys.argv[1:7]
head_explicit = head_explicit_s == "1"
forbid_curation = forbid_curation_s == "1"

# Support both SHA-1 and SHA-256 git object formats.
EMPTY_BLOB_SHAS = {
    "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
    "473a0f4c3be8a93681a267e3b1e9a7dcda1185436fe141f7749120a303721813",
}
ZERO_OID_RE = re.compile(r"^0+$")
CURATED_PREFIX = "archive/catalog/curated/"
CURATED_CANONICAL_RE = re.compile(r"[a-z][a-z0-9_-]*/[0-9a-f]{16}\.json")
THM_HASH_RE = re.compile(r"[0-9a-f]{64,128}")
SHA256_HEX_RE = re.compile(r"[0-9a-f]{64}")

KERNEL_EXACT = {
    "docs/tcb.md",
    "docs/tcb.lock",
    ".github/CODEOWNERS",
    "rust-toolchain.toml",
    "AGENTS.md",
    "scripts/check-core-gate.sh",
    "scripts/check-scope-isolation.sh",
    "scripts/test-scope-isolation.sh",
    "scripts/check-arch-gate.sh",
    "scripts/test-arch-gate.sh",
    "scripts/merge-to-main.sh",
    "scripts/verify-kseed-release.sh",
}

def is_zero_oid(sha: str) -> bool:
    return bool(ZERO_OID_RE.fullmatch(sha))

def git_bytes(args):
    p = subprocess.run(["git"] + args, cwd=root_dir, capture_output=True)
    if p.returncode != 0:
        err = p.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"git {' '.join(args)} failed: {err}")
    return p.stdout

def git_ok(args) -> bool:
    p = subprocess.run(["git"] + args, cwd=root_dir, capture_output=True)
    return p.returncode == 0

def git_empty_tree() -> str:
    p = subprocess.run(
        ["git", "hash-object", "-t", "tree", "/dev/null"],
        cwd=root_dir,
        capture_output=True,
        text=True,
    )
    if p.returncode != 0:
        raise RuntimeError(f"git hash-object empty tree failed: {p.stderr.strip()}")
    return p.stdout.strip()

def git_obj_type(ref: str) -> str:
    p = subprocess.run(["git", "cat-file", "-t", ref], cwd=root_dir, capture_output=True, text=True)
    if p.returncode != 0:
        return ""
    return p.stdout.strip()

def git_cat_blobs(shas):
    if not shas:
        return {}
    unique_shas = [s for s in dict.fromkeys(shas) if not is_zero_oid(s)]
    if not unique_shas:
        return {}
    inp = ("\n".join(unique_shas) + "\n").encode("ascii")
    p = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=root_dir,
        input=inp,
        capture_output=True,
    )
    if p.returncode != 0:
        err = p.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"git cat-file --batch failed: {err}")
    data = p.stdout
    pos = 0
    out = {}
    for req_sha in unique_shas:
        nl = data.find(b"\n", pos)
        if nl == -1:
            raise RuntimeError(f"truncated git cat-file --batch header for {req_sha}")
        header = data[pos:nl].decode("ascii")
        pos = nl + 1
        parts = header.split(" ")
        if len(parts) < 3 or parts[1] != "blob":
            raise RuntimeError(f"unexpected git cat-file --batch header: {header!r}")
        size = int(parts[2])
        content = data[pos : pos + size]
        if len(content) != size:
            raise RuntimeError(f"truncated git cat-file --batch payload for {req_sha}")
        pos += size
        if pos < len(data) and data[pos : pos + 1] == b"\n":
            pos += 1
        out[req_sha] = content
    return out

def classify(path: str) -> str:
    # Preserve exact path characters (never .strip()); only normalize leading ./ if any.
    p = path[2:] if path.startswith("./") else path
    if (
        p == "kernel"
        or p.startswith("kernel/")
        or p == "core"
        or p.startswith("core/")
        or p in KERNEL_EXACT
        or p == ".github/workflows"
        or p.startswith(".github/workflows/")
        or p == ".githooks"
        or p.startswith(".githooks/")
        or p == ".agents"
        or p.startswith(".agents/")
        or p == "verification"
        or p.startswith("verification/")
    ):
        return "kernel"
    if p == "specs" or p.startswith("specs/"):
        return "specs"
    if p == "archive/catalog/curated" or p.startswith(CURATED_PREFIX):
        return "catalog-curation"
    if (
        p == "archive"
        or p.startswith("archive/")
        or p == "tools"
        or p.startswith("tools/")
        or p == "tests"
        or p.startswith("tests/")
        or p == "scripts"
        or p.startswith("scripts/")
    ):
        return "archive-proofs"
    if (
        p == "docs"
        or p.startswith("docs/")
        or p in ("LICENSE", ".gitignore", "README.md", "Cargo.toml", "Cargo.lock")
    ):
        return "neutral"
    return "unknown"

def decode_path(raw_b: bytes) -> str:
    try:
        return raw_b.decode("utf-8")
    except UnicodeDecodeError:
        print(f"FAIL: non-UTF-8 path in git tree/diff: {raw_b!r}", file=sys.stderr)
        sys.exit(1)

if mode == "paths-z":
    raw_in = sys.stdin.buffer.read()
    paths = [decode_path(tok) for tok in raw_in.split(b"\x00") if tok]
    if not paths:
        print("PASS: path classification clean (0 paths, zone=neutral).")
        sys.exit(0)
    by_zone = {}
    unknown = []
    for p in paths:
        z = classify(p)
        if z == "unknown":
            unknown.append(p)
        else:
            by_zone.setdefault(z, []).append(p)
    if unknown:
        print(f"FAIL: unclassified paths outside defined write zones: {unknown}", file=sys.stderr)
        sys.exit(1)
    if forbid_curation and "catalog-curation" in by_zone:
        print(
            f"FAIL: catalog-curation paths forbidden in merge resolution: {by_zone['catalog-curation']}",
            file=sys.stderr,
        )
        sys.exit(1)
    non_neutral = sorted(z for z in by_zone if z != "neutral")
    if len(non_neutral) > 1:
        print(f"FAIL: paths mix multiple disjoint write zones: {non_neutral}", file=sys.stderr)
        for z in non_neutral:
            sample = by_zone[z][:10]
            extra = f" (+{len(by_zone[z]) - 10} more)" if len(by_zone[z]) > 10 else ""
            print(f"  zone={z}: {sample}{extra}", file=sys.stderr)
        sys.exit(1)
    active = non_neutral[0] if non_neutral else "neutral"
    print(f"PASS: path classification clean ({len(paths)} paths, zone={active}).")
    sys.exit(0)

def parse_raw_diff_z(raw_bytes: bytes):
    records = []
    if not raw_bytes:
        return records
    tokens = raw_bytes.split(b"\x00")
    if tokens and tokens[-1] == b"":
        tokens.pop()
    idx = 0
    while idx < len(tokens):
        meta = tokens[idx].decode("ascii")
        idx += 1
        if not meta.startswith(":"):
            print(f"FAIL: unexpected git diff --raw header: {meta!r}", file=sys.stderr)
            sys.exit(1)
        parts = meta[1:].split(" ")
        if len(parts) != 5:
            print(f"FAIL: malformed git diff --raw header: {meta!r}", file=sys.stderr)
            sys.exit(1)
        old_mode, new_mode, old_sha, new_sha, status = parts
        if status[:1] in ("R", "C"):
            if idx + 1 >= len(tokens):
                print(f"FAIL: truncated git diff --raw rename/copy record: {meta!r}", file=sys.stderr)
                sys.exit(1)
            src_path = decode_path(tokens[idx])
            dst_path = decode_path(tokens[idx + 1])
            idx += 2
            records.append((old_mode, new_mode, old_sha, new_sha, status, src_path, dst_path))
        else:
            if idx >= len(tokens):
                print(f"FAIL: truncated git diff --raw record: {meta!r}", file=sys.stderr)
                sys.exit(1)
            path = decode_path(tokens[idx])
            idx += 1
            records.append((old_mode, new_mode, old_sha, new_sha, status, path, None))
    return records

def validate_curated_path(rel: str):
    if not rel.startswith(CURATED_PREFIX):
        print(f"FAIL: invalid curated catalog entry path: {rel!r}", file=sys.stderr)
        sys.exit(1)
    if any(ch.isspace() for ch in rel):
        print(f"FAIL: whitespace forbidden in curated catalog path: {rel!r}", file=sys.stderr)
        sys.exit(1)
    if not rel.endswith(".json"):
        print(f"FAIL: non-JSON file inside archive/catalog/curated/: {rel!r}", file=sys.stderr)
        sys.exit(1)
    sub = rel[len(CURATED_PREFIX):]
    if not CURATED_CANONICAL_RE.fullmatch(sub):
        print(
            f"FAIL: non-canonical curated card path {rel!r} (expected archive/catalog/curated/<domain>/<thm_hash_16>.json)",
            file=sys.stderr,
        )
        sys.exit(1)

if mode == "staged":
    if git_ok(["rev-parse", "--verify", "HEAD^{commit}"]):
        effective_base = "HEAD"
    else:
        effective_base = git_empty_tree()
    diff_spec = ["--cached", effective_base]
    label_desc = f"staged vs {effective_base}"
elif mode == "working-tree":
    effective_base = base_ref
    diff_spec = [effective_base]
    label_desc = f"working-tree vs {effective_base}"
else:
    effective_base = base_ref
    if git_obj_type(base_ref) == "tree":
        diff_spec = [base_ref, head_ref]
    else:
        diff_spec = [f"{base_ref}...{head_ref}"]
    label_desc = f"{head_ref} vs {base_ref}" if head_explicit else f"vs {base_ref}"

raw_diff = git_bytes(
    ["-c", "core.quotepath=false", "diff", "--no-renames", "--raw", "-z"] + diff_spec
)

raw_records = parse_raw_diff_z(raw_diff)
# Flatten defensively in case git ever emitted an R/C record despite --no-renames.
records = []
for old_mode, new_mode, old_sha, new_sha, status, path, dst_path in raw_records:
    if dst_path is not None:
        records.append((old_mode, "000000", old_sha, "0" * len(new_sha), "D", path))
        records.append(("000000", new_mode, "0" * len(old_sha), new_sha, "A", dst_path))
    else:
        records.append((old_mode, new_mode, old_sha, new_sha, status, path))

if not records:
    print(f"PASS: write-zone isolation clean (0 changed files {label_desc}, zone=neutral).")
    sys.exit(0)

by_zone = {}
unknown_files = []
manifest_files = []
deleted_by_sha = {}
deleted_zones = set()
added_by_sha = {}
added_zones = set()
active_symlinks = []

for old_mode, new_mode, old_sha, new_sha, status, path in records:
    z = classify(path)
    if z == "unknown":
        unknown_files.append(path)
    else:
        by_zone.setdefault(z, []).append(path)
    if path in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
        manifest_files.append(path)
    if status == "D":
        deleted_zones.add(z)
        if old_sha not in EMPTY_BLOB_SHAS and not is_zero_oid(old_sha):
            deleted_by_sha.setdefault(old_sha, []).append((path, z))
    elif status in ("A", "M"):
        added_zones.add(z)
        if new_sha not in EMPTY_BLOB_SHAS and not is_zero_oid(new_sha):
            added_by_sha.setdefault(new_sha, []).append((path, z))
    if status != "D":
        if new_mode == "120000":
            active_symlinks.append((path, new_sha, z))
        elif new_mode == "160000" and (path == "archive/catalog" or path.startswith("archive/catalog/")):
            print(f"FAIL: gitlink/submodule forbidden under archive/catalog/: {path!r}", file=sys.stderr)
            sys.exit(1)

if unknown_files:
    print(f"FAIL: unclassified paths outside defined write zones: {unknown_files}", file=sys.stderr)
    sys.exit(1)

non_neutral = sorted(z for z in by_zone if z != "neutral")
if len(non_neutral) > 1:
    print(f"FAIL: diff mixes multiple disjoint write zones: {non_neutral}", file=sys.stderr)
    for z in non_neutral:
        sample = by_zone[z][:10]
        extra = f" (+{len(by_zone[z]) - 10} more)" if len(by_zone[z]) > 10 else ""
        print(f"  zone={z}: {sample}{extra}", file=sys.stderr)
    sys.exit(1)

# Reject cross-zone moves/renames even between a non-neutral zone and neutral
# (e.g. `git mv core/src/a.rs docs/a.rs`).
for sha, dels in deleted_by_sha.items():
    adds = added_by_sha.get(sha)
    if not adds:
        continue
    for d_path, d_zone in dels:
        for a_path, a_zone in adds:
            if d_zone != a_zone:
                print(
                    f"FAIL: cross-zone move/rename forbidden: {d_path!r} (zone={d_zone}) -> {a_path!r} (zone={a_zone})",
                    file=sys.stderr,
                )
                sys.exit(1)

if deleted_zones and added_zones and any(dz != az for dz in deleted_zones for az in added_zones):
    rename_diff = git_bytes(
        ["-c", "core.quotepath=false", "diff", "-M", "--diff-filter=R", "--raw", "-z"] + diff_spec
    )
    for _, _, _, _, _, src_path, dst_path in parse_raw_diff_z(rename_diff):
        if dst_path is None:
            continue
        src_zone = classify(src_path)
        dst_zone = classify(dst_path)
        if src_zone != dst_zone:
            print(
                f"FAIL: cross-zone move/rename forbidden: {src_path!r} (zone={src_zone}) -> {dst_path!r} (zone={dst_zone})",
                file=sys.stderr,
            )
            sys.exit(1)

active_zone = non_neutral[0] if non_neutral else "neutral"

# Enforce symlink restrictions across the diff.
if active_symlinks:
    symlink_blobs = git_cat_blobs([sha for _, sha, _ in active_symlinks])
    for path, sha, z in active_symlinks:
        if path == "archive/catalog" or path.startswith("archive/catalog/"):
            print(f"FAIL: symlink forbidden under archive/catalog/: {path!r}", file=sys.stderr)
            sys.exit(1)
        if active_zone in ("catalog-curation", "specs", "kernel"):
            print(f"FAIL: symlink forbidden in zone={active_zone}: {path!r}", file=sys.stderr)
            sys.exit(1)
        if is_zero_oid(sha):
            target = os.readlink(os.path.join(root_dir, path))
        else:
            target = decode_path(symlink_blobs[sha])
        if target.startswith("/"):
            print(f"FAIL: absolute symlink target forbidden: {path!r} -> {target!r}", file=sys.stderr)
            sys.exit(1)
        parent_dir = posixpath.dirname(path)
        resolved = posixpath.normpath(posixpath.join(parent_dir, target))
        if resolved == ".." or resolved.startswith("../"):
            print(f"FAIL: symlink escaping repository root forbidden: {path!r} -> {target!r}", file=sys.stderr)
            sys.exit(1)
        if resolved == "archive/catalog" or resolved.startswith("archive/catalog/"):
            print(f"FAIL: symlink pointing into archive/catalog/ forbidden: {path!r} -> {target!r}", file=sys.stderr)
            sys.exit(1)
        target_zone = classify(resolved)
        if target_zone != z:
            print(
                f"FAIL: cross-zone symlink forbidden: {path!r} (zone={z}) -> {target!r} (resolved={resolved!r}, zone={target_zone})",
                file=sys.stderr,
            )
            sys.exit(1)

if active_zone == "catalog-curation":
    if manifest_files:
        print(f"FAIL: catalog-curation zone must not modify workspace manifests: {manifest_files}", file=sys.stderr)
        sys.exit(1)

    # Load mechanical.jsonl from effective_base to guarantee every curated thm_hash pre-existed.
    p_mech = subprocess.run(
        ["git", "show", f"{effective_base}:archive/catalog/mechanical.jsonl"],
        cwd=root_dir,
        capture_output=True,
        text=True,
    )
    if p_mech.returncode != 0:
        print(
            f"FAIL: catalog-curation requires archive/catalog/mechanical.jsonl to exist at base ref {effective_base}",
            file=sys.stderr,
        )
        sys.exit(1)

    base_thms = {}
    for lineno, line in enumerate(p_mech.stdout.splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        try:
            row = json.loads(s)
        except json.JSONDecodeError as e:
            print(f"FAIL: malformed base mechanical.jsonl line {lineno}: {e}", file=sys.stderr)
            sys.exit(1)
        th = row.get("thm_hash")
        if isinstance(th, str):
            base_thms[th] = row

    # Validate every non-deleted diff record under archive/catalog/curated/.
    curated_diff_active = []
    for old_mode, new_mode, old_sha, new_sha, status, path in records:
        if classify(path) != "catalog-curation":
            continue
        if status == "D":
            continue
        if new_mode == "120000":
            print(f"FAIL: symlink forbidden under archive/catalog/curated/: {path!r}", file=sys.stderr)
            sys.exit(1)
        if new_mode not in ("100644", "100755"):
            print(f"FAIL: non-regular git mode {new_mode} under archive/catalog/curated/: {path!r}", file=sys.stderr)
            sys.exit(1)
        validate_curated_path(path)
        curated_diff_active.append((path, new_sha))

    # Walk curated tree purely from git objects (target commit, index, or working tree).
    tree_entries = []
    disk_contents = {}
    if mode == "staged":
        raw_stage = git_bytes([
            "-c",
            "core.quotepath=false",
            "ls-files",
            "--stage",
            "-z",
            "--",
            "archive/catalog/curated",
        ])
        if raw_stage:
            for entry_b in raw_stage.split(b"\x00"):
                if not entry_b:
                    continue
                tab_idx = entry_b.find(b"\t")
                if tab_idx == -1:
                    print(f"FAIL: malformed git ls-files --stage entry: {entry_b!r}", file=sys.stderr)
                    sys.exit(1)
                meta = entry_b[:tab_idx].decode("ascii").split(" ")
                if len(meta) != 3:
                    print(f"FAIL: malformed git ls-files --stage header: {meta!r}", file=sys.stderr)
                    sys.exit(1)
                file_mode, sha, stage = meta
                rel = decode_path(entry_b[tab_idx + 1 :])
                if stage != "0":
                    print(f"FAIL: unmerged index entry (stage={stage}) under archive/catalog/curated/: {rel!r}", file=sys.stderr)
                    sys.exit(1)
                if file_mode == "120000":
                    print(f"FAIL: symlink forbidden under archive/catalog/curated/: {rel!r}", file=sys.stderr)
                    sys.exit(1)
                if file_mode not in ("100644", "100755"):
                    print(f"FAIL: non-regular git mode {file_mode} under archive/catalog/curated/: {rel!r}", file=sys.stderr)
                    sys.exit(1)
                validate_curated_path(rel)
                tree_entries.append((rel, sha))
    elif mode == "working-tree":
        curated_root = os.path.join(root_dir, "archive", "catalog", "curated")
        if os.path.isdir(curated_root):
            for dirpath, dirnames, filenames in os.walk(curated_root):
                dirnames.sort()
                filenames.sort()
                for fn in filenames:
                    full = os.path.join(dirpath, fn)
                    rel = os.path.relpath(full, root_dir).replace(os.sep, "/")
                    if os.path.islink(full):
                        print(f"FAIL: symlink forbidden under archive/catalog/curated/: {rel!r}", file=sys.stderr)
                        sys.exit(1)
                    validate_curated_path(rel)
                    with open(full, "rb") as f:
                        disk_contents[rel] = f.read()
                    tree_entries.append((rel, "0" * 40))
    else:
        raw_tree = git_bytes([
            "-c",
            "core.quotepath=false",
            "ls-tree",
            "-r",
            "-z",
            head_ref,
            "--",
            "archive/catalog/curated",
        ])
        if raw_tree:
            for entry_b in raw_tree.split(b"\x00"):
                if not entry_b:
                    continue
                tab_idx = entry_b.find(b"\t")
                if tab_idx == -1:
                    print(f"FAIL: malformed git ls-tree entry: {entry_b!r}", file=sys.stderr)
                    sys.exit(1)
                meta = entry_b[:tab_idx].decode("ascii").split(" ")
                if len(meta) != 3:
                    print(f"FAIL: malformed git ls-tree header: {meta!r}", file=sys.stderr)
                    sys.exit(1)
                file_mode, obj_type, sha = meta
                rel = decode_path(entry_b[tab_idx + 1 :])
                if file_mode == "120000":
                    print(f"FAIL: symlink forbidden under archive/catalog/curated/: {rel!r}", file=sys.stderr)
                    sys.exit(1)
                if obj_type != "blob" or file_mode not in ("100644", "100755"):
                    print(
                        f"FAIL: non-regular git entry ({file_mode} {obj_type}) under archive/catalog/curated/: {rel!r}",
                        file=sys.stderr,
                    )
                    sys.exit(1)
                validate_curated_path(rel)
                tree_entries.append((rel, sha))

    head_thms = dict(base_thms)
    all_shas = [sha for _, sha in tree_entries] + [sha for _, sha in curated_diff_active]
    blobs = git_cat_blobs(all_shas)

    changed_paths = {p for p, _ in curated_diff_active}
    seen_card_thms = {}
    active_names = {}

    for rel, sha in tree_entries:
        try:
            raw_bytes = disk_contents[rel] if rel in disk_contents else blobs[sha]
            raw_text = raw_bytes.decode("utf-8")
            card = json.loads(raw_text)
        except (UnicodeDecodeError, json.JSONDecodeError) as e:
            print(f"FAIL: malformed curated card JSON {rel!r}: {e}", file=sys.stderr)
            sys.exit(1)
        if not isinstance(card, dict):
            print(f"FAIL: curated card {rel!r} must be a JSON object", file=sys.stderr)
            sys.exit(1)

        th = card.get("thm_hash")
        if not isinstance(th, str) or len(th) % 2 != 0 or not THM_HASH_RE.fullmatch(th):
            print(f"FAIL: invalid thm_hash in curated card {rel!r}: {th!r}", file=sys.stderr)
            sys.exit(1)

        expected_fname = f"{th[:16]}.json"
        if posixpath.basename(rel) != expected_fname:
            print(
                f"FAIL: curated card filename mismatch {rel!r}: expected {expected_fname} for thm_hash {th}",
                file=sys.stderr,
            )
            sys.exit(1)

        if th in seen_card_thms:
            print(
                f"FAIL: duplicate curated card for thm_hash {th} in {seen_card_thms[th]!r} and {rel!r}",
                file=sys.stderr,
            )
            sys.exit(1)
        seen_card_thms[th] = rel

        if rel in changed_paths:
            if th not in base_thms:
                print(
                    f"FAIL: curated card {rel} references thm_hash {th} absent from {effective_base}:archive/catalog/mechanical.jsonl",
                    file=sys.stderr,
                )
                sys.exit(1)
            mech_row = base_thms[th]
            if "statement_digest" in mech_row:
                if card.get("statement_digest") != mech_row["statement_digest"]:
                    print(
                        f"FAIL: curated card {rel} statement_digest mismatch vs base mechanical.jsonl",
                        file=sys.stderr,
                    )
                    sys.exit(1)

        status = card.get("status")
        if status not in ("curated", "deprecated", "superseded"):
            print(f"FAIL: curated card {rel!r} has invalid status: {status!r}", file=sys.stderr)
            sys.exit(1)

        sup = card.get("superseded_by")
        if sup is not None:
            if status != "superseded":
                print(
                    f"FAIL: curated card {rel!r} has non-null superseded_by {sup!r} with status={status!r} (only status='superseded' may set superseded_by)",
                    file=sys.stderr,
                )
                sys.exit(1)
            if not isinstance(sup, str) or not SHA256_HEX_RE.fullmatch(sup):
                print(
                    f"FAIL: curated card {rel!r} has invalid superseded_by (expected 64 lowercase hex chars): {sup!r}",
                    file=sys.stderr,
                )
                sys.exit(1)
            if sup == th:
                print(
                    f"FAIL: curated card {rel!r} has self-referential superseded_by == thm_hash ({th})",
                    file=sys.stderr,
                )
                sys.exit(1)
            if sup not in head_thms:
                print(
                    f"FAIL: curated card {rel!r} superseded_by {sup} is absent from archive/catalog/mechanical.jsonl",
                    file=sys.stderr,
                )
                sys.exit(1)
        elif status == "superseded":
            print(
                f"FAIL: curated card {rel!r} has status='superseded' but superseded_by is null/missing",
                file=sys.stderr,
            )
            sys.exit(1)

        if status != "superseded":
            cname = card.get("canonical_name")
            if not isinstance(cname, str) or not cname or cname != cname.strip():
                print(f"FAIL: curated card {rel!r} missing/invalid canonical_name: {cname!r}", file=sys.stderr)
                sys.exit(1)
            if cname in active_names:
                print(
                    f"FAIL: duplicate active canonical_name '{cname}' in {active_names[cname]} and {rel}",
                    file=sys.stderr,
                )
                sys.exit(1)
            active_names[cname] = rel

    # If inspecting default HEAD (not historical --head or --staged) and wrela CLI
    # binary is available, run `wrela catalog validate` automatically.
    if mode == "commits" and not head_explicit:
        env_bin = os.environ.get("WRELA_CLI_BIN")
        if env_bin:
            wrela_bin = env_bin if os.path.isabs(env_bin) else os.path.join(root_dir, env_bin)
            if not (os.path.isfile(wrela_bin) and os.access(wrela_bin, os.X_OK)):
                print(
                    f"FAIL: WRELA_CLI_BIN={env_bin!r} is not an executable file",
                    file=sys.stderr,
                )
                sys.exit(1)
        else:
            wrela_bin = next(
                (
                    cand
                    for cand in (
                        os.path.join(root_dir, "target", "release", "wrela"),
                        os.path.join(root_dir, "target", "debug", "wrela"),
                    )
                    if os.path.isfile(cand) and os.access(cand, os.X_OK)
                ),
                None,
            )

        if wrela_bin is not None:
            probe = subprocess.run([wrela_bin, "catalog", "--help"], capture_output=True, text=True)
            if probe.returncode == 0:
                v = subprocess.run(
                    [wrela_bin, "catalog", "validate", "--catalog", os.path.join(root_dir, "archive", "catalog")],
                    cwd=root_dir,
                    capture_output=True,
                    text=True,
                )
                if v.returncode != 0:
                    print(f"FAIL: wrela catalog validate failed:\n{v.stdout}\n{v.stderr}", file=sys.stderr)
                    sys.exit(1)

print(f"PASS: write-zone isolation clean ({len(records)} files {label_desc}, zone={active_zone}).")
PY
