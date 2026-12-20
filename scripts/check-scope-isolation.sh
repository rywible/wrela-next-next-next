#!/usr/bin/env bash
# Stage 4 (PR-43): Mechanical disjoint write-zone isolation gate.
# Enforces that every diff touches at most one non-neutral write zone:
#   kernel | specs | archive-proofs | catalog-curation
# And when catalog-curation is touched, enforces that every added/modified card
# cites a thm_hash already present in <base-ref>:archive/catalog/mechanical.jsonl,
# has matching <thm_hash_16>.json filename, and introduces no duplicate active canonical_name.
set -euo pipefail

BASE_REF=""
if [[ $# -eq 1 && "$1" != "-h" && "$1" != "--help" ]]; then
  BASE_REF="$1"
elif [[ $# -eq 2 && "$1" == "--base" ]]; then
  BASE_REF="$2"
else
  echo "usage: check-scope-isolation.sh [--base] <base-ref>" >&2
  exit 2
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

python3 - "$ROOT_DIR" "$BASE_REF" <<'PY'
import json
import os
import re
import subprocess
import sys

root_dir, base_ref = sys.argv[1:3]

def git_output(args):
    p = subprocess.run(["git"] + args, cwd=root_dir, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {p.stderr.strip()}")
    return p.stdout

def classify(path: str) -> str:
    # Normalize leading ./ if any (preserve dotfiles such as .github/ and .gitignore)
    p = path[2:] if path.startswith("./") else path
    if (
        p.startswith("core/")
        or p in ("docs/tcb.md", "docs/tcb.lock", ".github/CODEOWNERS")
        or p.startswith(".github/workflows/")
        or p in (
            "scripts/check-core-gate.sh",
            "scripts/check-scope-isolation.sh",
            "scripts/test-scope-isolation.sh",
            "scripts/verify-kseed-release.sh",
        )
        or p.startswith("verification/")
    ):
        return "kernel"
    if p.startswith("specs/"):
        return "specs"
    if p.startswith("archive/catalog/curated/"):
        return "catalog-curation"
    if (
        p.startswith("archive/")
        or p.startswith("tools/")
        or p.startswith("tests/")
        or p.startswith("scripts/")
    ):
        return "archive-proofs"
    if (
        p.startswith("docs/")
        or p in ("LICENSE", ".gitignore", "README.md", "AGENTS.md", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml")
        or p.startswith(".agents/")
    ):
        return "neutral"
    return "unknown"

raw_diff = git_output(["diff", "--name-only", f"{base_ref}...HEAD"])
changed = [line.strip() for line in raw_diff.splitlines() if line.strip()]

if not changed:
    print(f"PASS: write-zone isolation clean (0 changed files vs {base_ref}, zone=neutral).")
    sys.exit(0)

by_zone = {}
unknown_files = []
manifest_files = []
for f in changed:
    z = classify(f)
    if z == "unknown":
        unknown_files.append(f)
    else:
        by_zone.setdefault(z, []).append(f)
    if f in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
        manifest_files.append(f)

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

active_zone = non_neutral[0] if non_neutral else "neutral"

if active_zone == "catalog-curation":
    if manifest_files:
        print(f"FAIL: catalog-curation zone must not modify workspace manifests: {manifest_files}", file=sys.stderr)
        sys.exit(1)

    # Load mechanical.jsonl from <base-ref> to guarantee every curated thm_hash pre-existed.
    p_mech = subprocess.run(
        ["git", "show", f"{base_ref}:archive/catalog/mechanical.jsonl"],
        cwd=root_dir,
        capture_output=True,
        text=True,
    )
    if p_mech.returncode != 0:
        print(
            f"FAIL: catalog-curation requires archive/catalog/mechanical.jsonl to exist at base ref {base_ref}",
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

    curated_changed = by_zone["catalog-curation"]
    for rel in curated_changed:
        full = os.path.join(root_dir, rel)
        if not os.path.exists(full):
            # Deleted card
            continue
        if not rel.endswith(".json"):
            print(f"FAIL: non-JSON file inside archive/catalog/curated/: {rel}", file=sys.stderr)
            sys.exit(1)
        try:
            card = json.loads(open(full, "r", encoding="utf-8").read())
        except json.JSONDecodeError as e:
            print(f"FAIL: malformed curated card JSON {rel}: {e}", file=sys.stderr)
            sys.exit(1)

        th = card.get("thm_hash")
        if not isinstance(th, str) or not re.fullmatch(r"[0-9a-f]{64,128}", th):
            print(f"FAIL: invalid thm_hash in curated card {rel}: {th!r}", file=sys.stderr)
            sys.exit(1)

        expected_fname = f"{th[:16]}.json"
        if os.path.basename(rel) != expected_fname:
            print(
                f"FAIL: curated card filename mismatch {rel}: expected {expected_fname} for thm_hash {th}",
                file=sys.stderr,
            )
            sys.exit(1)

        if th not in base_thms:
            print(
                f"FAIL: curated card {rel} references thm_hash {th} absent from {base_ref}:archive/catalog/mechanical.jsonl",
                file=sys.stderr,
            )
            sys.exit(1)

        mech_row = base_thms[th]
        if "statement_digest" in card and "statement_digest" in mech_row:
            if card["statement_digest"] != mech_row["statement_digest"]:
                print(
                    f"FAIL: curated card {rel} statement_digest mismatch vs base mechanical.jsonl",
                    file=sys.stderr,
                )
                sys.exit(1)

    # Scan all active curated cards at HEAD for duplicate canonical_name across domain directories.
    curated_root = os.path.join(root_dir, "archive", "catalog", "curated")
    active_names = {}
    if os.path.isdir(curated_root):
        for dp, _, fns in os.walk(curated_root):
            for fn in sorted(fns):
                if not fn.endswith(".json"):
                    continue
                full = os.path.join(dp, fn)
                rel = os.path.relpath(full, root_dir).replace(os.sep, "/")
                try:
                    card = json.loads(open(full, "r", encoding="utf-8").read())
                except json.JSONDecodeError as e:
                    print(f"FAIL: malformed curated card JSON {rel}: {e}", file=sys.stderr)
                    sys.exit(1)
                status = card.get("status", "curated")
                sup = card.get("superseded_by")
                if status != "superseded" and sup is None:
                    cname = card.get("canonical_name")
                    if not isinstance(cname, str) or not cname:
                        print(f"FAIL: curated card {rel} missing canonical_name", file=sys.stderr)
                        sys.exit(1)
                    if cname in active_names:
                        print(
                            f"FAIL: duplicate active canonical_name '{cname}' in {active_names[cname]} and {rel}",
                            file=sys.stderr,
                        )
                        sys.exit(1)
                    active_names[cname] = rel

    # If wrela CLI binary is built and supports `catalog validate`, invoke it automatically.
    wrela_bin = os.environ.get("WRELA_CLI_BIN") or os.path.join(root_dir, "target", "release", "wrela")
    if os.path.isfile(wrela_bin) and os.access(wrela_bin, os.X_OK):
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

print(f"PASS: write-zone isolation clean ({len(changed)} files vs {base_ref}, zone={active_zone}).")
PY
