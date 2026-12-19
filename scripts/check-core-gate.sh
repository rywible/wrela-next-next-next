#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CORE_LIB="$ROOT_DIR/core/src/lib.rs"
CORE_SRC="$ROOT_DIR/core/src"

if [[ ! -f "$CORE_LIB" ]]; then
  echo "FAIL: missing $CORE_LIB" >&2
  exit 1
fi

if ! grep -Eq '^[[:space:]]*#!\[forbid\(unsafe_code\)\][[:space:]]*$' "$CORE_LIB"; then
  echo "FAIL: $CORE_LIB must contain #![forbid(unsafe_code)]" >&2
  exit 1
fi

if grep -rnw --include='*.rs' 'unsafe' "$CORE_SRC"; then
  echo "FAIL: forbidden 'unsafe' token found in $CORE_SRC" >&2
  exit 1
fi

cargo metadata --manifest-path "$ROOT_DIR/Cargo.toml" --format-version 1 --no-deps | python3 -c '
import json
import sys

metadata = json.load(sys.stdin)
packages = [p for p in metadata.get("packages", []) if p.get("name") == "holw-core"]
if len(packages) != 1:
    print(f"FAIL: expected exactly 1 holw-core package in workspace, found {len(packages)}", file=sys.stderr)
    sys.exit(1)

deps = packages[0].get("dependencies", [])
if len(deps) != 0:
    dep_names = [d.get("name", "<unknown>") for d in deps]
    print(f"FAIL: holw-core must have 0 dependencies, found {len(deps)}: {dep_names}", file=sys.stderr)
    sys.exit(1)
'

echo "PASS: holw-core zero-dependency and no-unsafe gate passed."
