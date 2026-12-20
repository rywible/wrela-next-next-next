#!/usr/bin/env bash
# Manual offline audit. Never invoked from Cargo, production, tests or CI.
set -euo pipefail
cd "$(dirname "$0")"
AENEAS_ROOT=${AENEAS_ROOT:-"$HOME/.local/src/aeneas"}
root=$(cd "$AENEAS_ROOT" && pwd)
[[ $(git -C "$root" rev-parse HEAD) == 6aaefc2be07fd1dc53a4074c383c29b33ff369fb ]]
[[ $(git -C "$root/charon" rev-parse HEAD) == bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9 ]]
[[ $(lean --version) == 'Lean (version 4.36.0,'* ]]
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file
mkdir -p .work .lake
ln -sfnT "$root/backends/lean" .work/aeneas
ln -sfnT "$root/backends/lean/.lake/packages" .lake/packages
# Fail rather than fetch missing packages or silently change revisions.
python3 - <<'PY'
import json, subprocess, pathlib
for p in json.load(open('lake-manifest.json'))['packages']:
    if p['type'] != 'git':
        continue
    path = pathlib.Path('.lake/packages') / p['name']
    rev = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
    if rev != p['rev']:
        raise SystemExit(f"wrong cached revision for {path}: {rev} != {p['rev']}")
PY
name=holw
roots=(--start-from crate::decisions --start-from crate::wasm::charge_bulk_fuel --start-from crate::wasm::mark_page_dirty)
case ${1:-check} in
  check|regenerate) ;;
  whole) name=whole; roots=() ;;
  *) echo 'usage: check.sh [check|regenerate|whole]' >&2; exit 2 ;;
esac
rm -f ".work/$name.llbc" ".work/${name^}.lean"
"$root/charon/bin/charon" rustc --preset=aeneas "${roots[@]}" --dest-file ".work/$name.llbc" -- \
  --crate-type lib --crate-name "$name" --edition=2021 ../../core/src/lib.rs
"$root/bin/aeneas" -backend lean -no-progress-bar -dest .work ".work/$name.llbc"
if [[ $name == whole ]]; then
  echo 'Whole-crate translation only; no whole-crate proof supplied.' >&2
  exit 1
fi
if [[ ${1:-check} == regenerate ]]; then cp .work/Holw.lean Holw.lean; fi
diff -u Holw.lean .work/Holw.lean
if grep -nE '\b(sorry|admit|axiom|sorryAx|unsafe|opaque)\b' Holw.lean Proofs.lean Audit.lean; then exit 1; fi
lake --no-cache build Proofs
lake --no-cache env lean Audit.lean | tee .work/audit.txt
python3 - <<'PY'
import re
expected = {'inferenceDecisions','vmDecisions','registrationDecisions','appendEnvelope','envelopeInjective','chargeBulk','dirtyTotal'}
for line in open('.work/audit.txt'):
    match = re.fullmatch(r"'CoreAudit\.(\w+)' depends on axioms: \[([^\]]*)\]", line.strip())
    if not match or match[1] not in expected or set(match[2].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('unexpected audit result: ' + line)
    expected.remove(match[1])
if expected:
    raise SystemExit(f'missing audits: {expected}')
PY
