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
entries=(
  decisions
  hol::HolArena::check_bvar hol::dest_eq hol::dest_fun hol::check_definition
  holb::encode_from_nodes holb::Reader::read_count
  isa::eval_alu isa::decode_alu
  wasm_axioms::BlockAluOp::from_alu_op wasm_axioms::BlockAluOp::opcode_byte
  wasm_axioms::SymbolicAluOp::from_alu_op wasm_axioms::SymbolicAluOp::opcode_byte
  wasm::exec_load wasm::exec_store wasm::VmScratch::prepare_memory
  wasm::check_block_end wasm::write_slot wasm::charge_step wasm::charge_bulk_fuel wasm::initial_memory
  hol::check_wchk_outcome hol::pack_wchk_input_into core::is_exact_pack_wchk_input core::verify_switch_args
  sha256::sha256 sha256::from_hex_bytes
)
roots=()
for entry in "${entries[@]}"; do roots+=(--start-from "crate::$entry"); done
case ${1:-check} in
  check|regenerate) ;;
  whole) name=whole; roots=() ;;
  *) echo 'usage: check.sh [check|regenerate|whole]' >&2; exit 2 ;;
esac
rm -f ".work/$name.llbc" ".work/${name^}.lean"
"$root/charon/bin/charon" rustc --preset=aeneas "${roots[@]}" --dest-file ".work/$name.llbc" -- \
  --crate-type lib --crate-name "$name" --edition=2021 ../../core/src/lib.rs
"$root/bin/aeneas" -backend lean -no-progress-bar -loops-to-rec -dest .work ".work/$name.llbc"
if [[ $name == whole ]]; then
  echo 'Whole-crate translation only; no whole-crate proof supplied.' >&2
  exit 1
fi
if [[ ${1:-check} == regenerate ]]; then cp .work/Holw.lean Holw.lean; fi
diff -u Holw.lean .work/Holw.lean
python3 - <<'PY'
from pathlib import Path
import re
pattern = re.compile(r'\b(sorry|admit|axiom|sorryAx|unsafe|opaque)\b')
for file in Path('.').rglob('*.lean'):
    if file.parts[0] in ('.lake', '.work'):
        continue
    for i, line in enumerate(file.read_text().splitlines(), 1):
        if pattern.search(line):
            raise SystemExit(f'forbidden Lean token: {file}:{i}: {line}')
PY
lake --no-cache build Proofs
lake --no-cache env lean Audit.lean | tee .work/audit.txt
python3 - <<'PY'
import re
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {
    'inferenceDecisions', 'vmDecisions', 'chargeBulk', 'dirtyTotal',
    'registrationDecisions', 'appendEnvelope', 'envelopeInjective',
    'holKernelAudit', 'witnessedSubtype', 'encodeFromNodesTotal',
    'readCountSpec', 'holKernelSoundness', 'holKernelConsistent',
    'detVmBridgeAudit', 'signedBoundary', 'blockAluCorrespondence',
    'symbolicAluCorrespondence', 'writeBytesPreservesDirty',
    'prepareMemoryZeroIsolation',
    'wchkExactAcceptance', 'rolloutArithmetic', 'packChecked',
    'sha256Total', 'sha256CompressFips180_4', 'fromHexBytesSpec',
    'exactPackWchkInputSpec', 'decodeNatNumeralSpec', 'canonNatUniqueVal',
    'verifySwitchArgsSpec', 'checkerChainSoundness',
}
for raw in open('.work/audit.txt'):
    line = raw.strip()
    if not line:
        continue
    m_none = re.fullmatch(r"'CoreAudit\.(\w+)' does not depend on any axioms", line)
    if m_none:
        name = m_none[1]
        if name not in expected:
            raise SystemExit('unexpected audit result: ' + line)
        expected.remove(name)
        continue
    m = re.fullmatch(r"'CoreAudit\.(\w+)' depends on axioms: \[([^\]]*)\]", line)
    if not m or m[1] not in expected:
        raise SystemExit('unexpected audit result: ' + line)
    axs = {a.strip() for a in m[2].split(',') if a.strip()}
    if axs - allowed:
        raise SystemExit(f'forbidden axiom(s) in {m[1]}: {sorted(axs - allowed)}')
    expected.remove(m[1])
if expected:
    raise SystemExit(f'missing audits: {sorted(expected)}')
print('PASS: all 30 CoreAudit Lean theorems verified with standard axioms only (0 sorry).')
PY
