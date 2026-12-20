#!/usr/bin/env bash
# End-to-end experiment: assemble real binaries, propose a certificate, check it in Lean.
set -euo pipefail
cd "$(dirname "$0")/../metatheory"
lake build Metatheory.HolCore
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

module() {
  printf '(module (func (export "run") (param i32) (result i32) %s))\n' "$2" > "$tmp/$1.wat"
  wat2wasm "$tmp/$1.wat" -o "$tmp/$1.wasm"
}
certify() {
  lake env lean --run PolyCheck.lean "$tmp/$1.wasm" "$tmp/$2.wasm" > "$tmp/Certificate.lean"
}
reject() {
  local status=0
  certify "$1" "$2" || status=$?
  if [[ $status != 1 || -s "$tmp/Certificate.lean" ]]; then
    echo "Expected rejection: $1 vs $2" >&2
    exit 1
  fi
}

module zero 'i32.const 0'
certify zero zero 2>/dev/null  # preflight the fragment before testing rejections
# Agrees on 0..33, differs at 34. The opcode filter must reject this impostor.
module impostor 'local.get 0 i32.const 34 i32.eq'
reject impostor zero
# A supported polynomial that only disagrees at the very last probe.
falling='local.get 0'
for ((i=1; i<33; i++)); do falling+=" local.get 0 i32.const $i i32.sub i32.mul"; done
module last "$falling"
certify last last 2>/dev/null
reject last zero

# Repeated squaring. Save x^32 on the stack and multiply by x^(2^30).
dup='local.tee 0 local.get 0'
fast='local.get 0'
for ((i=0; i<5; i++)); do fast+=" $dup i32.mul"; done
slow="$fast $dup"
for ((i=5; i<30; i++)); do slow+=" $dup i32.mul"; done
module slow "$slow i32.mul"
module fast "$fast"
certify slow fast
printf '\nexample : Metatheory.PolyWasm.check Certificate.lhs Certificate.rhs = some (95, 17) := Certificate.checked\n' >> "$tmp/Certificate.lean"
lake env lean "$tmp/Certificate.lean"
