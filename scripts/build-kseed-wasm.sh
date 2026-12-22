#!/usr/bin/env bash
# Build standalone client-side holw-seed.wasm (<= 64 KiB) from UNMODIFIED
# core/seed/{hol.c,vm.c,ledger.c,hash.c} + thin kseed_wasm_entry.c (<= 50 LOC).
# Zero stdlib/WASI/JS imports, zero Python, zero edits to core/seed/.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT_PATH="${1:-${ROOT_DIR}/target/holw-seed.wasm}"
MAX_BYTES=65536
MAX_ENTRY_LOC=50

ENTRY_C="${ROOT_DIR}/archive/compilers/targets/web/kseed_wasm_entry.c"
WASM_INC="${ROOT_DIR}/archive/compilers/targets/web/wasm_inc"
SEED_DIR="${ROOT_DIR}/core/seed"
CLANG_BIN="${CLANG:-clang}"

if ! command -v "${CLANG_BIN}" >/dev/null 2>&1; then
  echo "FAIL: ${CLANG_BIN} not found in PATH" >&2
  exit 1
fi
if ! command -v wasm-ld >/dev/null 2>&1; then
  echo "FAIL: wasm-ld not found in PATH" >&2
  exit 1
fi

ENTRY_LOC="$(wc -l < "${ENTRY_C}")"
if [ "${ENTRY_LOC}" -gt "${MAX_ENTRY_LOC}" ]; then
  echo "FAIL: ${ENTRY_C} has ${ENTRY_LOC} lines (max ${MAX_ENTRY_LOC})" >&2
  exit 1
fi

OUT_DIR="$(dirname "${OUT_PATH}")"
mkdir -p "${OUT_DIR}"
TMP_OUT="${OUT_PATH}.tmp.$$"
trap 'rm -f "${TMP_OUT}"' EXIT

"${CLANG_BIN}" \
  --target=wasm32-unknown-unknown \
  -std=c99 \
  -Wall -Wextra -Werror \
  -nostdlib \
  -O2 \
  -fno-builtin \
  -ffunction-sections \
  -fdata-sections \
  -I"${WASM_INC}" \
  -I"${SEED_DIR}" \
  -Wl,--no-entry,--max-memory=536870912,--gc-sections,--strip-all \
  -o "${TMP_OUT}" \
  "${SEED_DIR}/hol.c" \
  "${SEED_DIR}/vm.c" \
  "${SEED_DIR}/ledger.c" \
  "${SEED_DIR}/hash.c" \
  "${ENTRY_C}"

SIZE_BYTES="$(wc -c < "${TMP_OUT}")"
if [ "${SIZE_BYTES}" -gt "${MAX_BYTES}" ]; then
  echo "FAIL: holw-seed.wasm is ${SIZE_BYTES} bytes (hard cap <= ${MAX_BYTES} bytes / 64 KiB)" >&2
  exit 1
fi

mv -f "${TMP_OUT}" "${OUT_PATH}"
echo "PASS: built ${OUT_PATH} (${SIZE_BYTES} bytes <= ${MAX_BYTES} bytes, entry=${ENTRY_LOC} LOC)"
