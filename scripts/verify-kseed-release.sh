#!/usr/bin/env bash
set -euo pipefail
shopt -s inherit_errexit 2>/dev/null || true

# Wrela Stage 4 M3 (PR-52) — 4-Cell CompCert + Clean-Room Release Verification
#
# Verifies bit-identical v2:sha512+sha3_512 replay digests across all four
# (implementation x CPU) cells:
#   Cell 1: core/seed/ (holw-seed, CompCert ccomp if available else cc) on x86_64
#   Cell 2: verification/seed_proofs/cleanroom/holw_cleanroom.c (clang/gcc) on x86_64
#   Cell 3: core/seed/ (holw-seed, CompCert ARM64 if available else aarch64 cc) on arm64
#   Cell 4: verification/seed_proofs/cleanroom/holw_cleanroom.c (aarch64 cc) on arm64
#
# Also verifies:
#   - CompCert deterministic reproducibility (two clean builds in distinct dirs)
#   - specs/policy/launcher.c + specs/targets/wasm/effect_launcher.c compilation
#     (-std=c99 -Wall -Wextra -Werror, plus CompCert ccomp when available)
#   - Clean-room conformance suite (make -C verification/seed_proofs/cleanroom test)
#   - CompCert vs cc -O2 replay wall-time overhead ratio (<= 40% gate)
#   - Optional deterministic release tarball packing (--pack-release) +
#     SHA512SUMS / SHA3-512SUMS / attestation-4cell.txt generation.
#
# Pure bash + standard Unix tools. Zero Python, zero Git LFS.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

CAS_DIR=""
OUT_DIR=""
PACK_RELEASE=0
ALLOW_QEMU=0
ENFORCE_PERF=0
RELEASE_TAG=""

usage() {
  cat <<'EOF'
Usage: scripts/verify-kseed-release.sh [options]

Options:
  --cas <dir>        Path to a v2 holw-seed CAS ledger directory.
                     If omitted, generates a self-contained v2 smoke corpus in a temp dir.
  --out <dir>        Output directory for SHA512SUMS, SHA3-512SUMS, attestation-4cell.txt,
                     and (with --pack-release) deterministic .tar.zst release bundles.
  --pack-release     Pack deterministic release bundles into --out <dir>:
                       wrela-toolchain-linux-x86_64.tar.zst
                       wrela-toolchain-linux-arm64.tar.zst
                       wrela-cas-<tag>.tar.zst (pruned reachable v2 blobs only)
  --tag <tag>        Release tag for wrela-cas-<tag>.tar.zst (default: git describe or "dev").
  --allow-qemu       Explicitly allow qemu-aarch64 / qemu-aarch64-static for ARM64 cells
                     when running on an x86_64 host (also auto-detected when installed).
  --enforce-perf     Fail if CompCert ccomp vs cc -O2 replay overhead exceeds 40% on a
                     non-trivial corpus (single replay >= 5 ms).
  -h, --help         Show this help message.
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --cas)
      [[ $# -ge 2 ]] || { echo "ERROR: --cas requires an argument" >&2; exit 2; }
      CAS_DIR="$2"
      shift 2
      ;;
    --out)
      [[ $# -ge 2 ]] || { echo "ERROR: --out requires an argument" >&2; exit 2; }
      OUT_DIR="$2"
      shift 2
      ;;
    --pack-release)
      PACK_RELEASE=1
      shift
      ;;
    --tag)
      [[ $# -ge 2 ]] || { echo "ERROR: --tag requires an argument" >&2; exit 2; }
      RELEASE_TAG="$2"
      shift 2
      ;;
    --allow-qemu)
      ALLOW_QEMU=1
      shift
      ;;
    --enforce-perf)
      ENFORCE_PERF=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [[ "$PACK_RELEASE" -eq 1 && -z "$OUT_DIR" ]]; then
  echo "ERROR: --pack-release requires --out <dir>" >&2
  exit 2
fi

if [[ -z "$RELEASE_TAG" ]]; then
  if command -v git >/dev/null 2>&1 && git -C "$REPO_ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    RELEASE_TAG="$(git -C "$REPO_ROOT" describe --tags --always 2>/dev/null || echo "dev")"
  else
    RELEASE_TAG="dev"
  fi
fi

# ---- Helpers ----

hash_sha512_file() {
  sha512sum "$1" | awk '{print $1}'
}

hash_sha3_512_file() {
  if command -v openssl >/dev/null 2>&1; then
    openssl dgst -sha3-512 "$1" | awk '{print $NF}'
  elif command -v sha3sum >/dev/null 2>&1; then
    sha3sum -a 512 "$1" | awk '{print $1}'
  else
    echo "ERROR: neither openssl nor sha3sum found for SHA3-512" >&2
    exit 1
  fi
}

hash_v2_file() {
  local s512 s3
  s512="$(hash_sha512_file "$1")"
  s3="$(hash_sha3_512_file "$1")"
  printf '%s%s' "$s512" "$s3"
}

compiler_ver() {
  local cc="$1"
  ("$cc" --version 2>&1 || true) | head -n 1
}

now_ns() {
  date +%s%N
}

# Build core/seed/ deterministically into a target directory using separate -c steps
# and -Wl,--build-id=none so CompCert / GCC / Clang do not leak random temp object names.
build_seed_deterministic() {
  local compiler="$1"
  local flags="$2"
  local build_dir="$3"
  local out_bin="$4"
  mkdir -p "$build_dir"
  cp "$REPO_ROOT/core/seed/"*.c "$REPO_ROOT/core/seed/"*.h "$build_dir/"
  (
    cd "$build_dir"
    local f
    for f in hol vm ledger hash main; do
      # shellcheck disable=SC2086
      "$compiler" $flags -c "${f}.c" -o "${f}.o"
    done
    # shellcheck disable=SC2086
    "$compiler" $flags -Wl,--build-id=none -o "$out_bin" hol.o vm.o ledger.o hash.o main.o
  )
}

# ---- Workspace & Cleanup ----

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/wrela-kseed-verify.XXXXXX")"
cleanup() {
  rm -rf "$WORK_DIR"
}
trap cleanup EXIT

HOST_ARCH="$(uname -m)"
if [[ "$HOST_ARCH" != "x86_64" && "$HOST_ARCH" != "aarch64" ]]; then
  echo "ERROR: unsupported host architecture: $HOST_ARCH (expected x86_64 or aarch64)" >&2
  exit 1
fi

# ---- Tool Discovery ----

# 1. Host standard C99 compiler (for clean-room diversity, launchers, perf baseline)
HOST_CC=""
if command -v clang >/dev/null 2>&1; then
  HOST_CC="$(command -v clang)"
elif command -v gcc >/dev/null 2>&1; then
  HOST_CC="$(command -v gcc)"
elif command -v cc >/dev/null 2>&1; then
  HOST_CC="$(command -v cc)"
else
  echo "ERROR: no host C99 compiler (clang/gcc/cc) found" >&2
  exit 1
fi

# 2. CompCert x86_64 discovery
CCOMP_X86_64="${CCOMP_X86_64:-}"
if [[ -z "$CCOMP_X86_64" ]]; then
  for cand in \
    "${HOME}/.local/compcert-x86_64/bin/ccomp" \
    "$(command -v ccomp 2>/dev/null || true)" \
    "${HOME}/.local/bin/ccomp"; do
    if [[ -n "$cand" && -x "$cand" ]]; then
      CCOMP_X86_64="$cand"
      break
    fi
  done
fi

# 3. CompCert aarch64 discovery
CCOMP_ARM64="${CCOMP_ARM64:-}"
if [[ -z "$CCOMP_ARM64" ]]; then
  for cand in \
    "${HOME}/.local/compcert-aarch64/bin/ccomp" \
    "$(command -v ccomp-aarch64 2>/dev/null || true)"; do
    if [[ -n "$cand" && -x "$cand" ]]; then
      CCOMP_ARM64="$cand"
      break
    fi
  done
fi

# 4. Cross / native compilers per architecture
CC_X86_64_CLEANROOM=""
CC_ARM64_CLEANROOM=""
RUN_X86_64=()
RUN_ARM64=()

if [[ "$HOST_ARCH" == "x86_64" ]]; then
  CC_X86_64_CLEANROOM="$HOST_CC"
  if command -v aarch64-linux-gnu-gcc >/dev/null 2>&1; then
    CC_ARM64_CLEANROOM="$(command -v aarch64-linux-gnu-gcc)"
  elif command -v clang >/dev/null 2>&1 && [[ -d /usr/aarch64-linux-gnu ]]; then
    CC_ARM64_CLEANROOM="clang --target=aarch64-linux-gnu"
  else
    echo "ERROR: ARM64 cross-compiler (aarch64-linux-gnu-gcc) not found on x86_64 host" >&2
    exit 1
  fi

  QEMU_ARM64=""
  if command -v qemu-aarch64 >/dev/null 2>&1; then
    QEMU_ARM64="$(command -v qemu-aarch64)"
  elif command -v qemu-aarch64-static >/dev/null 2>&1; then
    QEMU_ARM64="$(command -v qemu-aarch64-static)"
  fi

  if [[ -z "$QEMU_ARM64" ]]; then
    echo "ERROR: qemu-aarch64 / qemu-aarch64-static not found on x86_64 host" >&2
    exit 1
  fi
  if [[ -d /usr/aarch64-linux-gnu && -e /usr/aarch64-linux-gnu/lib/ld-linux-aarch64.so.1 ]]; then
    RUN_ARM64=("$QEMU_ARM64" -L /usr/aarch64-linux-gnu)
  else
    RUN_ARM64=("$QEMU_ARM64")
  fi
  ARM64_EXEC_MODE="qemu ($(basename "$QEMU_ARM64"))"
  X86_64_EXEC_MODE="native (x86_64)"
else
  # Native ARM64 host
  CC_ARM64_CLEANROOM="$HOST_CC"
  ARM64_EXEC_MODE="native (aarch64)"
  if command -v x86_64-linux-gnu-gcc >/dev/null 2>&1; then
    CC_X86_64_CLEANROOM="$(command -v x86_64-linux-gnu-gcc)"
  else
    echo "ERROR: x86_64 cross-compiler (x86_64-linux-gnu-gcc) not found on aarch64 host" >&2
    exit 1
  fi
  QEMU_X86_64=""
  if command -v qemu-x86_64 >/dev/null 2>&1; then
    QEMU_X86_64="$(command -v qemu-x86_64)"
  elif command -v qemu-x86_64-static >/dev/null 2>&1; then
    QEMU_X86_64="$(command -v qemu-x86_64-static)"
  else
    echo "ERROR: qemu-x86_64 / qemu-x86_64-static not found on aarch64 host" >&2
    exit 1
  fi
  if [[ -d /usr/x86_64-linux-gnu && -e /usr/x86_64-linux-gnu/lib/ld-linux-x86-64.so.2 ]]; then
    RUN_X86_64=("$QEMU_X86_64" -L /usr/x86_64-linux-gnu)
  else
    RUN_X86_64=("$QEMU_X86_64")
  fi
  X86_64_EXEC_MODE="qemu ($(basename "$QEMU_X86_64"))"
fi

# Cell 1 compiler: CompCert x86_64 when available, else host/x86_64 C99 compiler
if [[ -n "$CCOMP_X86_64" ]]; then
  CELL1_CC="$CCOMP_X86_64"
  CELL1_FLAGS="-O2"
  CELL1_IS_CCOMP=1
else
  CELL1_CC="$CC_X86_64_CLEANROOM"
  CELL1_FLAGS="-std=c99 -pedantic -Wall -Wextra -Werror -O2"
  CELL1_IS_CCOMP=0
fi

# Cell 3 compiler: CompCert ARM64 when available, else aarch64 C99 compiler
if [[ -n "$CCOMP_ARM64" ]]; then
  CELL3_CC="$CCOMP_ARM64"
  CELL3_FLAGS="-O2"
  CELL3_IS_CCOMP=1
else
  CELL3_CC="$CC_ARM64_CLEANROOM"
  CELL3_FLAGS="-std=c99 -pedantic -Wall -Wextra -Werror -O2"
  CELL3_IS_CCOMP=0
fi

# Clean-room compiler diversity guarantee: NEVER CompCert
CELL2_CC="$CC_X86_64_CLEANROOM"
CELL2_FLAGS="-std=c99 -pedantic -Wall -Wextra -Werror -O2"
CELL4_CC="$CC_ARM64_CLEANROOM"
CELL4_FLAGS="-std=c99 -pedantic -Wall -Wextra -Werror -O2"

echo "=== Wrela Stage 4 M3 4-Cell Release Verification ==="
echo "Host:         $HOST_ARCH (x86_64: $X86_64_EXEC_MODE, arm64: $ARM64_EXEC_MODE)"
echo "Cell 1 CC:    $CELL1_CC ($(compiler_ver "$CELL1_CC"))"
echo "Cell 2 CC:    $CELL2_CC ($(compiler_ver "$CELL2_CC"))"
echo "Cell 3 CC:    $CELL3_CC ($(compiler_ver "$CELL3_CC"))"
echo "Cell 4 CC:    $CELL4_CC ($(compiler_ver "$CELL4_CC"))"

# ---- Step 1: Build All 4 Cells + Deterministic Reproducibility Check ----

BIN_DIR="$WORK_DIR/bin"
mkdir -p "$BIN_DIR"

echo ""
echo "[1/6] Building all 4 cells and checking deterministic reproducibility..."

build_seed_deterministic "$CELL1_CC" "$CELL1_FLAGS" "$WORK_DIR/build_cell1_a" "$BIN_DIR/holw-seed-x86_64"
build_seed_deterministic "$CELL1_CC" "$CELL1_FLAGS" "$WORK_DIR/build_cell1_b" "$BIN_DIR/holw-seed-x86_64.repro"

CELL1_DIGEST="$(hash_v2_file "$BIN_DIR/holw-seed-x86_64")"
CELL1_REPRO_DIGEST="$(hash_v2_file "$BIN_DIR/holw-seed-x86_64.repro")"
if ! cmp -s "$BIN_DIR/holw-seed-x86_64" "$BIN_DIR/holw-seed-x86_64.repro" || [[ "$CELL1_DIGEST" != "$CELL1_REPRO_DIGEST" ]]; then
  echo "FAIL: Cell 1 core/seed build is NOT deterministically reproducible across distinct dirs!" >&2
  echo "  build A: $CELL1_DIGEST" >&2
  echo "  build B: $CELL1_REPRO_DIGEST" >&2
  exit 1
fi
echo "  PASS: Cell 1 reproducible v2:sha512+sha3_512=$CELL1_DIGEST"

# Cell 2: Clean-room x86_64 (never CompCert)
# shellcheck disable=SC2086
$CELL2_CC $CELL2_FLAGS -Wl,--build-id=none \
  -o "$BIN_DIR/holw-cleanroom-x86_64" \
  "$REPO_ROOT/verification/seed_proofs/cleanroom/holw_cleanroom.c"
CELL2_DIGEST="$(hash_v2_file "$BIN_DIR/holw-cleanroom-x86_64")"
echo "  PASS: Cell 2 built        v2:sha512+sha3_512=$CELL2_DIGEST"

# Cell 3: core/seed ARM64 + reproducibility check
build_seed_deterministic "$CELL3_CC" "$CELL3_FLAGS" "$WORK_DIR/build_cell3_a" "$BIN_DIR/holw-seed-arm64"
build_seed_deterministic "$CELL3_CC" "$CELL3_FLAGS" "$WORK_DIR/build_cell3_b" "$BIN_DIR/holw-seed-arm64.repro"

CELL3_DIGEST="$(hash_v2_file "$BIN_DIR/holw-seed-arm64")"
CELL3_REPRO_DIGEST="$(hash_v2_file "$BIN_DIR/holw-seed-arm64.repro")"
if ! cmp -s "$BIN_DIR/holw-seed-arm64" "$BIN_DIR/holw-seed-arm64.repro" || [[ "$CELL3_DIGEST" != "$CELL3_REPRO_DIGEST" ]]; then
  echo "FAIL: Cell 3 core/seed ARM64 build is NOT deterministically reproducible!" >&2
  echo "  build A: $CELL3_DIGEST" >&2
  echo "  build B: $CELL3_REPRO_DIGEST" >&2
  exit 1
fi
echo "  PASS: Cell 3 reproducible v2:sha512+sha3_512=$CELL3_DIGEST"

# Cell 4: Clean-room ARM64 (never CompCert)
# shellcheck disable=SC2086
$CELL4_CC $CELL4_FLAGS -Wl,--build-id=none \
  -o "$BIN_DIR/holw-cleanroom-arm64" \
  "$REPO_ROOT/verification/seed_proofs/cleanroom/holw_cleanroom.c"
CELL4_DIGEST="$(hash_v2_file "$BIN_DIR/holw-cleanroom-arm64")"
echo "  PASS: Cell 4 built        v2:sha512+sha3_512=$CELL4_DIGEST"

# ---- Step 2: Verify Launcher & Effect Launcher Compilation ----

echo ""
echo "[2/6] Verifying specs/policy/launcher.c and specs/targets/wasm/effect_launcher.c..."

LAUNCHER_STATUS=""
EFFECT_LAUNCHER_STATUS=""

# Always verify strict C99 -Wall -Wextra -Werror with host CC
"$HOST_CC" -std=c99 -Wall -Wextra -Werror -O2 -Wl,--build-id=none \
  -o "$BIN_DIR/wrela-launcher-hostcc" \
  "$REPO_ROOT/specs/policy/launcher.c" "$REPO_ROOT/core/seed/hash.c"
"$HOST_CC" -std=c99 -Wall -Wextra -Werror -O2 -Wl,--build-id=none \
  -o "$BIN_DIR/wrela-effect-launcher-hostcc" \
  "$REPO_ROOT/specs/targets/wasm/effect_launcher.c"

# Build release x86_64 launchers (CompCert if available, else x86_64 CC)
if [[ "$CELL1_IS_CCOMP" -eq 1 ]]; then
  "$CCOMP_X86_64" -O2 -Wl,--build-id=none \
    -o "$BIN_DIR/wrela-launcher-x86_64" \
    "$REPO_ROOT/specs/policy/launcher.c" "$REPO_ROOT/core/seed/hash.c"
  "$CCOMP_X86_64" -O2 -Wl,--build-id=none \
    -o "$BIN_DIR/wrela-effect-launcher-x86_64" \
    "$REPO_ROOT/specs/targets/wasm/effect_launcher.c"
  LAUNCHER_STATUS="PASS (hostcc -std=c99 -Wall -Wextra -Werror + CompCert x86_64)"
  EFFECT_LAUNCHER_STATUS="PASS (hostcc -std=c99 -Wall -Wextra -Werror + CompCert x86_64)"
else
  # shellcheck disable=SC2086
  $CC_X86_64_CLEANROOM -std=c99 -Wall -Wextra -Werror -O2 -Wl,--build-id=none \
    -o "$BIN_DIR/wrela-launcher-x86_64" \
    "$REPO_ROOT/specs/policy/launcher.c" "$REPO_ROOT/core/seed/hash.c"
  # shellcheck disable=SC2086
  $CC_X86_64_CLEANROOM -std=c99 -Wall -Wextra -Werror -O2 -Wl,--build-id=none \
    -o "$BIN_DIR/wrela-effect-launcher-x86_64" \
    "$REPO_ROOT/specs/targets/wasm/effect_launcher.c"
  LAUNCHER_STATUS="PASS (x86_64 cc -std=c99 -Wall -Wextra -Werror; ccomp not installed)"
  EFFECT_LAUNCHER_STATUS="PASS (x86_64 cc -std=c99 -Wall -Wextra -Werror; ccomp not installed)"
fi

# Build release ARM64 launchers (CompCert ARM64 if available, else aarch64 CC)
if [[ "$CELL3_IS_CCOMP" -eq 1 ]]; then
  "$CCOMP_ARM64" -O2 -Wl,--build-id=none \
    -o "$BIN_DIR/wrela-launcher-arm64" \
    "$REPO_ROOT/specs/policy/launcher.c" "$REPO_ROOT/core/seed/hash.c"
  "$CCOMP_ARM64" -O2 -Wl,--build-id=none \
    -o "$BIN_DIR/wrela-effect-launcher-arm64" \
    "$REPO_ROOT/specs/targets/wasm/effect_launcher.c"
  LAUNCHER_STATUS="${LAUNCHER_STATUS} + CompCert arm64"
  EFFECT_LAUNCHER_STATUS="${EFFECT_LAUNCHER_STATUS} + CompCert arm64"
else
  # shellcheck disable=SC2086
  $CC_ARM64_CLEANROOM -std=c99 -Wall -Wextra -Werror -O2 -Wl,--build-id=none \
    -o "$BIN_DIR/wrela-launcher-arm64" \
    "$REPO_ROOT/specs/policy/launcher.c" "$REPO_ROOT/core/seed/hash.c"
  # shellcheck disable=SC2086
  $CC_ARM64_CLEANROOM -std=c99 -Wall -Wextra -Werror -O2 -Wl,--build-id=none \
    -o "$BIN_DIR/wrela-effect-launcher-arm64" \
    "$REPO_ROOT/specs/targets/wasm/effect_launcher.c"
  LAUNCHER_STATUS="${LAUNCHER_STATUS} + arm64 cc"
  EFFECT_LAUNCHER_STATUS="${EFFECT_LAUNCHER_STATUS} + arm64 cc"
fi

echo "  PASS: specs/policy/launcher.c        -> $LAUNCHER_STATUS"
echo "  PASS: specs/targets/wasm/effect_launcher.c -> $EFFECT_LAUNCHER_STATUS"

# ---- Step 3: Clean-Room Conformance Test Suite ----

echo ""
echo "[3/6] Running clean-room conformance test suite..."
make -C "$REPO_ROOT/verification/seed_proofs/cleanroom" CC="$HOST_CC" test
echo "  PASS: clean-room conformance tests"

# ---- Step 4: Prepare CAS Corpus (Provided or Self-Contained Smoke Corpus) ----

echo ""
SMOKE_THM_HEX=""
CORPUS_DESC=""
if [[ -n "$CAS_DIR" ]]; then
  if [[ ! -f "$CAS_DIR/v2/ledger.bin" ]]; then
    echo "ERROR: CAS ledger not found at $CAS_DIR/v2/ledger.bin" >&2
    exit 1
  fi
  CORPUS_DESC="external ($CAS_DIR)"
  echo "[4/6] Using provided v2 CAS corpus: $CAS_DIR"
else
  CAS_DIR="$WORK_DIR/smoke_cas"
  CORPUS_DESC="self-contained v2 genesis+HOL-W smoke corpus"
  echo "[4/6] Generating self-contained v2 smoke CAS corpus in $CAS_DIR..."
  cat > "$WORK_DIR/gen_smoke_cas.c" <<'CEOF'
#define _POSIX_C_SOURCE 200809L
#include "core.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

static CoreState g_st;
static uint8_t g_blob[65536];

typedef struct { uint8_t *p; uint32_t n, cap, n_ty, n_tm, n_ops, n_recs, rec_pos; } B;
static void b_u8(B *b, uint8_t v) { b->p[b->n++] = v; }
static void b_u16(B *b, uint16_t v) { le_wr16(b->p + b->n, v); b->n += 2u; }
static void b_u32(B *b, uint32_t v) { le_wr32(b->p + b->n, v); b->n += 4u; }
static void b_bytes(B *b, const void *src, uint32_t n) { if (n) memcpy(b->p + b->n, src, n); b->n += n; }
static void b_init(B *b, uint8_t *buf, uint32_t cap) {
    b->p = buf; b->n = 0u; b->cap = cap; b->n_ty = 0u; b->n_tm = 0u; b->n_ops = 0u; b->n_recs = 0u;
    b_bytes(b, "HOLB", 4u); b_u8(b, 2u); b_u8(b, 2u); b_u16(b, 0u);
    b->rec_pos = b->n; b_u32(b, 0u);
}
static void b_finish(B *b) { le_wr32(b->p + b->rec_pos, b->n_recs); }

static uint32_t r_tyapp0(B *b, uint32_t ext) { b_u8(b, TY_APP); b_u32(b, ext); b_u16(b, 0u); b->n_recs++; return b->n_ty++; }
static uint32_t r_tyvar(B *b, uint16_t id) { b_u8(b, TY_VAR); b_u16(b, id); b->n_recs++; return b->n_ty++; }
static uint32_t r_bvar(B *b, uint32_t i, uint32_t ty) { b_u8(b, TM_BVAR); b_u32(b, i); b_u32(b, ty); b->n_recs++; return b->n_tm++; }
static uint32_t r_fvar(B *b, uint32_t id, uint32_t ty) { b_u8(b, TM_FVAR); b_u32(b, id); b_u32(b, ty); b->n_recs++; return b->n_tm++; }
static uint32_t r_const1(B *b, uint32_t ext, uint32_t t0) { b_u8(b, TM_CONST); b_u32(b, ext); b_u16(b, 1u); b_u32(b, t0); b->n_recs++; return b->n_tm++; }
static uint32_t r_app(B *b, uint32_t f, uint32_t a) { b_u8(b, TM_APP); b_u32(b, f); b_u32(b, a); b->n_recs++; return b->n_tm++; }
static uint32_t r_abs(B *b, uint32_t ty, uint32_t bd) { b_u8(b, TM_ABS); b_u32(b, ty); b_u32(b, bd); b->n_recs++; return b->n_tm++; }

static uint32_t op_refl(B *b, uint32_t t) { b_u8(b, 0x20u); b_u32(b, t); b->n_recs++; return b->n_ops++; }
static uint32_t op_trans(B *b, uint32_t s1, uint32_t s2) { b_u8(b, 0x21u); b_u32(b, s1); b_u32(b, s2); b->n_recs++; return b->n_ops++; }
static uint32_t op_mkcomb(B *b, uint32_t s1, uint32_t s2) { b_u8(b, 0x22u); b_u32(b, s1); b_u32(b, s2); b->n_recs++; return b->n_ops++; }
static uint32_t op_abs(B *b, uint32_t id, uint32_t ty, uint32_t s) { b_u8(b, 0x23u); b_u32(b, id); b_u32(b, ty); b_u32(b, s); b->n_recs++; return b->n_ops++; }
static uint32_t op_beta(B *b, uint32_t ab, uint32_t arg) { b_u8(b, 0x24u); b_u32(b, ab); b_u32(b, arg); b->n_recs++; return b->n_ops++; }
static uint32_t op_assume(B *b, uint32_t p) { b_u8(b, 0x25u); b_u32(b, p); b->n_recs++; return b->n_ops++; }
static uint32_t op_deduct(B *b, uint32_t s1, uint32_t s2) { b_u8(b, 0x27u); b_u32(b, s1); b_u32(b, s2); b->n_recs++; return b->n_ops++; }
static uint32_t op_inst_type1(B *b, uint16_t tv, uint32_t ty, uint32_t s) { b_u8(b, 0x28u); b_u32(b, 1u); b_u16(b, tv); b_u32(b, ty); b_u32(b, s); b->n_recs++; return b->n_ops++; }
static uint32_t op_defconst(B *b, uint32_t ext, uint16_t ar, uint32_t rhs) { b_u8(b, 0x2Au); b_u32(b, ext); b_u16(b, ar); b_u32(b, rhs); b->n_recs++; return b->n_ops++; }
static uint32_t op_axiom(B *b, uint8_t idx) { b_u8(b, 0x2Cu); b_u8(b, idx); b->n_recs++; return b->n_ops++; }
static uint32_t op_refthm(B *b, const Digest128 *d) { b_u8(b, 0x2Du); b_bytes(b, d->b, 128u); b->n_recs++; return b->n_ops++; }

static void to_hex(const uint8_t *in, uint32_t n, char *out) {
    static const char H[16] = "0123456789abcdef";
    uint32_t i;
    for (i = 0u; i < n; i++) { out[2u * i] = H[in[i] >> 4u]; out[2u * i + 1u] = H[in[i] & 15u]; }
    out[2u * n] = '\0';
}

static int write_entry(const char *cas_dir, FILE *lfp, const uint8_t *blob, uint32_t len, const uint8_t rec[272]) {
    char h64[129], sub[4096], path[4096];
    FILE *bf;
    to_hex(rec + 16u, 64u, h64);
    snprintf(sub, sizeof(sub), "%s/v2/%.2s", cas_dir, h64);
    (void)mkdir(sub, 0755);
    snprintf(path, sizeof(path), "%s/%s.holb", sub, h64 + 2);
    bf = fopen(path, "wb");
    if (!bf || fwrite(blob, 1u, len, bf) != len || fclose(bf) != 0) return -1;
    if (fwrite(rec, 1u, 272u, lfp) != 272u) return -1;
    return 0;
}

int main(int argc, char **argv) {
    const char *dir;
    char v2dir[4096], lpath[4096], hex[257];
    FILE *lfp;
    B b;
    uint32_t i;
    Digest128 d0, d1, d_last;
    uint8_t rec[272];

    if (argc != 2) return 2;
    dir = argv[1];
    core_c_new(&g_st);
    (void)mkdir(dir, 0755);
    snprintf(v2dir, sizeof(v2dir), "%s/v2", dir);
    (void)mkdir(v2dir, 0755);
    snprintf(lpath, sizeof(lpath), "%s/ledger.bin", v2dir);
    lfp = fopen(lpath, "wb");
    if (!lfp) return 1;

    /* Entry 0: AXIOM 0 (AX_ETA) */
    b_init(&b, g_blob, sizeof(g_blob));
    (void)op_axiom(&b, 0u);
    b_finish(&b);
    if (core_c_admit(&g_st, 1u, b.p, b.n, &d0, rec) != OK || write_entry(dir, lfp, b.p, b.n, rec) != 0) {
        fprintf(stderr, "smoke entry 0 failed\n"); return 1;
    }

    /* Entry 1: Polymorphic DEF_CONST + INST_TYPE + MK_COMB + BETA + TRANS + ABS */
    {
        uint32_t tv0, tb, bv0, id0, x, bvb, idb, s_def, s_it, s_rx, s_c, s_b, s_tr;
        b_init(&b, g_blob, sizeof(g_blob));
        tv0 = r_tyvar(&b, 0u);
        tb  = r_tyapp0(&b, TY_BOOL);
        bv0 = r_bvar(&b, 0u, tv0);
        id0 = r_abs(&b, tv0, bv0);
        x   = r_fvar(&b, 7u, tb);
        bvb = r_bvar(&b, 0u, tb);
        idb = r_abs(&b, tb, bvb);
        s_def = op_defconst(&b, 0x52000001u, 1u, id0);
        s_it  = op_inst_type1(&b, 0u, tb, s_def);
        s_rx  = op_refl(&b, x);
        s_c   = op_mkcomb(&b, s_it, s_rx);
        s_b   = op_beta(&b, idb, x);
        s_tr  = op_trans(&b, s_c, s_b);
        (void)op_abs(&b, 7u, tb, s_tr);
        b_finish(&b);
        if (core_c_admit(&g_st, 1u, b.p, b.n, &d1, rec) != OK || write_entry(dir, lfp, b.p, b.n, rec) != 0) {
            fprintf(stderr, "smoke entry 1 failed\n"); return 1;
        }
    }

    /* Entry 2: REF_THM + ASSUME + DEDUCT_ANTISYM */
    {
        uint32_t tb, p, s_a;
        b_init(&b, g_blob, sizeof(g_blob));
        tb = r_tyapp0(&b, TY_BOOL);
        p  = r_fvar(&b, 42u, tb);
        (void)op_refthm(&b, &d1);
        s_a = op_assume(&b, p);
        (void)op_deduct(&b, s_a, s_a);
        b_finish(&b);
        if (core_c_admit(&g_st, 1u, b.p, b.n, &d_last, rec) != OK || write_entry(dir, lfp, b.p, b.n, rec) != 0) {
            fprintf(stderr, "smoke entry 2 failed\n"); return 1;
        }
    }

    /* Entries 3..34: 32 chained REF_THM + nested BETA entries for measurable replay work */
    for (i = 0u; i < 32u; i++) {
        uint32_t tb, eqc, vi, ap1, eqv, bv, idb;
        b_init(&b, g_blob, sizeof(g_blob));
        tb  = r_tyapp0(&b, TY_BOOL);
        eqc = r_const1(&b, CONST_EQ, tb);
        vi  = r_fvar(&b, 100u + i, tb);
        ap1 = r_app(&b, eqc, vi);
        eqv = r_app(&b, ap1, vi);
        bv  = r_bvar(&b, 0u, tb);
        idb = r_abs(&b, tb, bv);
        (void)op_refthm(&b, &d_last);
        (void)op_beta(&b, idb, eqv);
        b_finish(&b);
        if (core_c_admit(&g_st, 1u, b.p, b.n, &d_last, rec) != OK || write_entry(dir, lfp, b.p, b.n, rec) != 0) {
            fprintf(stderr, "smoke entry %u failed\n", 3u + i); return 1;
        }
    }

    if (fclose(lfp) != 0) return 1;
    to_hex(d_last.b, 128u, hex);
    printf("%s\n", hex);
    return 0;
}
CEOF
  "$HOST_CC" -std=c99 -Wall -Wextra -Werror -O2 -I"$REPO_ROOT/core/seed" \
    -o "$WORK_DIR/gen_smoke_cas" \
    "$WORK_DIR/gen_smoke_cas.c" \
    "$REPO_ROOT/core/seed/hol.c" \
    "$REPO_ROOT/core/seed/vm.c" \
    "$REPO_ROOT/core/seed/ledger.c" \
    "$REPO_ROOT/core/seed/hash.c"
  SMOKE_THM_HEX="$("$WORK_DIR/gen_smoke_cas" "$CAS_DIR")"
  echo "  PASS: generated smoke corpus (35 entries, last thm=${SMOKE_THM_HEX:0:32}...)"
fi

# ---- Step 5: Execute All 4 Cells & Assert Bit-Identical Output ----

echo ""
echo "[5/6] Running 4-cell (implementation x CPU) replay..."

run_cell() {
  local label="$1"
  shift
  local out
  out="$("$@")" || return $?
  echo "  $label: $out" >&2
  printf '%s' "$out"
}

extract_first_thm_hex() {
  local ledger="$1"
  local idx=0
  local rec_hex kind_hex
  while true; do
    rec_hex="$(dd if="$ledger" bs=272 skip="$idx" count=1 2>/dev/null | od -An -tx1 -v | tr -d ' \t\r\n')"
    [[ "${#rec_hex}" -eq 544 ]] || break
    kind_hex="${rec_hex:24:2}"
    if [[ "$kind_hex" == "01" || "$kind_hex" == "03" ]]; then
      printf '%s' "${rec_hex:288:256}"
      return 0
    fi
    idx=$((idx + 1))
  done
  return 0
}

CELL1_OUT="$(run_cell "Cell 1 (core/seed x86_64) " "${RUN_X86_64[@]}" "$BIN_DIR/holw-seed-x86_64" replay --cas "$CAS_DIR")"
CELL2_OUT="$(run_cell "Cell 2 (cleanroom x86_64) " "${RUN_X86_64[@]}" "$BIN_DIR/holw-cleanroom-x86_64" replay --cas "$CAS_DIR")"
CELL3_OUT="$(run_cell "Cell 3 (core/seed arm64)  " "${RUN_ARM64[@]}" "$BIN_DIR/holw-seed-arm64" replay --cas "$CAS_DIR")"
CELL4_OUT="$(run_cell "Cell 4 (cleanroom arm64)  " "${RUN_ARM64[@]}" "$BIN_DIR/holw-cleanroom-arm64" replay --cas "$CAS_DIR")"

if [[ "$CELL1_OUT" != "$CELL2_OUT" || "$CELL1_OUT" != "$CELL3_OUT" || "$CELL1_OUT" != "$CELL4_OUT" ]]; then
  echo "FAIL: 4-cell replay digest MISMATCH!" >&2
  echo "  Cell 1: $CELL1_OUT" >&2
  echo "  Cell 2: $CELL2_OUT" >&2
  echo "  Cell 3: $CELL3_OUT" >&2
  echo "  Cell 4: $CELL4_OUT" >&2
  exit 1
fi

# Validate exact output format: "tip <256hex> entries <N>"
if ! printf '%s\n' "$CELL1_OUT" | grep -Eq '^tip [0-9a-f]{256} entries [0-9]+$'; then
  echo "FAIL: unexpected replay output format: $CELL1_OUT" >&2
  exit 1
fi

TIP_HEX="$(printf '%s\n' "$CELL1_OUT" | awk '{print $2}')"
ENTRY_COUNT="$(printf '%s\n' "$CELL1_OUT" | awk '{print $4}')"

# Cross-check has-thm across all 4 cells (smoke corpus or first HOLB/CHK record of external CAS)
CHECK_THM_HEX="$SMOKE_THM_HEX"
if [[ -z "$CHECK_THM_HEX" ]]; then
  CHECK_THM_HEX="$(extract_first_thm_hex "$CAS_DIR/v2/ledger.bin")"
fi
if [[ -n "$CHECK_THM_HEX" ]]; then
  "${RUN_X86_64[@]}" "$BIN_DIR/holw-seed-x86_64" has-thm --cas "$CAS_DIR" "$CHECK_THM_HEX"
  "${RUN_X86_64[@]}" "$BIN_DIR/holw-cleanroom-x86_64" has-thm --cas "$CAS_DIR" "$CHECK_THM_HEX"
  "${RUN_ARM64[@]}" "$BIN_DIR/holw-seed-arm64" has-thm --cas "$CAS_DIR" "$CHECK_THM_HEX"
  "${RUN_ARM64[@]}" "$BIN_DIR/holw-cleanroom-arm64" has-thm --cas "$CAS_DIR" "$CHECK_THM_HEX"
  echo "  PASS: has-thm agreed across all 4 cells (thm=${CHECK_THM_HEX:0:32}...)"
fi

echo "  PASS: ALL 4 CELLS BIT-IDENTICAL (tip=${TIP_HEX:0:32}... entries=$ENTRY_COUNT)"

# ---- Step 6: CompCert vs cc -O2 Replay Wall-Time Benchmark ----

echo ""
echo "[6/6] Measuring CompCert ccomp vs cc -O2 replay wall time..."

PERF_LINE="N/A (CompCert ccomp not installed; Cell 1 used $CELL1_CC)"
if [[ "$CELL1_IS_CCOMP" -eq 1 && "$HOST_ARCH" == "x86_64" ]]; then
  build_seed_deterministic "$HOST_CC" "-std=c99 -pedantic -Wall -Wextra -Werror -O2" \
    "$WORK_DIR/build_hostcc_bench" "$BIN_DIR/holw-seed-hostcc"

  # Warmup + measure single replay to pick iteration count
  t0="$(now_ns)"
  "$BIN_DIR/holw-seed-hostcc" replay --cas "$CAS_DIR" >/dev/null
  t1="$(now_ns)"
  single_ns=$((t1 - t0))
  # Trivial corpus threshold: single replay < 5 ms (5,000,000 ns)
  IS_NONTRIVIAL=0
  if [[ "$single_ns" -ge 5000000 ]]; then
    IS_NONTRIVIAL=1
    BENCH_ITERS=5
  else
    BENCH_ITERS=25
  fi

  t0="$(now_ns)"
  for ((i = 0; i < BENCH_ITERS; i++)); do
    "$BIN_DIR/holw-seed-x86_64" replay --cas "$CAS_DIR" >/dev/null
  done
  t1="$(now_ns)"
  CCOMP_NS=$((t1 - t0))

  t0="$(now_ns)"
  for ((i = 0; i < BENCH_ITERS; i++)); do
    "$BIN_DIR/holw-seed-hostcc" replay --cas "$CAS_DIR" >/dev/null
  done
  t1="$(now_ns)"
  HOSTCC_NS=$((t1 - t0))

  CCOMP_MS="$(awk -v ns="$CCOMP_NS" -v n="$BENCH_ITERS" 'BEGIN { printf "%.3f", (ns / n) / 1e6 }')"
  HOSTCC_MS="$(awk -v ns="$HOSTCC_NS" -v n="$BENCH_ITERS" 'BEGIN { printf "%.3f", (ns / n) / 1e6 }')"
  RATIO="$(awk -v a="$CCOMP_NS" -v b="$HOSTCC_NS" 'BEGIN { if (b <= 0) b = 1; printf "%.3f", a / b }')"
  OVERHEAD_PCT="$(awk -v a="$CCOMP_NS" -v b="$HOSTCC_NS" 'BEGIN { if (b <= 0) b = 1; printf "%.1f", ((a - b) / b) * 100.0 }')"
  EXCEEDS_40="$(awk -v a="$CCOMP_NS" -v b="$HOSTCC_NS" 'BEGIN { if (b <= 0) b = 1; print (a / b > 1.40) ? 1 : 0 }')"

  PERF_LINE="ccomp=${CCOMP_MS}ms/run vs hostcc=${HOSTCC_MS}ms/run (iters=${BENCH_ITERS}, ratio=${RATIO}x, overhead=${OVERHEAD_PCT}%, nontrivial=${IS_NONTRIVIAL})"
  echo "  $PERF_LINE"

  if [[ "$EXCEEDS_40" -eq 1 ]]; then
    if [[ "$ENFORCE_PERF" -eq 1 && "$IS_NONTRIVIAL" -eq 1 ]]; then
      echo "FAIL: CompCert replay overhead (${OVERHEAD_PCT}%) exceeds 40% gate on non-trivial corpus!" >&2
      exit 1
    else
      echo "  WARN: CompCert replay overhead (${OVERHEAD_PCT}%) > 40% (nontrivial=${IS_NONTRIVIAL}, enforce=${ENFORCE_PERF})"
    fi
  else
    echo "  PASS: CompCert replay overhead (${OVERHEAD_PCT}%) <= 40% gate"
  fi
else
  echo "  $PERF_LINE"
fi

# ---- Optional Output Artifacts & Deterministic Release Packing ----

if [[ -n "$OUT_DIR" ]]; then
  mkdir -p "$OUT_DIR"
  OUT_ABS="$(cd "$OUT_DIR" && pwd)"

  GIT_HEAD="unknown"
  if command -v git >/dev/null 2>&1 && git -C "$REPO_ROOT" rev-parse HEAD >/dev/null 2>&1; then
    GIT_HEAD="$(git -C "$REPO_ROOT" rev-parse HEAD)"
  fi

  if [[ "$PACK_RELEASE" -eq 1 ]]; then
    echo ""
    echo "Packing deterministic release bundles into $OUT_ABS..."

    # 1. wrela-toolchain-linux-x86_64.tar.zst
    STAGE_X64="$WORK_DIR/stage_x86_64/wrela-toolchain-linux-x86_64"
    mkdir -p "$STAGE_X64"
    cp "$BIN_DIR/holw-seed-x86_64" "$STAGE_X64/holw-seed"
    cp "$BIN_DIR/wrela-launcher-x86_64" "$STAGE_X64/wrela-launcher"
    cp "$BIN_DIR/wrela-effect-launcher-x86_64" "$STAGE_X64/wrela-effect-launcher"
    chmod 0755 "$STAGE_X64/holw-seed" "$STAGE_X64/wrela-launcher" "$STAGE_X64/wrela-effect-launcher"
    tar --sort=name --mtime='UTC 1970-01-01' --owner=0 --group=0 --numeric-owner \
      -C "$WORK_DIR/stage_x86_64" -cf - wrela-toolchain-linux-x86_64 \
      | zstd -q -19 -T0 -o "$OUT_ABS/wrela-toolchain-linux-x86_64.tar.zst"

    # 2. wrela-toolchain-linux-arm64.tar.zst
    STAGE_ARM="$WORK_DIR/stage_arm64/wrela-toolchain-linux-arm64"
    mkdir -p "$STAGE_ARM"
    cp "$BIN_DIR/holw-seed-arm64" "$STAGE_ARM/holw-seed"
    cp "$BIN_DIR/wrela-launcher-arm64" "$STAGE_ARM/wrela-launcher"
    cp "$BIN_DIR/wrela-effect-launcher-arm64" "$STAGE_ARM/wrela-effect-launcher"
    chmod 0755 "$STAGE_ARM/holw-seed" "$STAGE_ARM/wrela-launcher" "$STAGE_ARM/wrela-effect-launcher"
    tar --sort=name --mtime='UTC 1970-01-01' --owner=0 --group=0 --numeric-owner \
      -C "$WORK_DIR/stage_arm64" -cf - wrela-toolchain-linux-arm64 \
      | zstd -q -19 -T0 -o "$OUT_ABS/wrela-toolchain-linux-arm64.tar.zst"

    # 3. Pruned wrela-cas-<tag>.tar.zst (reachable admitted blobs + v2/ledger.bin ONLY; zero 3b scratch)
    STAGE_CAS="$WORK_DIR/stage_cas/v2"
    mkdir -p "$STAGE_CAS"
    cp "$CAS_DIR/v2/ledger.bin" "$STAGE_CAS/ledger.bin"
    od -An -tx1 -v "$CAS_DIR/v2/ledger.bin" | tr -d ' \t\r\n' | fold -w 544 | while IFS= read -r rec_hex || [[ -n "$rec_hex" ]]; do
      [[ -n "$rec_hex" ]] || continue
      kind_hex="${rec_hex:24:2}"
      h64="${rec_hex:32:128}"
      case "$kind_hex" in
        01) ext="holb" ;;
        02) ext="reg" ;;
        03) ext="chk" ;;
        *) echo "ERROR: unknown ledger record kind 0x$kind_hex" >&2; exit 1 ;;
      esac
      prefix="${h64:0:2}"
      rest="${h64:2}"
      src_blob="$CAS_DIR/v2/$prefix/$rest.$ext"
      if [[ ! -f "$src_blob" ]]; then
        echo "ERROR: missing reachable CAS blob: $src_blob" >&2
        exit 1
      fi
      mkdir -p "$STAGE_CAS/$prefix"
      cp "$src_blob" "$STAGE_CAS/$prefix/$rest.$ext"
    done
    tar --sort=name --mtime='UTC 1970-01-01' --owner=0 --group=0 --numeric-owner \
      -C "$WORK_DIR/stage_cas" -cf - v2 \
      | zstd -q -19 -T0 -o "$OUT_ABS/wrela-cas-${RELEASE_TAG}.tar.zst"

    echo "  PASS: packed wrela-toolchain-linux-{x86_64,arm64}.tar.zst and wrela-cas-${RELEASE_TAG}.tar.zst"
  fi

  # Write 4-cell attestation transcript
  ATTEST="$OUT_ABS/attestation-4cell.txt"
  cat > "$ATTEST" <<EOF
Wrela Stage 4 M3 — 4-Cell (Implementation x CPU) Release Attestation
====================================================================
Timestamp UTC:   $(date -u +"%Y-%m-%dT%H:%M:%SZ")
Git HEAD:        $GIT_HEAD
Release Tag:     $RELEASE_TAG
Host Arch:       $HOST_ARCH (x86_64: $X86_64_EXEC_MODE, arm64: $ARM64_EXEC_MODE)
Corpus:          $CORPUS_DESC
Ledger Entries:  $ENTRY_COUNT
Verified Tip:    $TIP_HEX

Compilers & Binary Digests (v2:sha512+sha3_512):
  Cell 1 (core/seed x86_64):   $CELL1_CC | $(compiler_ver "$CELL1_CC")
    binary_v2:                 $CELL1_DIGEST
    reproducible_2dir:         PASS
  Cell 2 (cleanroom x86_64):   $CELL2_CC | $(compiler_ver "$CELL2_CC")
    binary_v2:                 $CELL2_DIGEST
  Cell 3 (core/seed arm64):    $CELL3_CC | $(compiler_ver "$CELL3_CC")
    binary_v2:                 $CELL3_DIGEST
    reproducible_2dir:         PASS
  Cell 4 (cleanroom arm64):    $CELL4_CC | $(compiler_ver "$CELL4_CC")
    binary_v2:                 $CELL4_DIGEST

Launcher Verification:
  specs/policy/launcher.c:                $LAUNCHER_STATUS
  specs/targets/wasm/effect_launcher.c:   $EFFECT_LAUNCHER_STATUS
  cleanroom conformance suite:            PASS

4-Cell Replay Transcript:
  Cell 1 (core/seed x86_64): $CELL1_OUT
  Cell 2 (cleanroom x86_64): $CELL2_OUT
  Cell 3 (core/seed arm64):  $CELL3_OUT
  Cell 4 (cleanroom arm64):  $CELL4_OUT
  Verdict:                   PASS (ALL 4 CELLS BIT-IDENTICAL)

CompCert vs cc -O2 Benchmark:
  $PERF_LINE
EOF

  # Write deterministic SHA512SUMS and SHA3-512SUMS
  (
    cd "$OUT_ABS"
    rm -f SHA512SUMS SHA3-512SUMS
    shopt -s nullglob
    files=()
    for f in *.tar.zst attestation-4cell.txt; do
      files+=("$f")
    done
    IFS=$'\n' sorted_files=($(printf '%s\n' "${files[@]}" | sort))
    unset IFS
    for f in "${sorted_files[@]}"; do
      printf '%s  %s\n' "$(hash_sha512_file "$f")" "$f" >> SHA512SUMS
      printf '%s  %s\n' "$(hash_sha3_512_file "$f")" "$f" >> SHA3-512SUMS
    done
  )
  echo "  PASS: wrote $OUT_ABS/{attestation-4cell.txt,SHA512SUMS,SHA3-512SUMS}"
fi

echo ""
echo "ALL CHECKS PASSED: 4-cell bit-identical tip=$TIP_HEX entries=$ENTRY_COUNT"
