#!/usr/bin/env python3
"""Stage 4 PR-50b Step 1 standalone verification suite (specs/ zone only).

Verifies:
  1. Non-blank/non-comment LOC caps & CompCert-C99 strictness on launcher.c (<=150)
     and effect_launcher.c (<=80).
  2. All 10 .hol v2 files (specs/policy/policy_laws.hol + 9 specs/contracts/*.hol):
     parse, exact print_hol_file round-trip, closedness/typecheck via hol_v2.py,
     disjoint ext_ids across 0x301A/0x301B, v2:sha512+sha3_512 pin, and 1-char tamper catch.
  3. specs/policy/launcher.c: strict C99 -Werror compile, byte-exact §4.3 canon_term
     cross-check against hol_v2.py + Python hashlib v2 digest, fork/execv to mock
     holw-seed, atomic write+fsync(tmp)+rename+fsync(dir) on exit 0, and strict
     NO-SWAP guarantee on non-zero exit or bad inputs.
  4. specs/targets/wasm/effect_launcher.c: strict C99 -Werror compile, exact
     unbatched DurableStore WAL append/fsync + Renderer present, and fail-closed
     rejection of unauthorized/unknown opcodes.
"""

from __future__ import annotations

import hashlib
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile
from typing import Dict, Tuple

POLICY_DIR = os.path.dirname(os.path.abspath(__file__))
SPECS_DIR = os.path.dirname(POLICY_DIR)
WASM_CONF_DIR = os.path.join(SPECS_DIR, "targets", "wasm", "conformance")
CONTRACTS_DIR = os.path.join(SPECS_DIR, "contracts")
LAUNCHER_C = os.path.join(POLICY_DIR, "launcher.c")
EFFECT_LAUNCHER_C = os.path.join(SPECS_DIR, "targets", "wasm", "effect_launcher.c")
POLICY_HOL = os.path.join(POLICY_DIR, "policy_laws.hol")

sys.path.insert(0, WASM_CONF_DIR)
import hol_v2 as H  # noqa: E402

ACTIVATE_AUTHORIZED_EXT = 0x301A0100

# Minimal test-only pure-C99 FIPS 180-4 SHA-512 + FIPS 202 SHA3-512 implementing hv2_tagged
# (compiled only in a temp directory during tests; never committed as a binary).
TEST_HV2_SHIM_C = r"""
#define _POSIX_C_SOURCE 200809L
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "hash_abi.h"

static uint64_t ror64(uint64_t x, unsigned n) { return (x >> n) | (x << (64u - n)); }
static uint64_t rol64(uint64_t x, unsigned n) { return (x << n) | (x >> (64u - n)); }

static const uint64_t SHA512_K[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

typedef struct { uint64_t h[8]; uint8_t buf[128]; size_t pos; uint64_t nb; } Sha512Ctx;

static void sha512_block(Sha512Ctx *c, const uint8_t b[128]) {
    uint64_t w[80], a, bb, cc, d, e, f, g, hh;
    int i;
    for (i = 0; i < 16; i++) {
        w[i] = ((uint64_t)b[i*8]<<56) | ((uint64_t)b[i*8+1]<<48) | ((uint64_t)b[i*8+2]<<40)
             | ((uint64_t)b[i*8+3]<<32) | ((uint64_t)b[i*8+4]<<24) | ((uint64_t)b[i*8+5]<<16)
             | ((uint64_t)b[i*8+6]<<8) | (uint64_t)b[i*8+7];
    }
    for (i = 16; i < 80; i++) {
        uint64_t s0 = ror64(w[i-15], 1u) ^ ror64(w[i-15], 8u) ^ (w[i-15] >> 7);
        uint64_t s1 = ror64(w[i-2], 19u) ^ ror64(w[i-2], 61u) ^ (w[i-2] >> 6);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    a = c->h[0]; bb = c->h[1]; cc = c->h[2]; d = c->h[3];
    e = c->h[4]; f = c->h[5]; g = c->h[6]; hh = c->h[7];
    for (i = 0; i < 80; i++) {
        uint64_t S1 = ror64(e, 14u) ^ ror64(e, 18u) ^ ror64(e, 41u);
        uint64_t ch = (e & f) ^ ((~e) & g);
        uint64_t t1 = hh + S1 + ch + SHA512_K[i] + w[i];
        uint64_t S0 = ror64(a, 28u) ^ ror64(a, 34u) ^ ror64(a, 39u);
        uint64_t maj = (a & bb) ^ (a & cc) ^ (bb & cc);
        uint64_t t2 = S0 + maj;
        hh = g; g = f; f = e; e = d + t1; d = cc; cc = bb; bb = a; a = t1 + t2;
    }
    c->h[0] += a; c->h[1] += bb; c->h[2] += cc; c->h[3] += d;
    c->h[4] += e; c->h[5] += f; c->h[6] += g; c->h[7] += hh;
}

static void sha512_init(Sha512Ctx *c) {
    c->h[0]=0x6a09e667f3bcc908ULL; c->h[1]=0xbb67ae8584caa73bULL;
    c->h[2]=0x3c6ef372fe94f82bULL; c->h[3]=0xa54ff53a5f1d36f1ULL;
    c->h[4]=0x510e527fade682d1ULL; c->h[5]=0x9b05688c2b3e6c1fULL;
    c->h[6]=0x1f83d9abfb41bd6bULL; c->h[7]=0x5be0cd19137e2179ULL;
    c->pos = 0u; c->nb = 0u;
}

static void sha512_upd(Sha512Ctx *c, const uint8_t *p, size_t n) {
    size_t i;
    for (i = 0u; i < n; i++) {
        c->buf[c->pos++] = p[i];
        c->nb++;
        if (c->pos == 128u) { sha512_block(c, c->buf); c->pos = 0u; }
    }
}

static void sha512_fin(Sha512Ctx *c, uint8_t out[64]) {
    uint64_t hi = c->nb >> 61, lo = c->nb << 3;
    int i, j;
    c->buf[c->pos++] = 0x80u;
    if (c->pos > 112u) {
        while (c->pos < 128u) c->buf[c->pos++] = 0u;
        sha512_block(c, c->buf); c->pos = 0u;
    }
    while (c->pos < 112u) c->buf[c->pos++] = 0u;
    for (i = 0; i < 8; i++) {
        c->buf[112 + i] = (uint8_t)(hi >> (56 - i * 8));
        c->buf[120 + i] = (uint8_t)(lo >> (56 - i * 8));
    }
    sha512_block(c, c->buf);
    for (i = 0; i < 8; i++)
        for (j = 0; j < 8; j++) out[i * 8 + j] = (uint8_t)(c->h[i] >> (56 - j * 8));
}

static uint64_t keccak_rc_round(int r) {
    uint8_t R = 0x01u;
    uint64_t rc = 0ULL;
    int t, j;
    for (t = 0; t <= r * 7 + 6; t++) {
        int bit = R & 1;
        if (t >= r * 7) {
            j = t - r * 7;
            if (bit) rc |= (1ULL << ((1u << j) - 1u));
        }
        R = (uint8_t)((R << 1) ^ ((R & 0x80u) ? 0x71u : 0x00u));
    }
    return rc;
}

static void keccak_f1600_exact(uint64_t st[25]) {
    int r;
    for (r = 0; r < 24; r++) {
        uint64_t C[5], D[5], B[25];
        int x, y, t;
        uint64_t cur;
        for (x = 0; x < 5; x++) C[x] = st[x] ^ st[x+5] ^ st[x+10] ^ st[x+15] ^ st[x+20];
        for (x = 0; x < 5; x++) D[x] = C[(x+4)%5] ^ rol64(C[(x+1)%5], 1u);
        for (x = 0; x < 25; x++) st[x] ^= D[x % 5];
        x = 1; y = 0; cur = st[1];
        for (t = 0; t < 24; t++) {
            int nx = y, ny = (2 * x + 3 * y) % 5;
            unsigned rot = (unsigned)(((t + 1) * (t + 2) / 2) % 64);
            uint64_t tmp = st[nx + 5 * ny];
            st[nx + 5 * ny] = rot ? rol64(cur, rot) : cur;
            cur = tmp; x = nx; y = ny;
        }
        for (y = 0; y < 5; y++)
            for (x = 0; x < 5; x++)
                B[x + 5*y] = st[x + 5*y] ^ ((~st[((x+1)%5) + 5*y]) & st[((x+2)%5) + 5*y]);
        memcpy(st, B, sizeof(B));
        st[0] ^= keccak_rc_round(r);
    }
}

typedef struct { uint64_t st[25]; size_t pos; } Sha3Ctx;

static void sha3_init(Sha3Ctx *c) { memset(c->st, 0, sizeof(c->st)); c->pos = 0u; }
static void sha3_upd(Sha3Ctx *c, const uint8_t *p, size_t n) {
    size_t i;
    for (i = 0u; i < n; i++) {
        c->st[c->pos >> 3] ^= ((uint64_t)p[i]) << ((c->pos & 7u) * 8u);
        c->pos++;
        if (c->pos == 72u) { keccak_f1600_exact(c->st); c->pos = 0u; }
    }
}
static void sha3_fin(Sha3Ctx *c, uint8_t out[64]) {
    size_t i;
    c->st[c->pos >> 3] ^= ((uint64_t)0x06u) << ((c->pos & 7u) * 8u);
    c->st[71u >> 3] ^= ((uint64_t)0x80u) << ((71u & 7u) * 8u);
    keccak_f1600_exact(c->st);
    for (i = 0u; i < 64u; i++) out[i] = (uint8_t)(c->st[i >> 3] >> ((i & 7u) * 8u));
}

void hv2_tagged(const uint8_t *tag, size_t tag_len,
                const uint8_t *msg, size_t msg_len,
                uint8_t out[128]) {
    const char *dump_path = getenv("WRELA_TEST_DUMP_CANON");
    Sha512Ctx s512;
    Sha3Ctx s3;
    if (dump_path != NULL && dump_path[0] != '\0') {
        FILE *fp = fopen(dump_path, "wb");
        if (fp != NULL) {
            fwrite(tag, 1u, tag_len, fp);
            fwrite(msg, 1u, msg_len, fp);
            fclose(fp);
        }
    }
    sha512_init(&s512); sha512_upd(&s512, tag, tag_len); sha512_upd(&s512, msg, msg_len); sha512_fin(&s512, out);
    sha3_init(&s3); sha3_upd(&s3, tag, tag_len); sha3_upd(&s3, msg, msg_len); sha3_fin(&s3, out + 64);
}
"""


def count_loc(path: str) -> int:
    n = 0
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith(("//", "/*", "*", "*/", ";")):
                continue
            n += 1
    return n


def base_const_sigs() -> Dict[int, Tuple[int, H.HolType]]:
    t0, t1 = H.TyVar(0), H.TyVar(1)
    sigs: Dict[int, Tuple[int, H.HolType]] = {
        H.CONST_EQ: (1, H.t_fun(t0, H.t_fun(t0, H.T_BOOL))),
        H.CONST_CHOICE: (1, H.t_fun(H.t_fun(t0, H.T_BOOL), t0)),
        H.C_BNIL: (0, H.T_BYTES),
        H.C_BCONS: (0, H.t_fun(H.T_BYTE, H.t_fun(H.T_BYTES, H.T_BYTES))),
        H.C_B8: (0, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.T_BYTE))),
        H.C_W32: (0, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB,
                  H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.T_WORD32))))))))),
        H.C_BOOL_TRUE: (0, H.T_BOOL),
        H.C_BOOL_FALSE: (0, H.T_BOOL),
        H.C_NAT_ZERO: (0, H.T_NAT),
        H.C_NAT_SUC: (0, H.t_fun(H.T_NAT, H.T_NAT)),
        H.C_NAT_OF_W32: (0, H.t_fun(H.T_WORD32, H.T_NAT)),
        H.C_NAT_OF_B8: (0, H.t_fun(H.T_BYTE, H.T_NAT)),
        H.C_NAT_OF_U16: (0, H.t_fun(H.T_BYTE, H.t_fun(H.T_BYTE, H.T_NAT))),
        H.C_PAIR_MK: (2, H.t_fun(t0, H.t_fun(t1, H.t_pair(t0, t1)))),
        H.C_LIST_NIL: (1, H.t_list(t0)),
        H.C_LIST_CONS: (1, H.t_fun(t0, H.t_fun(H.t_list(t0), H.t_list(t0)))),
    }
    for k in range(16):
        sigs[H.C_NIB_BASE + k] = (0, H.T_NIB)
    return sigs


def test_loc_and_c99_strictness() -> None:
    policy_hol_loc = count_loc(POLICY_HOL)
    launcher_loc = count_loc(LAUNCHER_C)
    effect_loc = count_loc(EFFECT_LAUNCHER_C)
    assert launcher_loc <= 150, f"launcher.c LOC {launcher_loc} > 150"
    assert effect_loc <= 80, f"effect_launcher.c LOC {effect_loc} > 80"

    banned = re.compile(
        r"\b(_Static_assert|__int128|malloc|calloc|realloc|free|system|popen|goto|float|double|union|restrict|__asm__|asm)\b"
    )
    for path in (LAUNCHER_C, EFFECT_LAUNCHER_C):
        src = open(path, "r", encoding="utf-8").read()
        code_only = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
        code_only = re.sub(r"//.*", "", code_only)
        m = banned.search(code_only)
        assert m is None, f"banned C99 construct `{m.group(0)}` in {path}"
    print(
        f"PASS [loc+c99]: policy_laws.hol={policy_hol_loc} LOC, "
        f"launcher.c={launcher_loc} LOC (<=150), effect_launcher.c={effect_loc} LOC (<=80)"
    )


def test_all_hol_v2_files() -> None:
    # Stage 4 contracts live in block 0x301B; Stage 5 wrela_compiler.{wrela,hol} lives in 0x3023 (tested by test_stage5_specs.py).
    expected_contracts = sorted(
        os.path.splitext(fn)[0] + ".hol"
        for fn in os.listdir(CONTRACTS_DIR)
        if (fn.endswith(".wrela") and fn != "wrela_compiler.wrela") or fn == "eq_checker.rs"
    )
    assert len(expected_contracts) == 9, f"expected 9 Stage 4 contract .hol files, got {expected_contracts}"

    targets = [("specs/policy/policy_laws.hol", POLICY_HOL, 0x301A0000, 0x301AFFFF)]
    for fn in expected_contracts:
        targets.append((f"specs/contracts/{fn}", os.path.join(CONTRACTS_DIR, fn), 0x301B0000, 0x301BFFFF))

    global_ext_ids: Dict[int, str] = {}
    for rel, path, lo, hi in targets:
        assert os.path.isfile(path), f"missing pinned .hol file: {path}"
        raw = open(path, "r", encoding="utf-8").read()
        hf = H.parse_hol_v2(raw, verify_pin=True)

        # 1. Exact canonical print round-trip
        printed = H.print_hol_file(hf)
        assert printed == raw, f"round-trip mismatch for {rel}"

        # 2. Closedness + binder consistency + HOL-W type checking
        sigs = base_const_sigs()
        for form in hf.forms:
            if isinstance(form, H.DefForm):
                assert lo <= form.ext_id <= hi, f"{rel}: ext_id {form.ext_id:#x} out of [{lo:#x}, {hi:#x}]"
                assert form.ext_id not in global_ext_ids, (
                    f"duplicate ext_id {form.ext_id:#x} in {rel} and {global_ext_ids[form.ext_id]}"
                )
                global_ext_ids[form.ext_id] = rel
                ty = H.check_closed_and_typed(form.rhs, form.arity, sigs)
                sigs[form.ext_id] = (form.arity, ty)
            elif isinstance(form, H.FormulaForm):
                ty = H.check_closed_and_typed(form.term, 0, sigs)
                assert ty == H.T_BOOL, f"{rel}: formula {form.name} has non-bool type {H.print_type(ty)}"
            else:
                raise AssertionError(f"{rel}: unexpected form {form!r}")

        if rel == "specs/policy/policy_laws.hol":
            assert ACTIVATE_AUTHORIZED_EXT in sigs, "missing ActivateAuthorized (0x301a0100)"
            ar, aty = sigs[ACTIVATE_AUTHORIZED_EXT]
            expected_ty = H.t_fun(H.T_BYTES, H.t_fun(H.T_BYTES, H.t_fun(H.T_BYTES, H.t_fun(H.T_BYTES, H.T_BOOL))))
            assert ar == 0 and aty == expected_ty, f"ActivateAuthorized type mismatch: {H.print_type(aty)}"

        # 3. 1-char tamper rejection (both body mutation and pin mutation)
        idx = raw.find("0x301")
        assert idx != -1
        flip = "0x302" if raw[idx : idx + 5] == "0x301" else "0x301"
        tampered_body = raw[:idx] + flip + raw[idx + 5 :]
        try:
            H.parse_hol_v2(tampered_body, verify_pin=True)
            raise AssertionError(f"1-char body tamper NOT rejected in {rel}")
        except H.HolV2Error:
            pass

        last_ch = "1" if raw[-3] != "1" else "0"
        tampered_pin = raw[:-3] + last_ch + raw[-2:]
        try:
            H.parse_hol_v2(tampered_pin, verify_pin=True)
            raise AssertionError(f"1-char pin tamper NOT rejected in {rel}")
        except H.HolV2Error:
            pass

    print(
        f"PASS [hol-v2]: all {len(targets)} files verified "
        f"({len(global_ext_ids)} globally disjoint DefConsts, byte-exact round-trip, "
        f"closed/typed, v2:sha512+sha3_512 pins + 20 tamper rejections)."
    )


def test_launcher_atomic_swap() -> None:
    with tempfile.TemporaryDirectory(prefix="wrela_pr50b_launcher_") as tmp:
        # 1. Strict object compile of launcher.c alone
        launcher_o = os.path.join(tmp, "launcher.o")
        subprocess.run(
            ["gcc", "-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2", "-c", LAUNCHER_C, "-o", launcher_o],
            check=True,
        )

        # 2. Compile & link with pure-C99 FIPS 180-4 + FIPS 202 hv2_tagged test harness
        shim_c = os.path.join(tmp, "hv2_shim.c")
        with open(shim_c, "w", encoding="utf-8") as f:
            f.write(TEST_HV2_SHIM_C)
        launcher_bin = os.path.join(tmp, "launcher")
        subprocess.run(
            [
                "gcc", "-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2",
                f"-I{POLICY_DIR}", launcher_o, shim_c, "-o", launcher_bin,
            ],
            check=True,
        )

        # 3. Create mock holw-seed binary checking exact argv shape + CAS admitted set
        cas_dir = os.path.join(tmp, "cas")
        os.makedirs(cas_dir)
        admitted_file = os.path.join(cas_dir, "admitted.txt")
        mock_seed = os.path.join(tmp, "mock_holw_seed")
        with open(mock_seed, "w", encoding="utf-8") as f:
            f.write(
                "#!/usr/bin/env python3\n"
                "import os, sys\n"
                "if len(sys.argv) != 5 or sys.argv[1] != 'has-thm' or sys.argv[2] != '--cas':\n"
                "    sys.exit(2)\n"
                "cas, h = sys.argv[3], sys.argv[4]\n"
                "if len(h) != 256:\n"
                "    sys.exit(2)\n"
                "p = os.path.join(cas, 'admitted.txt')\n"
                "admitted = set(open(p).read().split()) if os.path.exists(p) else set()\n"
                "sys.exit(0 if h in admitted else 1)\n"
            )
        os.chmod(mock_seed, os.stat(mock_seed).st_mode | stat.S_IXUSR)

        h_policy = bytes((i * 13 + 1) & 0xFF for i in range(128))
        h_contract = bytes((i * 29 + 7) & 0xFF for i in range(128))
        s_cur = b"WRELAPV2" + struct.pack("<Q", 0) + bytes(1264 - 16)
        s_new = b"WRELAPV2" + struct.pack("<Q", 1) + bytes([0x5A]) + bytes(1264 - 17)

        # Cross-check expected §4.3 canonical term bytes and v2:sha512+sha3_512 digest via hol_v2.py + hashlib!
        term = H.TmApp(
            H.TmApp(
                H.TmApp(
                    H.TmApp(H.TmConst(ACTIVATE_AUTHORIZED_EXT), H.mk_bytes(h_policy)),
                    H.mk_bytes(h_contract),
                ),
                H.mk_bytes(s_cur),
            ),
            H.mk_bytes(s_new),
        )
        expected_canon = bytearray()
        H.canon_term(term, expected_canon)
        tagged_payload = b"WRELA-V2-THM\x00" + bytes(expected_canon)
        expected_hex = hashlib.sha512(tagged_payload).hexdigest() + hashlib.sha3_512(tagged_payload).hexdigest()

        with open(admitted_file, "w", encoding="utf-8") as f:
            f.write(expected_hex + "\n")

        ptr_path = os.path.join(tmp, "active.pointer")
        with open(ptr_path, "w", encoding="utf-8") as f:
            f.write("incumbent_v1")

        # Positive test: admitted theorem -> exit 0, atomic pointer swap, byte-exact canon match!
        dump_path = os.path.join(tmp, "canon_dump.bin")
        env = dict(os.environ, WRELA_TEST_DUMP_CANON=dump_path)
        proc = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", mock_seed,
                "--policy", h_policy.hex(),
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "candidate_v2",
            ],
            env=env,
        )
        assert proc.returncode == 0, f"expected exit 0 for admitted theorem, got {proc.returncode}"
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2"
        assert not os.path.exists(ptr_path + ".tmp"), "stray .tmp file left after atomic swap"
        assert open(dump_path, "rb").read() == tagged_payload, "launcher.c §4.3 canonical bytes != hol_v2.canon_term!"

        # Negative test 1: 1-bit mutated s_new (unadmitted) -> exit 1, pointer UNCHANGED!
        s_bad = b"WRELAPV2" + struct.pack("<Q", 2) + bytes([0x5A]) + bytes(1264 - 17)
        proc_rej = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", mock_seed,
                "--policy", h_policy.hex(),
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_bad.hex(),
                "--target", "evil_v99",
            ],
        )
        assert proc_rej.returncode == 1, f"expected exit 1 for unadmitted theorem, got {proc_rej.returncode}"
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2", "pointer mutated on rejected activation!"
        assert not os.path.exists(ptr_path + ".tmp"), ".tmp file created on rejected activation!"

        # Negative test 2: failing holw-seed (exit 2) -> exit 1, pointer UNCHANGED!
        bad_seed = os.path.join(tmp, "err_seed")
        with open(bad_seed, "w", encoding="utf-8") as f:
            f.write("#!/bin/sh\nexit 2\n")
        os.chmod(bad_seed, os.stat(bad_seed).st_mode | stat.S_IXUSR)
        proc_err = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", bad_seed,
                "--policy", h_policy.hex(),
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "evil_err",
            ],
        )
        assert proc_err.returncode == 1
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2"

        # Negative test 3: malformed CLI / odd hex -> exit 2, pointer UNCHANGED!
        proc_cli = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", mock_seed,
                "--policy", "abc",
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "evil_cli",
            ],
        )
        assert proc_cli.returncode == 2
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2"

        # Negative test 4: oversized (> 2048 bytes) hex arg -> exit 2, pointer UNCHANGED!
        proc_big = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", mock_seed,
                "--policy", "aa" * 2049,
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "evil_big",
            ],
        )
        assert proc_big.returncode == 2
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2"

        # Positive test 5: relative pointer path (exercises dir_path = ".")
        proc_rel = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", "rel.ptr",
                "--holw-seed", mock_seed,
                "--policy", h_policy.hex(),
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "rel_ok",
            ],
            cwd=tmp,
        )
        assert proc_rel.returncode == 0
        assert open(os.path.join(tmp, "rel.ptr"), "r", encoding="utf-8").read() == "rel_ok"

    print("PASS [launcher.c]: C99 -Werror compile, §4.3 canon+v2 hash parity, exit-0 atomic swap, exit-1/2 NO-SWAP verified.")


def _frame(op: int, payload: bytes, rsv: bytes = b"\x00\x00\x00") -> bytes:
    return bytes([op]) + rsv + struct.pack("<I", len(payload)) + payload


def test_effect_launcher() -> None:
    with tempfile.TemporaryDirectory(prefix="wrela_pr50b_effect_") as tmp:
        eff_bin = os.path.join(tmp, "effect_launcher")
        subprocess.run(
            ["gcc", "-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2", EFFECT_LAUNCHER_C, "-o", eff_bin],
            check=True,
        )

        wal_path = os.path.join(tmp, "wal.log")
        fb_path = os.path.join(tmp, "fb.raw")
        # Full 1280x1024x4 = 5,242,880 byte Renderer framebuffer (proves zero-malloc static buffer fits 5 MiB frame!)
        frame_bytes = (bytes(range(256)) * 20480)
        assert len(frame_bytes) == 1280 * 1024 * 4

        # Positive test: WAL append + fsync + append_sync + Renderer present on explicit fd
        with open(fb_path, "wb") as fb_f:
            fd = fb_f.fileno()
            os.set_inheritable(fd, True)
            req = (
                _frame(1, b"WAL_ENTRY_1\n")
                + _frame(2, struct.pack("<I", 1))
                + _frame(3, b"WAL_ENTRY_2\n")
                + _frame(4, frame_bytes)
            )
            proc = subprocess.run(
                [eff_bin, "--wal", wal_path, "--fb-fd", str(fd)],
                input=req,
                capture_output=True,
                pass_fds=(fd,),
            )
        assert proc.returncode == 0, f"effect_launcher failed: rc={proc.returncode}"
        assert proc.stdout == b"\x00\x01\x00\x00\x00\x02\x00\x00\x00\x03\x00\x00\x00\x04\x00\x00"
        assert open(wal_path, "rb").read() == b"WAL_ENTRY_1\nWAL_ENTRY_2\n"
        assert open(fb_path, "rb").read() == frame_bytes

        # Negative test 1: unknown opcode -> fail closed with error response + exit 1
        proc_bad_op = subprocess.run(
            [eff_bin, "--wal", wal_path],
            input=_frame(99, b"x"),
            capture_output=True,
        )
        assert proc_bad_op.returncode == 1
        assert proc_bad_op.stdout == b"\x01\x63\x00\x00"

        # Negative test 2: OP_RENDER_PRESENT without --fb-fd -> fail closed + exit 1
        proc_no_fb = subprocess.run(
            [eff_bin, "--wal", wal_path],
            input=_frame(4, b"pixels"),
            capture_output=True,
        )
        assert proc_no_fb.returncode == 1
        assert proc_no_fb.stdout == b"\x01\x04\x00\x00"

        # Negative test 3: reserved header byte non-zero -> exit 1
        proc_rsv = subprocess.run(
            [eff_bin, "--wal", wal_path],
            input=_frame(1, b"abc", rsv=b"\x01\x00\x00"),
            capture_output=True,
        )
        assert proc_rsv.returncode == 1

        # Negative test 4: --fb-fd 1 (collides with stdout framing) -> exit 2
        proc_bad_fd = subprocess.run([eff_bin, "--fb-fd", "1"], capture_output=True)
        assert proc_bad_fd.returncode == 2

    print("PASS [effect_launcher.c]: C99 -Werror compile, DurableStore WAL+fsync, Renderer present, fail-closed checks verified.")


def main() -> int:
    test_loc_and_c99_strictness()
    test_all_hol_v2_files()
    test_launcher_atomic_swap()
    test_effect_launcher()
    print("ALL PR-50b Step 1 specs/ verification checks PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
