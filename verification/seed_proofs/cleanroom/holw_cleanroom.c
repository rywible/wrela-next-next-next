/*
 * Independent Clean-Room Layer-0 HOL-W + ChkISA Verifier (Stage 4 PR-52)
 *
 * Implemented strictly from m2_locked_abi_spec.md (§1–§4, §5.3, §5.5, §5.8)
 * with zero code shared with core/seed/.
 *
 * Architecture:
 *   - Heap-allocated growable tables with LIFO hash chains and atomic rollback
 *   - Standalone FIPS 180-4 SHA-512 & FIPS 202 SHA3-512 (explicit RC table)
 *   - Standalone 23-opcode ChkISA VM with exact step order, traps, and RO guard
 *   - Explicit-stack traversals with exact deterministic (node, level) work meter
 *   - Standalone CLI: `replay --cas <dir>`, `has-thm --cas <dir> <256hex>`, `serve`
 */

#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Section 1: Locked ABI Constants & Error Codes
 * ========================================================================= */

enum {
    CR_OK                 =   0,
    CR_ERR_DECODE         =  -1,
    CR_ERR_LIMIT          =  -2,
    CR_ERR_UNKNOWN        =  -3,
    CR_ERR_DUPLICATE      =  -4,
    CR_ERR_TYPE           =  -5,
    CR_ERR_RULE           =  -6,
    CR_ERR_AXIOM          =  -7,
    CR_ERR_HASH_COLLISION =  -8,
    CR_ERR_PIN            =  -9,
    CR_ERR_SHAPE          = -10,
    CR_ERR_VACUOUS        = -11,
    CR_ERR_REJECT         = -12,
    CR_ERR_LEDGER         = -13
};

#define CR_NONE_IDX          0xFFFFFFFFu

/* Built-in external IDs (dense idx == ext_id) */
#define CR_TY_BOOL           0u
#define CR_TY_FUN            1u
#define CR_TY_IND            2u
#define CR_CONST_EQ          0u
#define CR_CONST_CHOICE      1u

/* Axiom bits */
#define CR_AX_ETA            (1u << 0)
#define CR_AX_CHOICE         (1u << 1)
#define CR_AX_INFINITY       (1u << 2)
#define CR_ALLOWED_AXIOMS    0x07u

/* Node / wire tags */
#define CR_TAG_TY_VAR        0x00u
#define CR_TAG_TY_APP        0x01u
#define CR_TAG_TM_BVAR       0x10u
#define CR_TAG_TM_FVAR       0x11u
#define CR_TAG_TM_CONST      0x12u
#define CR_TAG_TM_APP        0x13u
#define CR_TAG_TM_ABS        0x14u

/* Spec limits */
#define CR_MAX_AST_DEPTH     1024u
#define CR_MAX_TY_ARITY      64u
#define CR_MAX_TC_STEPS      262144u
#define CR_MAX_SUBST_LEN     65536u
#define CR_MAX_CANON_BYTES   4194304u
#define CR_MAX_PROOF_OPS     262144u
#define CR_MAX_RECORDS       4194304u
#define CR_MAX_BLOB_BYTES    16777216u
#define CR_MAX_CHK_INSTRS    65536u
#define CR_MAX_CHK_REFS      256u
#define CR_MAX_DEFGRAPH      65536u
#define CR_VM_MEM_BYTES      8388608u
#define CR_MAX_CHK_ENV       4194304u
#define CR_MAX_CHK_FUEL      ((uint64_t)1u << 32)
#define CR_MAX_STACK         (4u * CR_MAX_AST_DEPTH)
#define CR_MEMO_SLOTS        (1u << 20)
#define CR_LEDGER_REC_BYTES  272u

/* Spec table caps (enforced so DoS matches core/seed) */
#define CR_CAP_TYPES         (1u << 20)
#define CR_CAP_TY_ARGS       (1u << 21)
#define CR_CAP_TERMS         (1u << 22)
#define CR_CAP_CTORS         (1u << 14)
#define CR_CAP_CONSTS        (1u << 17)
#define CR_CAP_THMS          (1u << 18)
#define CR_CAP_CHECKERS      4096u
#define CR_CAP_CHK_CODE      (1u << 24)
#define CR_CAP_HYP_POOL      (1u << 20)

/* Ledger entry kinds */
#define CR_KIND_HOLB         1u
#define CR_KIND_REG          2u
#define CR_KIND_CHK          3u

/* VM statuses & traps */
enum {
    CR_VM_REJECT   = 0u,
    CR_VM_ACCEPT   = 1u,
    CR_VM_FALLBACK = 2u,
    CR_VM_TRAP     = 3u,
    CR_VM_OOF      = 4u
};

enum {
    CR_TRAP_NONE      = 0u,
    CR_TRAP_PC        = 1u,
    CR_TRAP_BAD_OP    = 2u,
    CR_TRAP_BAD_FIELD = 3u,
    CR_TRAP_MEM_OOB   = 4u,
    CR_TRAP_RO_WRITE  = 5u,
    CR_TRAP_DIV_ZERO  = 6u
};

/* ChkISA opcodes 0..22 */
enum {
    CR_OP_CONST   = 0u,
    CR_OP_MOV     = 1u,
    CR_OP_ADD     = 2u,
    CR_OP_SUB     = 3u,
    CR_OP_MUL     = 4u,
    CR_OP_DIVU    = 5u,
    CR_OP_MODU    = 6u,
    CR_OP_AND     = 7u,
    CR_OP_OR      = 8u,
    CR_OP_XOR     = 9u,
    CR_OP_SHL     = 10u,
    CR_OP_SHRU    = 11u,
    CR_OP_EQ      = 12u,
    CR_OP_LTU     = 13u,
    CR_OP_LOAD8   = 14u,
    CR_OP_LOAD32  = 15u,
    CR_OP_LOAD64  = 16u,
    CR_OP_STORE8  = 17u,
    CR_OP_STORE32 = 18u,
    CR_OP_STORE64 = 19u,
    CR_OP_JZ      = 20u,
    CR_OP_JMP     = 21u,
    CR_OP_HALT    = 22u
};

/* Pinned reflection root external IDs (§3.5) */
#define CR_C_PROV_HOLW       0x30100000u
#define CR_C_VM_RUN_SPEC     0x30110000u
#define CR_C_PACK_ENV        0x30110001u
#define CR_C_VM_ACCEPT       0x30110002u
#define CR_C_BYTES_LEN       0x30110003u
#define CR_C_N128            0x30110004u
#define CR_C_PROG_LEAF       0x30110011u
#define CR_C_PROG_NODE       0x30110012u
#define CR_C_W32             0x30110013u
#define CR_C_NIB_BASE        0x30110020u

static const uint32_t CR_REFLECT_ROOTS[25] = {
    CR_C_PROV_HOLW,
    CR_C_VM_RUN_SPEC,
    CR_C_PACK_ENV,
    CR_C_VM_ACCEPT,
    CR_C_BYTES_LEN,
    CR_C_N128,
    CR_C_PROG_LEAF,
    CR_C_PROG_NODE,
    CR_C_W32,
    CR_C_NIB_BASE + 0u,  CR_C_NIB_BASE + 1u,  CR_C_NIB_BASE + 2u,  CR_C_NIB_BASE + 3u,
    CR_C_NIB_BASE + 4u,  CR_C_NIB_BASE + 5u,  CR_C_NIB_BASE + 6u,  CR_C_NIB_BASE + 7u,
    CR_C_NIB_BASE + 8u,  CR_C_NIB_BASE + 9u,  CR_C_NIB_BASE + 10u, CR_C_NIB_BASE + 11u,
    CR_C_NIB_BASE + 12u, CR_C_NIB_BASE + 13u, CR_C_NIB_BASE + 14u, CR_C_NIB_BASE + 15u
};

/* Exact pinned PIN_REFLECT_DEFGRAPH digest (128 bytes = 256 lowercase hex) */
static const char CR_PIN_REFLECT_DEFGRAPH_HEX[257] =
    "bfa9500921f9f157678e02b0ced162ef45826bba9d04215a465221efeee3e65f"
    "8884d7dd74d7405fcdf0df778c5a0bfa2a7a2a0ad3430b8ac7c40380e11e2264"
    "d4884a1e89e357f4235ca7364197a1ca18e180f4fca63d27cf9996e39bdff351"
    "8a7a5aaa45ba85c83d17bcc956fcf15156e7fe53ee21a25f0037e3488a76d1a3";

typedef struct {
    uint8_t b[128];
} CrDigest;

typedef struct {
    uint32_t status;
    uint32_t trap;
    uint32_t pc;
    uint32_t pad;
    uint64_t fuel_used;
} CrVmOut;

#ifdef HOLW_CLEANROOM_TEST_HOOKS
static int g_cr_test_weak_hash = 0;
static int g_cr_test_override_pin = 0;
static CrDigest g_cr_test_pin_override;
#endif

/* =========================================================================
 * Section 2: Endianness & Hex Utilities
 * ========================================================================= */

static uint16_t rd_le16(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static uint32_t rd_le32(const uint8_t *p) {
    return (uint32_t)p[0] |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static uint64_t rd_le64(const uint8_t *p) {
    return (uint64_t)rd_le32(p) | ((uint64_t)rd_le32(p + 4) << 32);
}

static void wr_le16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
}

static void wr_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static void wr_le64(uint8_t *p, uint64_t v) {
    wr_le32(p, (uint32_t)(v & 0xFFFFFFFFu));
    wr_le32(p + 4, (uint32_t)(v >> 32));
}

static void bytes_to_hex(const uint8_t *src, size_t n, char *dst) {
    static const char lut[16] = "0123456789abcdef";
    size_t i;
    for (i = 0; i < n; i++) {
        dst[2 * i]     = lut[(src[i] >> 4) & 0xFu];
        dst[2 * i + 1] = lut[src[i] & 0xFu];
    }
    dst[2 * n] = '\0';
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int hex_to_bytes(const char *hex, uint8_t *out, size_t n_bytes) {
    size_t i;
    if (strlen(hex) != n_bytes * 2u) return -1;
    for (i = 0; i < n_bytes; i++) {
        int hi = hex_nibble(hex[2 * i]);
        int lo = hex_nibble(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) return -1;
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return 0;
}

/* =========================================================================
 * Section 3: Independent FIPS 180-4 SHA-512 & FIPS 202 SHA3-512
 * ========================================================================= */

static uint64_t rotr64(uint64_t x, unsigned n) {
    return (x >> n) | (x << (64u - n));
}

static uint64_t rotl64(uint64_t x, unsigned n) {
    return (x << n) | (x >> (64u - n));
}

/* --- SHA-512 (FIPS 180-4) --- */

typedef struct {
    uint64_t h[8];
    uint64_t nbytes;
    uint8_t  buf[128];
    uint32_t pos;
} CrSha512;

static const uint64_t CR_SHA512_IV[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
    0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint64_t CR_SHA512_K[80] = {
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

static uint64_t rd_be64(const uint8_t *p) {
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) |
           ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) |
           ((uint64_t)p[6] << 8)  |  (uint64_t)p[7];
}

static void wr_be64(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v >> 56); p[1] = (uint8_t)(v >> 48);
    p[2] = (uint8_t)(v >> 40); p[3] = (uint8_t)(v >> 32);
    p[4] = (uint8_t)(v >> 24); p[5] = (uint8_t)(v >> 16);
    p[6] = (uint8_t)(v >> 8);  p[7] = (uint8_t)(v);
}

static void cr_sha512_compress(uint64_t h[8], const uint8_t blk[128]) {
    uint64_t w[80];
    uint64_t a, b, c, d, e, f, g, hh;
    unsigned i;
    for (i = 0; i < 16u; i++) {
        w[i] = rd_be64(blk + 8u * i);
    }
    for (i = 16u; i < 80u; i++) {
        uint64_t s0 = rotr64(w[i - 15u], 1u) ^ rotr64(w[i - 15u], 8u) ^ (w[i - 15u] >> 7u);
        uint64_t s1 = rotr64(w[i - 2u], 19u) ^ rotr64(w[i - 2u], 61u) ^ (w[i - 2u] >> 6u);
        w[i] = w[i - 16u] + s0 + w[i - 7u] + s1;
    }
    a = h[0]; b = h[1]; c = h[2]; d = h[3];
    e = h[4]; f = h[5]; g = h[6]; hh = h[7];
    for (i = 0; i < 80u; i++) {
        uint64_t S1  = rotr64(e, 14u) ^ rotr64(e, 18u) ^ rotr64(e, 41u);
        uint64_t ch  = (e & f) ^ ((~e) & g);
        uint64_t t1  = hh + S1 + ch + CR_SHA512_K[i] + w[i];
        uint64_t S0  = rotr64(a, 28u) ^ rotr64(a, 34u) ^ rotr64(a, 39u);
        uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t t2  = S0 + maj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

static void cr_sha512_init(CrSha512 *ctx) {
    memcpy(ctx->h, CR_SHA512_IV, sizeof(ctx->h));
    ctx->nbytes = 0;
    ctx->pos = 0;
}

static void cr_sha512_update(CrSha512 *ctx, const uint8_t *data, size_t len) {
    size_t off = 0;
    ctx->nbytes += (uint64_t)len;
    if (ctx->pos > 0u) {
        size_t take = 128u - ctx->pos;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->pos, data, take);
        ctx->pos += (uint32_t)take;
        off += take;
        if (ctx->pos == 128u) {
            cr_sha512_compress(ctx->h, ctx->buf);
            ctx->pos = 0u;
        }
    }
    while (off + 128u <= len) {
        cr_sha512_compress(ctx->h, data + off);
        off += 128u;
    }
    if (off < len) {
        size_t rem = len - off;
        memcpy(ctx->buf, data + off, rem);
        ctx->pos = (uint32_t)rem;
    }
}

static void cr_sha512_final(CrSha512 *ctx, uint8_t out[64]) {
    uint64_t hi = ctx->nbytes >> 61;
    uint64_t lo = ctx->nbytes << 3;
    unsigned i;
    ctx->buf[ctx->pos++] = 0x80u;
    if (ctx->pos > 112u) {
        memset(ctx->buf + ctx->pos, 0, 128u - ctx->pos);
        cr_sha512_compress(ctx->h, ctx->buf);
        ctx->pos = 0u;
    }
    memset(ctx->buf + ctx->pos, 0, 112u - ctx->pos);
    wr_be64(ctx->buf + 112u, hi);
    wr_be64(ctx->buf + 120u, lo);
    cr_sha512_compress(ctx->h, ctx->buf);
    for (i = 0; i < 8u; i++) {
        wr_be64(out + 8u * i, ctx->h[i]);
    }
}

/* --- SHA3-512 (FIPS 202, explicit round-constant table) --- */

typedef struct {
    uint64_t a[25];
    uint32_t pos;
} CrSha3_512;

static const uint64_t CR_KECCAK_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};

static void cr_keccak_f1600(uint64_t a[25]) {
    unsigned r, x, y, t;
    for (r = 0; r < 24u; r++) {
        uint64_t c[5], d[5];
        for (x = 0; x < 5u; x++) {
            c[x] = a[x] ^ a[x + 5u] ^ a[x + 10u] ^ a[x + 15u] ^ a[x + 20u];
        }
        for (x = 0; x < 5u; x++) {
            d[x] = c[(x + 4u) % 5u] ^ rotl64(c[(x + 1u) % 5u], 1u);
        }
        for (y = 0; y < 5u; y++) {
            for (x = 0; x < 5u; x++) {
                a[x + 5u * y] ^= d[x];
            }
        }
        {
            unsigned px = 1u, py = 0u;
            uint64_t cur = a[1];
            for (t = 0; t < 24u; t++) {
                unsigned nx = py;
                unsigned ny = (2u * px + 3u * py) % 5u;
                unsigned rot = ((t + 1u) * (t + 2u) / 2u) % 64u;
                uint64_t tmp = a[nx + 5u * ny];
                a[nx + 5u * ny] = (rot == 0u) ? cur : rotl64(cur, rot);
                cur = tmp;
                px = nx;
                py = ny;
            }
        }
        for (y = 0; y < 5u; y++) {
            uint64_t row[5];
            for (x = 0; x < 5u; x++) row[x] = a[x + 5u * y];
            for (x = 0; x < 5u; x++) {
                a[x + 5u * y] = row[x] ^ ((~row[(x + 1u) % 5u]) & row[(x + 2u) % 5u]);
            }
        }
        a[0] ^= CR_KECCAK_RC[r];
    }
}

static void cr_sha3_512_init(CrSha3_512 *ctx) {
    memset(ctx->a, 0, sizeof(ctx->a));
    ctx->pos = 0u;
}

static void cr_sha3_512_update(CrSha3_512 *ctx, const uint8_t *data, size_t len) {
    size_t i;
    for (i = 0; i < len; i++) {
        uint32_t lane = ctx->pos >> 3;
        uint32_t shift = (ctx->pos & 7u) << 3;
        ctx->a[lane] ^= ((uint64_t)data[i]) << shift;
        ctx->pos++;
        if (ctx->pos == 72u) {
            cr_keccak_f1600(ctx->a);
            ctx->pos = 0u;
        }
    }
}

static void cr_sha3_512_final(CrSha3_512 *ctx, uint8_t out[64]) {
    unsigned i;
    ctx->a[ctx->pos >> 3] ^= ((uint64_t)0x06u) << ((ctx->pos & 7u) << 3);
    ctx->a[71u >> 3] ^= ((uint64_t)0x80u) << ((71u & 7u) << 3);
    cr_keccak_f1600(ctx->a);
    for (i = 0; i < 8u; i++) {
        wr_le64(out + 8u * i, ctx->a[i]);
    }
}

/* --- Combined v2:sha512+sha3_512 --- */

typedef struct {
    CrSha512   s512;
    CrSha3_512 s3;
} CrHashV2;

static void cr_hv2_init(CrHashV2 *h, const char *tag, size_t tag_len) {
    cr_sha512_init(&h->s512);
    cr_sha3_512_init(&h->s3);
    if (tag && tag_len > 0u) {
        cr_sha512_update(&h->s512, (const uint8_t *)tag, tag_len);
        cr_sha3_512_update(&h->s3, (const uint8_t *)tag, tag_len);
    }
}

static void cr_hv2_update(CrHashV2 *h, const uint8_t *data, size_t len) {
    if (len == 0u) return;
    cr_sha512_update(&h->s512, data, len);
    cr_sha3_512_update(&h->s3, data, len);
}

static void cr_hv2_final(CrHashV2 *h, CrDigest *out) {
    cr_sha512_final(&h->s512, out->b);
    cr_sha3_512_final(&h->s3, out->b + 64u);
#ifdef HOLW_CLEANROOM_TEST_HOOKS
    if (g_cr_test_weak_hash) {
        /* Force deterministic 1-byte/constant digest collision when testing guards */
        if (g_cr_test_weak_hash == 2) {
            memset(out->b, 0x42, 128u);
        } else {
            memset(out->b + 1u, 0, 127u);
        }
    }
#endif
}

static void cr_hv2_oneshot(const char *tag, size_t tag_len,
                           const uint8_t *data, size_t len, CrDigest *out) {
    CrHashV2 h;
    cr_hv2_init(&h, tag, tag_len);
    cr_hv2_update(&h, data, len);
    cr_hv2_final(&h, out);
}

static const char *cr_kind_tag(uint8_t kind, size_t *out_len) {
    switch (kind) {
    case CR_KIND_HOLB: *out_len = 14u; return "WRELA-V2-HOLB\0";
    case CR_KIND_REG:  *out_len = 13u; return "WRELA-V2-REG\0";
    case CR_KIND_CHK:  *out_len = 13u; return "WRELA-V2-CHK\0";
    default:           *out_len = 0u;  return NULL;
    }
}

/* =========================================================================
 * Section 4: Independent ChkISA 23-Opcode VM (§2.1–§2.4)
 * ========================================================================= */

static uint32_t cr_vm_run(const uint8_t *code, uint32_t n_instrs,
                          uint8_t *mem, uint32_t ro_end,
                          uint64_t fuel, uint32_t *mem_hi, CrVmOut *out) {
    uint64_t regs[16];
    uint32_t pc = 0u;
    uint64_t fuel_left = fuel;
    uint64_t fuel_used = 0u;
    uint32_t hi = *mem_hi;
    uint32_t status = CR_VM_TRAP;
    uint32_t trap = CR_TRAP_NONE;

    memset(regs, 0, sizeof(regs));

    for (;;) {
        uint8_t op, dst, a, b;
        uint16_t imm16;

        /* 1. Fuel check */
        if (fuel_left == 0u) {
            status = CR_VM_OOF;
            trap = CR_TRAP_NONE;
            break;
        }
        /* 2. PC bounds */
        if (pc >= n_instrs) {
            status = CR_VM_TRAP;
            trap = CR_TRAP_PC;
            break;
        }
        /* 3. Consume 1 fuel */
        fuel_left -= 1u;
        fuel_used += 1u;

        /* 4. Fetch bytes individually */
        op  = code[4u * pc + 0u];
        dst = code[4u * pc + 1u];
        a   = code[4u * pc + 2u];
        b   = code[4u * pc + 3u];
        imm16 = (uint16_t)((uint16_t)a | ((uint16_t)b << 8));

        if (op >= 23u) {
            status = CR_VM_TRAP;
            trap = CR_TRAP_BAD_OP;
            break;
        }

        /* 5-8. Field checks, memory bounds, div-by-zero, execute */
        if (op == CR_OP_CONST) {
            if ((dst & 0x80u) != 0u) {
                status = CR_VM_TRAP; trap = CR_TRAP_BAD_FIELD; break;
            }
            {
                uint32_t reg  = dst & 15u;
                uint32_t lane = (dst >> 4) & 3u;
                uint32_t keep = (dst >> 6) & 1u;
                uint64_t v    = ((uint64_t)imm16) << (16u * lane);
                if (keep == 0u) {
                    regs[reg] = v;
                } else {
                    regs[reg] = (regs[reg] & ~(((uint64_t)0xFFFFu) << (16u * lane))) | v;
                }
            }
            pc += 1u;
        } else if (op == CR_OP_MOV) {
            if (dst >= 16u || a >= 16u || b != 0u) {
                status = CR_VM_TRAP; trap = CR_TRAP_BAD_FIELD; break;
            }
            regs[dst] = regs[a];
            pc += 1u;
        } else if (op >= CR_OP_ADD && op <= CR_OP_LTU) {
            if (dst >= 16u || a >= 16u || b >= 16u) {
                status = CR_VM_TRAP; trap = CR_TRAP_BAD_FIELD; break;
            }
            if ((op == CR_OP_DIVU || op == CR_OP_MODU) && regs[b] == 0u) {
                status = CR_VM_TRAP; trap = CR_TRAP_DIV_ZERO; break;
            }
            switch (op) {
            case CR_OP_ADD:  regs[dst] = regs[a] + regs[b]; break;
            case CR_OP_SUB:  regs[dst] = regs[a] - regs[b]; break;
            case CR_OP_MUL:  regs[dst] = regs[a] * regs[b]; break;
            case CR_OP_DIVU: regs[dst] = regs[a] / regs[b]; break;
            case CR_OP_MODU: regs[dst] = regs[a] % regs[b]; break;
            case CR_OP_AND:  regs[dst] = regs[a] & regs[b]; break;
            case CR_OP_OR:   regs[dst] = regs[a] | regs[b]; break;
            case CR_OP_XOR:  regs[dst] = regs[a] ^ regs[b]; break;
            case CR_OP_SHL:  regs[dst] = regs[a] << (regs[b] & 63u); break;
            case CR_OP_SHRU: regs[dst] = regs[a] >> (regs[b] & 63u); break;
            case CR_OP_EQ:   regs[dst] = (regs[a] == regs[b]) ? 1u : 0u; break;
            case CR_OP_LTU:  regs[dst] = (regs[a] < regs[b]) ? 1u : 0u; break;
            default: break;
            }
            pc += 1u;
        } else if (op >= CR_OP_LOAD8 && op <= CR_OP_STORE64) {
            uint32_t w, ea;
            int is_store;
            if (dst >= 16u || a >= 16u) {
                status = CR_VM_TRAP; trap = CR_TRAP_BAD_FIELD; break;
            }
            is_store = (op >= CR_OP_STORE8);
            if (op == CR_OP_LOAD8 || op == CR_OP_STORE8) w = 1u;
            else if (op == CR_OP_LOAD32 || op == CR_OP_STORE32) w = 4u;
            else w = 8u;

            if (regs[a] > (uint64_t)(CR_VM_MEM_BYTES - w - (uint32_t)b)) {
                status = CR_VM_TRAP; trap = CR_TRAP_MEM_OOB; break;
            }
            ea = (uint32_t)regs[a] + (uint32_t)b;
            if (is_store && ea < ro_end) {
                status = CR_VM_TRAP; trap = CR_TRAP_RO_WRITE; break;
            }
            if (!is_store) {
                if (w == 1u) regs[dst] = (uint64_t)mem[ea];
                else if (w == 4u) regs[dst] = (uint64_t)rd_le32(mem + ea);
                else regs[dst] = rd_le64(mem + ea);
            } else {
                if (w == 1u) mem[ea] = (uint8_t)(regs[dst] & 0xFFu);
                else if (w == 4u) wr_le32(mem + ea, (uint32_t)(regs[dst] & 0xFFFFFFFFu));
                else wr_le64(mem + ea, regs[dst]);
                if (ea + w > hi) hi = ea + w;
            }
            pc += 1u;
        } else if (op == CR_OP_JZ) {
            if (dst >= 16u) {
                status = CR_VM_TRAP; trap = CR_TRAP_BAD_FIELD; break;
            }
            pc = (regs[dst] == 0u) ? (uint32_t)imm16 : (pc + 1u);
        } else if (op == CR_OP_JMP) {
            if (dst != 0u) {
                status = CR_VM_TRAP; trap = CR_TRAP_BAD_FIELD; break;
            }
            pc = (uint32_t)imm16;
        } else { /* CR_OP_HALT */
            if (a != 0u || b != 0u || dst > 2u) {
                status = CR_VM_TRAP; trap = CR_TRAP_BAD_FIELD; break;
            }
            status = (uint32_t)dst;
            trap = CR_TRAP_NONE;
            break;
        }
    }

    *mem_hi = hi;
    out->status = status;
    out->trap = trap;
    out->pc = pc;
    out->pad = 0u;
    out->fuel_used = fuel_used;
    return status;
}

/* =========================================================================
 * Section 5: Dynamic Heap-Allocated Kernel State & Undoable Hash Tables
 * ========================================================================= */

typedef struct {
    uint8_t  tag;
    uint16_t depth;
    uint32_t a;          /* VAR: var_id | APP: ctor dense idx */
    uint32_t off;
    uint32_t n;
    int32_t  max_tyvar;
} CrTypeNode;

typedef struct {
    uint8_t  tag;
    uint8_t  has_fvar;
    uint16_t depth;
    uint32_t a;          /* BVAR idx | FVAR id | CONST idx | APP fn | ABS dom */
    uint32_t b;          /* BVAR ty  | FVAR ty | CONST off | APP arg| ABS body */
    uint32_t n;          /* CONST arity, else 0 */
    uint32_t ty;         /* TypeId */
    uint32_t bvar_depth;
    int32_t  max_tyvar;
} CrTermNode;

typedef struct {
    uint32_t ext_id;
    uint16_t arity;
    uint8_t  kind;       /* 0 builtin, 1 defined */
    uint32_t abs_idx;
    uint32_t rep_idx;
    uint32_t rep_abs_thm;
    uint32_t abs_rep_thm;
} CrCtor;

typedef struct {
    uint32_t ext_id;
    uint16_t arity;
    uint8_t  kind;       /* 0 builtin, 1 def, 2 abs, 3 rep */
    uint32_t ty;
    uint32_t rhs;
    uint32_t owner;
} CrConst;

typedef struct {
    CrDigest digest;
    uint32_t concl;
    uint32_t axioms;
} CrThm;

typedef struct {
    CrDigest hash;
    uint32_t code_off;
    uint32_t n_instrs;
    uint32_t sound_thm;
} CrChecker;

typedef struct {
    uint32_t hyp_off;
    uint32_t hyp_len;
    uint32_t concl;
    uint32_t axioms;
} CrStep;

typedef struct {
    uint32_t epoch;
    uint32_t node;
    uint32_t level;
    uint32_t val;
} CrMemoSlot;

typedef struct {
    CrMemoSlot *slots;
    uint32_t    cap;     /* power of 2 */
    uint32_t    used;
    uint32_t    epoch;
} CrMemo;

/* Growable intrusive LIFO hash table */
typedef struct {
    uint32_t *heads;     /* idx + 1, 0 = empty */
    uint32_t *next;      /* idx + 1 */
    uint32_t *hashes;    /* cached 32-bit hash per entry for fast resize/unlink */
    uint32_t  ht_cap;    /* power of 2 */
    uint32_t  entry_cap;
} CrHashIdx;

typedef struct {
    CrTypeNode *types;
    uint32_t    n_types, cap_types;
    CrHashIdx   ht_types;

    uint32_t   *ty_args;
    uint32_t    n_ty_args, cap_ty_args;

    CrTermNode *terms;
    uint32_t    n_terms, cap_terms;
    CrHashIdx   ht_terms;

    CrCtor     *ctors;
    uint32_t    n_ctors, cap_ctors;
    CrHashIdx   ht_ctors;

    CrConst    *consts;
    uint32_t    n_consts, cap_consts;
    CrHashIdx   ht_consts;

    CrThm      *thms;
    uint32_t    n_thms, cap_thms;
    CrHashIdx   ht_thms;

    CrChecker  *checkers;
    uint32_t    n_checkers, cap_checkers;
    CrHashIdx   ht_checkers;

    uint8_t    *chk_code;
    uint32_t    n_chk_code, cap_chk_code;

    /* Built-in cached IDs */
    uint32_t    ty_bool;
    uint32_t    ty_ind;

    /* Ledger chain */
    CrDigest    tip;
    uint64_t    n_entries;

    /* VM memory + dirty high-water + last_vm */
    uint8_t    *vm_mem;
    uint32_t    mem_hi;
    CrVmOut     last_vm;

    /* Independent deterministic (node, level) memo tables (never clobber nested walks) */
    CrMemo      memo_rw;
    CrMemo      memo_ty;
    CrMemo      memo_aux;

    /* Pinned defgraph digest */
    CrDigest    pin_defgraph;
} CrKernel;

typedef struct {
    uint32_t n_types;
    uint32_t n_ty_args;
    uint32_t n_terms;
    uint32_t n_ctors;
    uint32_t n_consts;
    uint32_t n_thms;
    uint32_t n_checkers;
    uint32_t n_chk_code;
} CrTxMark;

static uint32_t mix32(uint32_t x) {
    x ^= x >> 16;
    x *= 0x7feb352du;
    x ^= x >> 15;
    x *= 0x846ca68bu;
    x ^= x >> 16;
    return x;
}

static uint32_t mix_pair(uint32_t h, uint32_t v) {
    return mix32(h ^ (v + 0x9e3779b9u + (h << 6) + (h >> 2)));
}

static int ht_init(CrHashIdx *ht, uint32_t init_ht_cap, uint32_t init_entry_cap) {
    ht->heads = (uint32_t *)calloc(init_ht_cap, sizeof(uint32_t));
    ht->next  = (uint32_t *)calloc(init_entry_cap, sizeof(uint32_t));
    ht->hashes = (uint32_t *)calloc(init_entry_cap, sizeof(uint32_t));
    if (!ht->heads || !ht->next || !ht->hashes) return CR_ERR_LIMIT;
    ht->ht_cap = init_ht_cap;
    ht->entry_cap = init_entry_cap;
    return CR_OK;
}

static void ht_free(CrHashIdx *ht) {
    free(ht->heads);
    free(ht->next);
    free(ht->hashes);
    memset(ht, 0, sizeof(*ht));
}

static int ht_ensure_entry(CrHashIdx *ht, uint32_t cur_n, uint32_t new_cap) {
    if (new_cap > ht->entry_cap) {
        uint32_t *nn = (uint32_t *)realloc(ht->next, (size_t)new_cap * sizeof(uint32_t));
        uint32_t *nh;
        if (!nn) return CR_ERR_LIMIT;
        ht->next = nn;
        nh = (uint32_t *)realloc(ht->hashes, (size_t)new_cap * sizeof(uint32_t));
        if (!nh) return CR_ERR_LIMIT;
        ht->hashes = nh;
        ht->entry_cap = new_cap;
    }
    if (cur_n * 2u >= ht->ht_cap) {
        uint32_t next_ht = ht->ht_cap * 2u;
        uint32_t *nheads = (uint32_t *)calloc(next_ht, sizeof(uint32_t));
        uint32_t i, mask;
        if (!nheads) return CR_ERR_LIMIT;
        mask = next_ht - 1u;
        /* Reinsert in strictly ascending order to preserve LIFO rollback invariant */
        for (i = 0; i < cur_n; i++) {
            uint32_t b = ht->hashes[i] & mask;
            ht->next[i] = nheads[b];
            nheads[b] = i + 1u;
        }
        free(ht->heads);
        ht->heads = nheads;
        ht->ht_cap = next_ht;
    }
    return CR_OK;
}

static void ht_insert(CrHashIdx *ht, uint32_t idx, uint32_t h) {
    uint32_t b = h & (ht->ht_cap - 1u);
    ht->hashes[idx] = h;
    ht->next[idx] = ht->heads[b];
    ht->heads[b] = idx + 1u;
}

static void ht_rollback(CrHashIdx *ht, uint32_t cur_n, uint32_t mark_n) {
    uint32_t mask = ht->ht_cap - 1u;
    uint32_t i = cur_n;
    while (i > mark_n) {
        i--;
        ht->heads[ht->hashes[i] & mask] = ht->next[i];
    }
}

static CrTxMark cr_tx_begin(const CrKernel *k) {
    CrTxMark m;
    m.n_types    = k->n_types;
    m.n_ty_args  = k->n_ty_args;
    m.n_terms    = k->n_terms;
    m.n_ctors    = k->n_ctors;
    m.n_consts   = k->n_consts;
    m.n_thms     = k->n_thms;
    m.n_checkers = k->n_checkers;
    m.n_chk_code = k->n_chk_code;
    return m;
}

static void cr_tx_rollback(CrKernel *k, const CrTxMark *m) {
    ht_rollback(&k->ht_types,    k->n_types,    m->n_types);
    ht_rollback(&k->ht_terms,    k->n_terms,    m->n_terms);
    ht_rollback(&k->ht_ctors,    k->n_ctors,    m->n_ctors);
    ht_rollback(&k->ht_consts,   k->n_consts,   m->n_consts);
    ht_rollback(&k->ht_thms,     k->n_thms,     m->n_thms);
    ht_rollback(&k->ht_checkers, k->n_checkers, m->n_checkers);
    k->n_types    = m->n_types;
    k->n_ty_args  = m->n_ty_args;
    k->n_terms    = m->n_terms;
    k->n_ctors    = m->n_ctors;
    k->n_consts   = m->n_consts;
    k->n_thms     = m->n_thms;
    k->n_checkers = m->n_checkers;
    k->n_chk_code = m->n_chk_code;
}

/* --- Lookup & Insert Helpers --- */

static uint32_t cr_find_ctor(const CrKernel *k, uint32_t ext_id) {
    uint32_t h = mix32(ext_id);
    uint32_t cur = k->ht_ctors.heads[h & (k->ht_ctors.ht_cap - 1u)];
    while (cur != 0u) {
        uint32_t idx = cur - 1u;
        if (k->ctors[idx].ext_id == ext_id) return idx;
        cur = k->ht_ctors.next[idx];
    }
    return CR_NONE_IDX;
}

static uint32_t cr_find_const(const CrKernel *k, uint32_t ext_id) {
    uint32_t h = mix32(ext_id);
    uint32_t cur = k->ht_consts.heads[h & (k->ht_consts.ht_cap - 1u)];
    while (cur != 0u) {
        uint32_t idx = cur - 1u;
        if (k->consts[idx].ext_id == ext_id) return idx;
        cur = k->ht_consts.next[idx];
    }
    return CR_NONE_IDX;
}

static uint32_t digest_bucket_hash(const CrDigest *d) {
#ifdef HOLW_CLEANROOM_TEST_HOOKS
    if (g_cr_test_weak_hash) {
        return (uint32_t)d->b[0];
    }
#endif
    return mix32(rd_le32(d->b) ^ rd_le32(d->b + 64u));
}

static uint32_t cr_find_thm(const CrKernel *k, const CrDigest *d) {
    uint32_t h = digest_bucket_hash(d);
    uint32_t cur = k->ht_thms.heads[h & (k->ht_thms.ht_cap - 1u)];
    while (cur != 0u) {
        uint32_t idx = cur - 1u;
        if (memcmp(k->thms[idx].digest.b, d->b, 128u) == 0) return idx;
        cur = k->ht_thms.next[idx];
    }
    return CR_NONE_IDX;
}

static uint32_t cr_find_checker(const CrKernel *k, const CrDigest *d) {
    uint32_t h = digest_bucket_hash(d);
    uint32_t cur = k->ht_checkers.heads[h & (k->ht_checkers.ht_cap - 1u)];
    while (cur != 0u) {
        uint32_t idx = cur - 1u;
        if (memcmp(k->checkers[idx].hash.b, d->b, 128u) == 0) return idx;
        cur = k->ht_checkers.next[idx];
    }
    return CR_NONE_IDX;
}

static int cr_add_ctor(CrKernel *k, const CrCtor *c, uint32_t *out_idx) {
    if (k->n_ctors >= CR_CAP_CTORS) return CR_ERR_LIMIT;
    if (k->n_ctors == k->cap_ctors) {
        uint32_t nc = k->cap_ctors ? k->cap_ctors * 2u : 256u;
        CrCtor *p = (CrCtor *)realloc(k->ctors, (size_t)nc * sizeof(CrCtor));
        if (!p) return CR_ERR_LIMIT;
        k->ctors = p;
        k->cap_ctors = nc;
    }
    if (ht_ensure_entry(&k->ht_ctors, k->n_ctors, k->cap_ctors) != CR_OK) return CR_ERR_LIMIT;
    {
        uint32_t idx = k->n_ctors++;
        k->ctors[idx] = *c;
        ht_insert(&k->ht_ctors, idx, mix32(c->ext_id));
        *out_idx = idx;
    }
    return CR_OK;
}

static int cr_add_const(CrKernel *k, const CrConst *c, uint32_t *out_idx) {
    if (k->n_consts >= CR_CAP_CONSTS) return CR_ERR_LIMIT;
    if (k->n_consts == k->cap_consts) {
        uint32_t nc = k->cap_consts ? k->cap_consts * 2u : 512u;
        CrConst *p = (CrConst *)realloc(k->consts, (size_t)nc * sizeof(CrConst));
        if (!p) return CR_ERR_LIMIT;
        k->consts = p;
        k->cap_consts = nc;
    }
    if (ht_ensure_entry(&k->ht_consts, k->n_consts, k->cap_consts) != CR_OK) return CR_ERR_LIMIT;
    {
        uint32_t idx = k->n_consts++;
        k->consts[idx] = *c;
        ht_insert(&k->ht_consts, idx, mix32(c->ext_id));
        *out_idx = idx;
    }
    return CR_OK;
}

static int cr_alloc_ty_args(CrKernel *k, const uint32_t *args, uint32_t n, uint32_t *out_off) {
    if (n == 0u) {
        *out_off = 0u;
        return CR_OK;
    }
    if (k->n_ty_args + n > CR_CAP_TY_ARGS) return CR_ERR_LIMIT;
    if (k->n_ty_args + n > k->cap_ty_args) {
        uint32_t nc = k->cap_ty_args ? k->cap_ty_args * 2u : 1024u;
        while (nc < k->n_ty_args + n) nc *= 2u;
        {
            uint32_t *p = (uint32_t *)realloc(k->ty_args, (size_t)nc * sizeof(uint32_t));
            if (!p) return CR_ERR_LIMIT;
            k->ty_args = p;
            k->cap_ty_args = nc;
        }
    }
    *out_off = k->n_ty_args;
    memcpy(k->ty_args + k->n_ty_args, args, (size_t)n * sizeof(uint32_t));
    k->n_ty_args += n;
    return CR_OK;
}

/* =========================================================================
 * Section 6: Memo Table, Type Interning, Term Interning & Traversals (§1.5)
 * ========================================================================= */

static int cr_memo_init(CrMemo *m, uint32_t init_cap) {
    m->slots = (CrMemoSlot *)calloc(init_cap, sizeof(CrMemoSlot));
    if (!m->slots) return CR_ERR_LIMIT;
    m->cap = init_cap;
    m->used = 0u;
    m->epoch = 1u;
    return CR_OK;
}

static void cr_memo_free(CrMemo *m) {
    free(m->slots);
    memset(m, 0, sizeof(*m));
}

static void cr_memo_reset(CrMemo *m) {
    m->used = 0u;
    m->epoch++;
    if (m->epoch == 0u) {
        memset(m->slots, 0, (size_t)m->cap * sizeof(CrMemoSlot));
        m->epoch = 1u;
    }
}

static int cr_memo_get(const CrMemo *m, uint32_t node, uint32_t level, uint32_t *out_val) {
    uint32_t mask = m->cap - 1u;
    uint32_t idx = mix_pair(mix32(node), level) & mask;
    uint32_t ep = m->epoch;
    for (;;) {
        const CrMemoSlot *s = &m->slots[idx];
        if (s->epoch != ep) return 0;
        if (s->node == node && s->level == level) {
            *out_val = s->val;
            return 1;
        }
        idx = (idx + 1u) & mask;
    }
}

static int cr_memo_grow(CrMemo *m) {
    uint32_t new_cap = m->cap * 2u;
    CrMemoSlot *ns;
    uint32_t i, mask;
    if (new_cap > CR_MEMO_SLOTS) return CR_ERR_LIMIT;
    ns = (CrMemoSlot *)calloc(new_cap, sizeof(CrMemoSlot));
    if (!ns) return CR_ERR_LIMIT;
    mask = new_cap - 1u;
    for (i = 0; i < m->cap; i++) {
        if (m->slots[i].epoch == m->epoch) {
            uint32_t idx = mix_pair(mix32(m->slots[i].node), m->slots[i].level) & mask;
            while (ns[idx].epoch == m->epoch) idx = (idx + 1u) & mask;
            ns[idx] = m->slots[i];
        }
    }
    free(m->slots);
    m->slots = ns;
    m->cap = new_cap;
    return CR_OK;
}

static int cr_memo_put(CrMemo *m, uint32_t node, uint32_t level, uint32_t val) {
    uint32_t mask, idx, ep;
    if (m->used * 2u >= m->cap) {
        int rc = cr_memo_grow(m);
        if (rc != CR_OK) return rc;
    }
    mask = m->cap - 1u;
    idx = mix_pair(mix32(node), level) & mask;
    ep = m->epoch;
    for (;;) {
        CrMemoSlot *s = &m->slots[idx];
        if (s->epoch != ep) {
            s->epoch = ep;
            s->node  = node;
            s->level = level;
            s->val   = val;
            m->used++;
            return CR_OK;
        }
        if (s->node == node && s->level == level) {
            s->val = val;
            return CR_OK;
        }
        idx = (idx + 1u) & mask;
    }
}

static uint32_t hash_type(uint8_t tag, uint32_t a, const uint32_t *args, uint32_t n) {
    uint32_t h = mix_pair(mix32((uint32_t)tag), a);
    uint32_t i;
    h = mix_pair(h, n);
    for (i = 0; i < n; i++) h = mix_pair(h, args[i]);
    return h;
}

static int cr_intern_ty_var(CrKernel *k, uint16_t var_id, uint32_t *out) {
    uint32_t h = hash_type(CR_TAG_TY_VAR, (uint32_t)var_id, NULL, 0u);
    uint32_t cur = k->ht_types.heads[h & (k->ht_types.ht_cap - 1u)];
    while (cur != 0u) {
        uint32_t idx = cur - 1u;
        const CrTypeNode *tn = &k->types[idx];
        if (tn->tag == CR_TAG_TY_VAR && tn->a == (uint32_t)var_id) {
            *out = idx;
            return CR_OK;
        }
        cur = k->ht_types.next[idx];
    }
    if (k->n_types >= CR_CAP_TYPES) return CR_ERR_LIMIT;
    if (k->n_types == k->cap_types) {
        uint32_t nc = k->cap_types ? k->cap_types * 2u : 1024u;
        CrTypeNode *p = (CrTypeNode *)realloc(k->types, (size_t)nc * sizeof(CrTypeNode));
        if (!p) return CR_ERR_LIMIT;
        k->types = p;
        k->cap_types = nc;
    }
    if (ht_ensure_entry(&k->ht_types, k->n_types, k->cap_types) != CR_OK) return CR_ERR_LIMIT;
    {
        uint32_t idx = k->n_types++;
        CrTypeNode *tn = &k->types[idx];
        tn->tag = CR_TAG_TY_VAR;
        tn->depth = 1u;
        tn->a = (uint32_t)var_id;
        tn->off = 0u;
        tn->n = 0u;
        tn->max_tyvar = (int32_t)var_id;
        ht_insert(&k->ht_types, idx, h);
        *out = idx;
    }
    return CR_OK;
}

static int cr_intern_ty_app(CrKernel *k, uint32_t ctor_idx,
                            const uint32_t *args, uint32_t n, uint32_t *out) {
    uint32_t h, cur, i, max_d = 0u;
    int32_t max_tv = -1;
    if (ctor_idx >= k->n_ctors) return CR_ERR_UNKNOWN;
    if (n != (uint32_t)k->ctors[ctor_idx].arity) return CR_ERR_TYPE;

    for (i = 0; i < n; i++) {
        const CrTypeNode *an;
        if (args[i] >= k->n_types) return CR_ERR_DECODE;
        an = &k->types[args[i]];
        if (an->depth > max_d) max_d = an->depth;
        if (an->max_tyvar > max_tv) max_tv = an->max_tyvar;
    }
    if (max_d + 1u > CR_MAX_AST_DEPTH) return CR_ERR_LIMIT;

    h = hash_type(CR_TAG_TY_APP, ctor_idx, args, n);
    cur = k->ht_types.heads[h & (k->ht_types.ht_cap - 1u)];
    while (cur != 0u) {
        uint32_t idx = cur - 1u;
        const CrTypeNode *tn = &k->types[idx];
        if (tn->tag == CR_TAG_TY_APP && tn->a == ctor_idx && tn->n == n) {
            if (n == 0u || memcmp(k->ty_args + tn->off, args, (size_t)n * sizeof(uint32_t)) == 0) {
                *out = idx;
                return CR_OK;
            }
        }
        cur = k->ht_types.next[idx];
    }

    if (k->n_types >= CR_CAP_TYPES) return CR_ERR_LIMIT;
    if (k->n_types == k->cap_types) {
        uint32_t nc = k->cap_types ? k->cap_types * 2u : 1024u;
        CrTypeNode *p = (CrTypeNode *)realloc(k->types, (size_t)nc * sizeof(CrTypeNode));
        if (!p) return CR_ERR_LIMIT;
        k->types = p;
        k->cap_types = nc;
    }
    if (ht_ensure_entry(&k->ht_types, k->n_types, k->cap_types) != CR_OK) return CR_ERR_LIMIT;
    {
        uint32_t off = 0u;
        uint32_t idx;
        CrTypeNode *tn;
        int rc = cr_alloc_ty_args(k, args, n, &off);
        if (rc != CR_OK) return rc;
        idx = k->n_types++;
        tn = &k->types[idx];
        tn->tag = CR_TAG_TY_APP;
        tn->depth = (uint16_t)(max_d + 1u);
        tn->a = ctor_idx;
        tn->off = off;
        tn->n = n;
        tn->max_tyvar = max_tv;
        ht_insert(&k->ht_types, idx, h);
        *out = idx;
    }
    return CR_OK;
}

static int cr_intern_ty_fun(CrKernel *k, uint32_t dom, uint32_t rng, uint32_t *out) {
    uint32_t args[2];
    args[0] = dom;
    args[1] = rng;
    return cr_intern_ty_app(k, CR_TY_FUN, args, 2u, out);
}

static int cr_split_ty_fun(const CrKernel *k, uint32_t ty, uint32_t *dom, uint32_t *rng) {
    const CrTypeNode *tn = &k->types[ty];
    if (tn->tag != CR_TAG_TY_APP || tn->a != CR_TY_FUN || tn->n != 2u) return 0;
    *dom = k->ty_args[tn->off];
    *rng = k->ty_args[tn->off + 1u];
    return 1;
}

/* Type substitution: simultaneous map sorted by var_id */
typedef struct {
    uint16_t var;
    uint32_t ty;
} CrTySubstEntry;

static int cmp_ty_subst(const void *pa, const void *pb) {
    uint16_t a = ((const CrTySubstEntry *)pa)->var;
    uint16_t b = ((const CrTySubstEntry *)pb)->var;
    return (a > b) - (a < b);
}

static int lookup_ty_subst(const CrTySubstEntry *map, uint32_t n, uint16_t var, uint32_t *out) {
    uint32_t lo = 0u, hi = n;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (map[mid].var == var) {
            *out = map[mid].ty;
            return 1;
        }
        if (map[mid].var < var) lo = mid + 1u;
        else hi = mid;
    }
    return 0;
}

/* Explicit-stack simultaneous type substitution (memoized by (ty, 0)) */
static int cr_subst_ty_ex(CrKernel *k, CrMemo *memo, uint32_t root_ty,
                          const CrTySubstEntry *map, uint32_t map_n,
                          const uint32_t *dense_args, uint32_t dense_n,
                          uint32_t *steps_inout, uint32_t *out_ty) {
    typedef struct { uint32_t ty; uint8_t done; } Frame;
    Frame stack[CR_MAX_STACK];
    uint32_t sp = 0u;

    if (k->types[root_ty].max_tyvar < 0) {
        *out_ty = root_ty;
        return CR_OK;
    }
    {
        uint32_t cached;
        if (cr_memo_get(memo, root_ty, 0u, &cached)) {
            *out_ty = cached;
            return CR_OK;
        }
    }

    stack[sp].ty = root_ty;
    stack[sp].done = 0u;
    sp++;

    while (sp > 0u) {
        Frame f = stack[sp - 1u];
        uint32_t cached;
        int rc;
        if (!f.done && cr_memo_get(memo, f.ty, 0u, &cached)) {
            sp--;
            continue;
        }
        if (k->types[f.ty].max_tyvar < 0) {
            rc = cr_memo_put(memo, f.ty, 0u, f.ty);
            if (rc != CR_OK) return rc;
            sp--;
            continue;
        }
        if (k->types[f.ty].tag == CR_TAG_TY_VAR) {
            uint16_t v = (uint16_t)k->types[f.ty].a;
            uint32_t res = f.ty;
            (*steps_inout)++;
            if (*steps_inout > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
            if (dense_args) {
                if ((uint32_t)v < dense_n) res = dense_args[v];
            } else if (map_n > 0u) {
                (void)lookup_ty_subst(map, map_n, v, &res);
            }
            rc = cr_memo_put(memo, f.ty, 0u, res);
            if (rc != CR_OK) return rc;
            sp--;
        } else if (!f.done) {
            uint32_t i, off = k->types[f.ty].off, n = k->types[f.ty].n;
            stack[sp - 1u].done = 1u;
            for (i = 0; i < n; i++) {
                uint32_t child = k->ty_args[off + i];
                if (k->types[child].max_tyvar >= 0 && !cr_memo_get(memo, child, 0u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].ty = child;
                    stack[sp].done = 0u;
                    sp++;
                }
            }
        } else {
            uint32_t new_args[CR_MAX_TY_ARITY];
            uint32_t i, off = k->types[f.ty].off, n = k->types[f.ty].n;
            uint32_t ctor = k->types[f.ty].a;
            uint32_t res = f.ty;
            int changed = 0;
            (*steps_inout)++;
            if (*steps_inout > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
            for (i = 0; i < n; i++) {
                uint32_t child = k->ty_args[off + i];
                uint32_t nc = child;
                if (k->types[child].max_tyvar >= 0) {
                    (void)cr_memo_get(memo, child, 0u, &nc);
                }
                new_args[i] = nc;
                if (nc != child) changed = 1;
            }
            if (changed) {
                rc = cr_intern_ty_app(k, ctor, new_args, n, &res);
                if (rc != CR_OK) return rc;
            }
            rc = cr_memo_put(memo, f.ty, 0u, res);
            if (rc != CR_OK) return rc;
            sp--;
        }
    }

    (void)cr_memo_get(memo, root_ty, 0u, out_ty);
    return CR_OK;
}

static int cr_subst_ty_dense(CrKernel *k, uint32_t root_ty,
                             const uint32_t *args, uint32_t n, uint32_t *out_ty) {
    uint32_t steps = 0u;
    cr_memo_reset(&k->memo_aux);
    return cr_subst_ty_ex(k, &k->memo_aux, root_ty, NULL, 0u, args, n, &steps, out_ty);
}

/* Binder-consistency walk for ABS(dom_ty, body) (§1.5) */
static int cr_check_binder_consistency(CrKernel *k, uint32_t body, uint32_t dom_ty) {
    typedef struct { uint32_t tm; uint32_t level; } Frame;
    Frame stack[CR_MAX_STACK];
    uint32_t sp = 0u, steps = 0u;

    if (k->terms[body].bvar_depth == 0u) return CR_OK;
    cr_memo_reset(&k->memo_aux);

    stack[sp].tm = body;
    stack[sp].level = 0u;
    sp++;

    while (sp > 0u) {
        Frame f = stack[--sp];
        uint32_t dummy;
        int rc;
        const CrTermNode *tn = &k->terms[f.tm];
        if (tn->bvar_depth <= f.level) continue;
        if (cr_memo_get(&k->memo_aux, f.tm, f.level, &dummy)) continue;
        rc = cr_memo_put(&k->memo_aux, f.tm, f.level, 1u);
        if (rc != CR_OK) return rc;
        steps++;
        if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;

        if (tn->tag == CR_TAG_TM_BVAR) {
            if (tn->a == f.level && tn->b != dom_ty) return CR_ERR_TYPE;
        } else if (tn->tag == CR_TAG_TM_APP) {
            if (k->terms[tn->b].bvar_depth > f.level) {
                if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                stack[sp].tm = tn->b;
                stack[sp].level = f.level;
                sp++;
            }
            if (k->terms[tn->a].bvar_depth > f.level) {
                if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                stack[sp].tm = tn->a;
                stack[sp].level = f.level;
                sp++;
            }
        } else if (tn->tag == CR_TAG_TM_ABS) {
            if (k->terms[tn->b].bvar_depth > f.level + 1u) {
                if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                stack[sp].tm = tn->b;
                stack[sp].level = f.level + 1u;
                sp++;
            }
        }
    }
    return CR_OK;
}

static uint32_t hash_term(uint8_t tag, uint32_t a, uint32_t b,
                          const uint32_t *ty_args, uint32_t n) {
    uint32_t h = mix_pair(mix_pair(mix32((uint32_t)tag), a), b);
    uint32_t i;
    if (tag == CR_TAG_TM_CONST) {
        h = mix_pair(mix_pair(mix32((uint32_t)tag), a), n);
        for (i = 0; i < n; i++) h = mix_pair(h, ty_args[i]);
    }
    return h;
}

static int cr_intern_term_raw(CrKernel *k, const CrTermNode *node,
                              const uint32_t *const_ty_args, uint32_t *out) {
    uint32_t h = hash_term(node->tag, node->a, node->b, const_ty_args, node->n);
    uint32_t cur = k->ht_terms.heads[h & (k->ht_terms.ht_cap - 1u)];
    while (cur != 0u) {
        uint32_t idx = cur - 1u;
        const CrTermNode *e = &k->terms[idx];
        if (e->tag == node->tag && e->a == node->a && e->n == node->n) {
            if (node->tag == CR_TAG_TM_CONST) {
                if (node->n == 0u ||
                    memcmp(k->ty_args + e->b, const_ty_args,
                           (size_t)node->n * sizeof(uint32_t)) == 0) {
                    *out = idx;
                    return CR_OK;
                }
            } else if (e->b == node->b) {
                *out = idx;
                return CR_OK;
            }
        }
        cur = k->ht_terms.next[idx];
    }

    if (k->n_terms >= CR_CAP_TERMS) return CR_ERR_LIMIT;
    if (k->n_terms == k->cap_terms) {
        uint32_t nc = k->cap_terms ? k->cap_terms * 2u : 2048u;
        CrTermNode *p = (CrTermNode *)realloc(k->terms, (size_t)nc * sizeof(CrTermNode));
        if (!p) return CR_ERR_LIMIT;
        k->terms = p;
        k->cap_terms = nc;
    }
    if (ht_ensure_entry(&k->ht_terms, k->n_terms, k->cap_terms) != CR_OK) return CR_ERR_LIMIT;
    {
        CrTermNode copy = *node;
        uint32_t idx;
        if (copy.tag == CR_TAG_TM_CONST) {
            uint32_t off = 0u;
            int rc = cr_alloc_ty_args(k, const_ty_args, copy.n, &off);
            if (rc != CR_OK) return rc;
            copy.b = off;
        }
        idx = k->n_terms++;
        k->terms[idx] = copy;
        ht_insert(&k->ht_terms, idx, h);
        *out = idx;
    }
    return CR_OK;
}

static int cr_intern_bvar(CrKernel *k, uint32_t idx, uint32_t ty, uint32_t *out) {
    CrTermNode n;
    if (ty >= k->n_types) return CR_ERR_DECODE;
    if (idx == 0xFFFFFFFFu) return CR_ERR_LIMIT;
    if ((uint32_t)k->types[ty].depth + 1u > CR_MAX_AST_DEPTH) return CR_ERR_LIMIT;
    n.tag = CR_TAG_TM_BVAR;
    n.has_fvar = 0u;
    n.depth = (uint16_t)(k->types[ty].depth + 1u);
    n.a = idx;
    n.b = ty;
    n.n = 0u;
    n.ty = ty;
    n.bvar_depth = idx + 1u;
    n.max_tyvar = k->types[ty].max_tyvar;
    return cr_intern_term_raw(k, &n, NULL, out);
}

static int cr_intern_fvar(CrKernel *k, uint32_t id, uint32_t ty, uint32_t *out) {
    CrTermNode n;
    if (ty >= k->n_types) return CR_ERR_DECODE;
    if ((uint32_t)k->types[ty].depth + 1u > CR_MAX_AST_DEPTH) return CR_ERR_LIMIT;
    n.tag = CR_TAG_TM_FVAR;
    n.has_fvar = 1u;
    n.depth = (uint16_t)(k->types[ty].depth + 1u);
    n.a = id;
    n.b = ty;
    n.n = 0u;
    n.ty = ty;
    n.bvar_depth = 0u;
    n.max_tyvar = k->types[ty].max_tyvar;
    return cr_intern_term_raw(k, &n, NULL, out);
}

static int cr_intern_const(CrKernel *k, uint32_t const_idx,
                           const uint32_t *ty_args, uint32_t n_args, uint32_t *out) {
    CrTermNode n;
    uint32_t i, max_d = 0u, res_ty;
    int32_t max_tv = -1;
    int rc;

    if (const_idx >= k->n_consts) return CR_ERR_UNKNOWN;
    if (n_args != (uint32_t)k->consts[const_idx].arity) return CR_ERR_TYPE;
    for (i = 0; i < n_args; i++) {
        if (ty_args[i] >= k->n_types) return CR_ERR_DECODE;
        if (k->types[ty_args[i]].depth > max_d) max_d = k->types[ty_args[i]].depth;
        if (k->types[ty_args[i]].max_tyvar > max_tv) max_tv = k->types[ty_args[i]].max_tyvar;
    }
    if (max_d + 1u > CR_MAX_AST_DEPTH) return CR_ERR_LIMIT;

    rc = cr_subst_ty_dense(k, k->consts[const_idx].ty, ty_args, n_args, &res_ty);
    if (rc != CR_OK) return rc;
    if (k->types[res_ty].max_tyvar > max_tv) max_tv = k->types[res_ty].max_tyvar;

    n.tag = CR_TAG_TM_CONST;
    n.has_fvar = 0u;
    n.depth = (uint16_t)(max_d + 1u);
    n.a = const_idx;
    n.b = 0u;
    n.n = n_args;
    n.ty = res_ty;
    n.bvar_depth = 0u;
    n.max_tyvar = max_tv;
    return cr_intern_term_raw(k, &n, ty_args, out);
}

static int cr_intern_app(CrKernel *k, uint32_t fn, uint32_t arg, uint32_t *out) {
    CrTermNode n;
    uint32_t dom, rng, max_d;
    const CrTermNode *fn_n, *arg_n;

    if (fn >= k->n_terms || arg >= k->n_terms) return CR_ERR_DECODE;
    fn_n  = &k->terms[fn];
    arg_n = &k->terms[arg];
    if (!cr_split_ty_fun(k, fn_n->ty, &dom, &rng) || dom != arg_n->ty) {
        return CR_ERR_TYPE;
    }
    max_d = (fn_n->depth > arg_n->depth) ? fn_n->depth : arg_n->depth;
    if (max_d + 1u > CR_MAX_AST_DEPTH) return CR_ERR_LIMIT;

    n.tag = CR_TAG_TM_APP;
    n.has_fvar = (uint8_t)(fn_n->has_fvar | arg_n->has_fvar);
    n.depth = (uint16_t)(max_d + 1u);
    n.a = fn;
    n.b = arg;
    n.n = 0u;
    n.ty = rng;
    n.bvar_depth = (fn_n->bvar_depth > arg_n->bvar_depth) ? fn_n->bvar_depth : arg_n->bvar_depth;
    n.max_tyvar = (fn_n->max_tyvar > arg_n->max_tyvar) ? fn_n->max_tyvar : arg_n->max_tyvar;
    return cr_intern_term_raw(k, &n, NULL, out);
}

static int cr_intern_abs(CrKernel *k, uint32_t dom_ty, uint32_t body, uint32_t *out) {
    CrTermNode n;
    uint32_t fun_ty, max_d;
    const CrTypeNode *dn;
    const CrTermNode *bn;
    int rc;

    if (dom_ty >= k->n_types || body >= k->n_terms) return CR_ERR_DECODE;
    rc = cr_check_binder_consistency(k, body, dom_ty);
    if (rc != CR_OK) return rc;

    rc = cr_intern_ty_fun(k, dom_ty, k->terms[body].ty, &fun_ty);
    if (rc != CR_OK) return rc;

    dn = &k->types[dom_ty];
    bn = &k->terms[body];
    max_d = (dn->depth > bn->depth) ? dn->depth : bn->depth;
    if (max_d + 1u > CR_MAX_AST_DEPTH) return CR_ERR_LIMIT;

    n.tag = CR_TAG_TM_ABS;
    n.has_fvar = bn->has_fvar;
    n.depth = (uint16_t)(max_d + 1u);
    n.a = dom_ty;
    n.b = body;
    n.n = 0u;
    n.ty = fun_ty;
    n.bvar_depth = (bn->bvar_depth > 0u) ? (bn->bvar_depth - 1u) : 0u;
    n.max_tyvar = (dn->max_tyvar > bn->max_tyvar) ? dn->max_tyvar : bn->max_tyvar;
    return cr_intern_term_raw(k, &n, NULL, out);
}

/* --- Explicit-stack term rewriters (all metered by MAX_TC_STEPS) --- */

static int cr_has_free_var(CrKernel *k, uint32_t root, uint32_t fvar_id, uint32_t fvar_ty, int *found) {
    uint32_t stack[CR_MAX_STACK];
    uint32_t sp = 0u, steps = 0u;
    *found = 0;
    if (!k->terms[root].has_fvar) return CR_OK;

    cr_memo_reset(&k->memo_rw);
    stack[sp++] = root;
    while (sp > 0u) {
        uint32_t t = stack[--sp];
        uint32_t dummy;
        int rc;
        const CrTermNode *tn = &k->terms[t];
        if (!tn->has_fvar) continue;
        if (cr_memo_get(&k->memo_rw, t, 0u, &dummy)) continue;
        rc = cr_memo_put(&k->memo_rw, t, 0u, 1u);
        if (rc != CR_OK) return rc;
        steps++;
        if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;

        if (tn->tag == CR_TAG_TM_FVAR) {
            if (tn->a == fvar_id && tn->b == fvar_ty) {
                *found = 1;
                return CR_OK;
            }
        } else if (tn->tag == CR_TAG_TM_APP) {
            if (sp + 2u > CR_MAX_STACK) return CR_ERR_LIMIT;
            stack[sp++] = tn->b;
            stack[sp++] = tn->a;
        } else if (tn->tag == CR_TAG_TM_ABS) {
            if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
            stack[sp++] = tn->b;
        }
    }
    return CR_OK;
}

static int cr_abstract_fvar(CrKernel *k, uint32_t root, uint32_t fvar_id, uint32_t fvar_ty, uint32_t *out) {
    typedef struct { uint32_t tm; uint32_t level; uint8_t done; } Frame;
    Frame stack[CR_MAX_STACK];
    uint32_t sp = 0u, steps = 0u;

    if (!k->terms[root].has_fvar) {
        *out = root;
        return CR_OK;
    }
    cr_memo_reset(&k->memo_rw);
    stack[sp].tm = root; stack[sp].level = 0u; stack[sp].done = 0u; sp++;

    while (sp > 0u) {
        Frame f = stack[sp - 1u];
        uint32_t cached;
        int rc;
        if (!f.done && cr_memo_get(&k->memo_rw, f.tm, f.level, &cached)) {
            sp--; continue;
        }
        if (!k->terms[f.tm].has_fvar) {
            rc = cr_memo_put(&k->memo_rw, f.tm, f.level, f.tm);
            if (rc != CR_OK) return rc;
            sp--; continue;
        }
        if (k->terms[f.tm].tag == CR_TAG_TM_FVAR) {
            uint32_t res = f.tm;
            steps++;
            if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
            if (k->terms[f.tm].a == fvar_id && k->terms[f.tm].b == fvar_ty) {
                rc = cr_intern_bvar(k, f.level, fvar_ty, &res);
                if (rc != CR_OK) return rc;
            }
            rc = cr_memo_put(&k->memo_rw, f.tm, f.level, res);
            if (rc != CR_OK) return rc;
            sp--;
        } else if (k->terms[f.tm].tag == CR_TAG_TM_APP) {
            uint32_t fn = k->terms[f.tm].a;
            uint32_t arg = k->terms[f.tm].b;
            if (!f.done) {
                stack[sp - 1u].done = 1u;
                if (k->terms[arg].has_fvar && !cr_memo_get(&k->memo_rw, arg, f.level, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = arg; stack[sp].level = f.level; stack[sp].done = 0u; sp++;
                }
                if (k->terms[fn].has_fvar && !cr_memo_get(&k->memo_rw, fn, f.level, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = fn; stack[sp].level = f.level; stack[sp].done = 0u; sp++;
                }
            } else {
                uint32_t nfn = fn, narg = arg, res = f.tm;
                steps++;
                if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
                if (k->terms[fn].has_fvar)  (void)cr_memo_get(&k->memo_rw, fn, f.level, &nfn);
                if (k->terms[arg].has_fvar) (void)cr_memo_get(&k->memo_rw, arg, f.level, &narg);
                if (nfn != fn || narg != arg) {
                    rc = cr_intern_app(k, nfn, narg, &res);
                    if (rc != CR_OK) return rc;
                }
                rc = cr_memo_put(&k->memo_rw, f.tm, f.level, res);
                if (rc != CR_OK) return rc;
                sp--;
            }
        } else if (k->terms[f.tm].tag == CR_TAG_TM_ABS) {
            uint32_t dom = k->terms[f.tm].a;
            uint32_t body = k->terms[f.tm].b;
            if (!f.done) {
                stack[sp - 1u].done = 1u;
                if (k->terms[body].has_fvar && !cr_memo_get(&k->memo_rw, body, f.level + 1u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = body; stack[sp].level = f.level + 1u; stack[sp].done = 0u; sp++;
                }
            } else {
                uint32_t nb = body, res = f.tm;
                steps++;
                if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
                if (k->terms[body].has_fvar) (void)cr_memo_get(&k->memo_rw, body, f.level + 1u, &nb);
                if (nb != body) {
                    rc = cr_intern_abs(k, dom, nb, &res);
                    if (rc != CR_OK) return rc;
                }
                rc = cr_memo_put(&k->memo_rw, f.tm, f.level, res);
                if (rc != CR_OK) return rc;
                sp--;
            }
        } else {
            rc = cr_memo_put(&k->memo_rw, f.tm, f.level, f.tm);
            if (rc != CR_OK) return rc;
            sp--;
        }
    }
    (void)cr_memo_get(&k->memo_rw, root, 0u, out);
    return CR_OK;
}

/* BETA substitution: body[0 := arg], with arg locally closed (§1.6) */
static int cr_inst_bvar(CrKernel *k, uint32_t body, uint32_t arg, uint32_t *out) {
    typedef struct { uint32_t tm; uint32_t level; uint8_t done; } Frame;
    Frame stack[CR_MAX_STACK];
    uint32_t sp = 0u, steps = 0u;

    if (k->terms[body].bvar_depth == 0u) {
        *out = body;
        return CR_OK;
    }
    cr_memo_reset(&k->memo_rw);
    stack[sp].tm = body; stack[sp].level = 0u; stack[sp].done = 0u; sp++;

    while (sp > 0u) {
        Frame f = stack[sp - 1u];
        uint32_t cached;
        int rc;
        if (!f.done && cr_memo_get(&k->memo_rw, f.tm, f.level, &cached)) {
            sp--; continue;
        }
        if (k->terms[f.tm].bvar_depth <= f.level) {
            rc = cr_memo_put(&k->memo_rw, f.tm, f.level, f.tm);
            if (rc != CR_OK) return rc;
            sp--; continue;
        }
        if (k->terms[f.tm].tag == CR_TAG_TM_BVAR) {
            uint32_t bi = k->terms[f.tm].a;
            uint32_t bty = k->terms[f.tm].b;
            uint32_t res = f.tm;
            steps++;
            if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
            if (bi == f.level) {
                res = arg;
            } else if (bi > f.level) {
                rc = cr_intern_bvar(k, bi - 1u, bty, &res);
                if (rc != CR_OK) return rc;
            }
            rc = cr_memo_put(&k->memo_rw, f.tm, f.level, res);
            if (rc != CR_OK) return rc;
            sp--;
        } else if (k->terms[f.tm].tag == CR_TAG_TM_APP) {
            uint32_t fn = k->terms[f.tm].a;
            uint32_t ca = k->terms[f.tm].b;
            if (!f.done) {
                stack[sp - 1u].done = 1u;
                if (k->terms[ca].bvar_depth > f.level && !cr_memo_get(&k->memo_rw, ca, f.level, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = ca; stack[sp].level = f.level; stack[sp].done = 0u; sp++;
                }
                if (k->terms[fn].bvar_depth > f.level && !cr_memo_get(&k->memo_rw, fn, f.level, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = fn; stack[sp].level = f.level; stack[sp].done = 0u; sp++;
                }
            } else {
                uint32_t nfn = fn, nca = ca, res = f.tm;
                steps++;
                if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
                if (k->terms[fn].bvar_depth > f.level) (void)cr_memo_get(&k->memo_rw, fn, f.level, &nfn);
                if (k->terms[ca].bvar_depth > f.level) (void)cr_memo_get(&k->memo_rw, ca, f.level, &nca);
                if (nfn != fn || nca != ca) {
                    rc = cr_intern_app(k, nfn, nca, &res);
                    if (rc != CR_OK) return rc;
                }
                rc = cr_memo_put(&k->memo_rw, f.tm, f.level, res);
                if (rc != CR_OK) return rc;
                sp--;
            }
        } else if (k->terms[f.tm].tag == CR_TAG_TM_ABS) {
            uint32_t dom = k->terms[f.tm].a;
            uint32_t cb = k->terms[f.tm].b;
            if (!f.done) {
                stack[sp - 1u].done = 1u;
                if (k->terms[cb].bvar_depth > f.level + 1u &&
                    !cr_memo_get(&k->memo_rw, cb, f.level + 1u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = cb; stack[sp].level = f.level + 1u; stack[sp].done = 0u; sp++;
                }
            } else {
                uint32_t ncb = cb, res = f.tm;
                steps++;
                if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
                if (k->terms[cb].bvar_depth > f.level + 1u) {
                    (void)cr_memo_get(&k->memo_rw, cb, f.level + 1u, &ncb);
                }
                if (ncb != cb) {
                    rc = cr_intern_abs(k, dom, ncb, &res);
                    if (rc != CR_OK) return rc;
                }
                rc = cr_memo_put(&k->memo_rw, f.tm, f.level, res);
                if (rc != CR_OK) return rc;
                sp--;
            }
        } else {
            rc = cr_memo_put(&k->memo_rw, f.tm, f.level, f.tm);
            if (rc != CR_OK) return rc;
            sp--;
        }
    }
    (void)cr_memo_get(&k->memo_rw, body, 0u, out);
    return CR_OK;
}

/* Simultaneous type substitution inside a term (INST_TYPE) */
static int cr_subst_type_in_term(CrKernel *k, uint32_t root,
                                 const CrTySubstEntry *map, uint32_t map_n,
                                 uint32_t *out) {
    typedef struct { uint32_t tm; uint8_t done; } Frame;
    Frame stack[CR_MAX_STACK];
    uint32_t sp = 0u, steps = 0u, ty_steps = 0u;

    if (map_n == 0u || k->terms[root].max_tyvar < 0) {
        *out = root;
        return CR_OK;
    }
    cr_memo_reset(&k->memo_rw);
    cr_memo_reset(&k->memo_ty);
    stack[sp].tm = root; stack[sp].done = 0u; sp++;

    while (sp > 0u) {
        Frame f = stack[sp - 1u];
        uint32_t cached;
        uint8_t tag;
        int rc;
        if (!f.done && cr_memo_get(&k->memo_rw, f.tm, 0u, &cached)) {
            sp--; continue;
        }
        if (k->terms[f.tm].max_tyvar < 0) {
            rc = cr_memo_put(&k->memo_rw, f.tm, 0u, f.tm);
            if (rc != CR_OK) return rc;
            sp--; continue;
        }
        tag = k->terms[f.tm].tag;
        if (tag == CR_TAG_TM_BVAR || tag == CR_TAG_TM_FVAR) {
            uint32_t a = k->terms[f.tm].a;
            uint32_t ty = k->terms[f.tm].b;
            uint32_t nty, res = f.tm;
            steps++;
            if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
            rc = cr_subst_ty_ex(k, &k->memo_ty, ty, map, map_n, NULL, 0u, &ty_steps, &nty);
            if (rc != CR_OK) return rc;
            if (nty != ty) {
                rc = (tag == CR_TAG_TM_BVAR)
                         ? cr_intern_bvar(k, a, nty, &res)
                         : cr_intern_fvar(k, a, nty, &res);
                if (rc != CR_OK) return rc;
            }
            rc = cr_memo_put(&k->memo_rw, f.tm, 0u, res);
            if (rc != CR_OK) return rc;
            sp--;
        } else if (tag == CR_TAG_TM_CONST) {
            uint32_t c_idx = k->terms[f.tm].a;
            uint32_t off = k->terms[f.tm].b;
            uint32_t n = k->terms[f.tm].n;
            uint32_t new_args[CR_MAX_TY_ARITY];
            uint32_t i, res = f.tm;
            int changed = 0;
            steps++;
            if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
            for (i = 0; i < n; i++) {
                uint32_t ot = k->ty_args[off + i];
                rc = cr_subst_ty_ex(k, &k->memo_ty, ot, map, map_n, NULL, 0u, &ty_steps, &new_args[i]);
                if (rc != CR_OK) return rc;
                if (new_args[i] != ot) changed = 1;
            }
            if (changed) {
                rc = cr_intern_const(k, c_idx, new_args, n, &res);
                if (rc != CR_OK) return rc;
            }
            rc = cr_memo_put(&k->memo_rw, f.tm, 0u, res);
            if (rc != CR_OK) return rc;
            sp--;
        } else if (tag == CR_TAG_TM_APP) {
            uint32_t fn = k->terms[f.tm].a;
            uint32_t arg = k->terms[f.tm].b;
            if (!f.done) {
                stack[sp - 1u].done = 1u;
                if (k->terms[arg].max_tyvar >= 0 && !cr_memo_get(&k->memo_rw, arg, 0u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = arg; stack[sp].done = 0u; sp++;
                }
                if (k->terms[fn].max_tyvar >= 0 && !cr_memo_get(&k->memo_rw, fn, 0u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = fn; stack[sp].done = 0u; sp++;
                }
            } else {
                uint32_t nfn = fn, narg = arg, res = f.tm;
                steps++;
                if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
                if (k->terms[fn].max_tyvar >= 0)  (void)cr_memo_get(&k->memo_rw, fn, 0u, &nfn);
                if (k->terms[arg].max_tyvar >= 0) (void)cr_memo_get(&k->memo_rw, arg, 0u, &narg);
                if (nfn != fn || narg != arg) {
                    rc = cr_intern_app(k, nfn, narg, &res);
                    if (rc != CR_OK) return rc;
                }
                rc = cr_memo_put(&k->memo_rw, f.tm, 0u, res);
                if (rc != CR_OK) return rc;
                sp--;
            }
        } else { /* CR_TAG_TM_ABS */
            uint32_t dom = k->terms[f.tm].a;
            uint32_t body = k->terms[f.tm].b;
            if (!f.done) {
                stack[sp - 1u].done = 1u;
                if (k->terms[body].max_tyvar >= 0 && !cr_memo_get(&k->memo_rw, body, 0u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = body; stack[sp].done = 0u; sp++;
                }
            } else {
                uint32_t ndom, nb = body, res = f.tm;
                steps++;
                if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
                rc = cr_subst_ty_ex(k, &k->memo_ty, dom, map, map_n, NULL, 0u, &ty_steps, &ndom);
                if (rc != CR_OK) return rc;
                if (k->terms[body].max_tyvar >= 0) (void)cr_memo_get(&k->memo_rw, body, 0u, &nb);
                if (ndom != dom || nb != body) {
                    rc = cr_intern_abs(k, ndom, nb, &res);
                    if (rc != CR_OK) return rc;
                }
                rc = cr_memo_put(&k->memo_rw, f.tm, 0u, res);
                if (rc != CR_OK) return rc;
                sp--;
            }
        }
    }
    (void)cr_memo_get(&k->memo_rw, root, 0u, out);
    return CR_OK;
}

typedef struct {
    uint32_t id;
    uint32_t ty;
    uint32_t repl;
} CrTmSubstEntry;

static int cmp_tm_subst(const void *pa, const void *pb) {
    const CrTmSubstEntry *a = (const CrTmSubstEntry *)pa;
    const CrTmSubstEntry *b = (const CrTmSubstEntry *)pb;
    if (a->id != b->id) return (a->id > b->id) - (a->id < b->id);
    return (a->ty > b->ty) - (a->ty < b->ty);
}

static int lookup_tm_subst(const CrTmSubstEntry *map, uint32_t n,
                           uint32_t id, uint32_t ty, uint32_t *out) {
    uint32_t lo = 0u, hi = n;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (map[mid].id == id && map[mid].ty == ty) {
            *out = map[mid].repl;
            return 1;
        }
        if (map[mid].id < id || (map[mid].id == id && map[mid].ty < ty)) lo = mid + 1u;
        else hi = mid;
    }
    return 0;
}

/* Simultaneous free-variable substitution (INST_TERM, level always 0 since repls closed) */
static int cr_subst_fvar_in_term(CrKernel *k, uint32_t root,
                                 const CrTmSubstEntry *map, uint32_t map_n,
                                 uint32_t *out) {
    typedef struct { uint32_t tm; uint8_t done; } Frame;
    Frame stack[CR_MAX_STACK];
    uint32_t sp = 0u, steps = 0u;

    if (map_n == 0u || !k->terms[root].has_fvar) {
        *out = root;
        return CR_OK;
    }
    cr_memo_reset(&k->memo_rw);
    stack[sp].tm = root; stack[sp].done = 0u; sp++;

    while (sp > 0u) {
        Frame f = stack[sp - 1u];
        uint32_t cached;
        uint8_t tag;
        int rc;
        if (!f.done && cr_memo_get(&k->memo_rw, f.tm, 0u, &cached)) {
            sp--; continue;
        }
        if (!k->terms[f.tm].has_fvar) {
            rc = cr_memo_put(&k->memo_rw, f.tm, 0u, f.tm);
            if (rc != CR_OK) return rc;
            sp--; continue;
        }
        tag = k->terms[f.tm].tag;
        if (tag == CR_TAG_TM_FVAR) {
            uint32_t res = f.tm;
            steps++;
            if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
            (void)lookup_tm_subst(map, map_n, k->terms[f.tm].a, k->terms[f.tm].b, &res);
            rc = cr_memo_put(&k->memo_rw, f.tm, 0u, res);
            if (rc != CR_OK) return rc;
            sp--;
        } else if (tag == CR_TAG_TM_APP) {
            uint32_t fn = k->terms[f.tm].a;
            uint32_t arg = k->terms[f.tm].b;
            if (!f.done) {
                stack[sp - 1u].done = 1u;
                if (k->terms[arg].has_fvar && !cr_memo_get(&k->memo_rw, arg, 0u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = arg; stack[sp].done = 0u; sp++;
                }
                if (k->terms[fn].has_fvar && !cr_memo_get(&k->memo_rw, fn, 0u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = fn; stack[sp].done = 0u; sp++;
                }
            } else {
                uint32_t nfn = fn, narg = arg, res = f.tm;
                steps++;
                if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
                if (k->terms[fn].has_fvar)  (void)cr_memo_get(&k->memo_rw, fn, 0u, &nfn);
                if (k->terms[arg].has_fvar) (void)cr_memo_get(&k->memo_rw, arg, 0u, &narg);
                if (nfn != fn || narg != arg) {
                    rc = cr_intern_app(k, nfn, narg, &res);
                    if (rc != CR_OK) return rc;
                }
                rc = cr_memo_put(&k->memo_rw, f.tm, 0u, res);
                if (rc != CR_OK) return rc;
                sp--;
            }
        } else if (tag == CR_TAG_TM_ABS) {
            uint32_t dom = k->terms[f.tm].a;
            uint32_t body = k->terms[f.tm].b;
            if (!f.done) {
                stack[sp - 1u].done = 1u;
                if (k->terms[body].has_fvar && !cr_memo_get(&k->memo_rw, body, 0u, &cached)) {
                    if (sp >= CR_MAX_STACK) return CR_ERR_LIMIT;
                    stack[sp].tm = body; stack[sp].done = 0u; sp++;
                }
            } else {
                uint32_t nb = body, res = f.tm;
                steps++;
                if (steps > CR_MAX_TC_STEPS) return CR_ERR_LIMIT;
                if (k->terms[body].has_fvar) (void)cr_memo_get(&k->memo_rw, body, 0u, &nb);
                if (nb != body) {
                    rc = cr_intern_abs(k, dom, nb, &res);
                    if (rc != CR_OK) return rc;
                }
                rc = cr_memo_put(&k->memo_rw, f.tm, 0u, res);
                if (rc != CR_OK) return rc;
                sp--;
            }
        } else {
            rc = cr_memo_put(&k->memo_rw, f.tm, 0u, f.tm);
            if (rc != CR_OK) return rc;
            sp--;
        }
    }
    (void)cr_memo_get(&k->memo_rw, root, 0u, out);
    return CR_OK;
}


/* =========================================================================
 * Section 7: Canonical Streaming Encoder, Theorem Insert & encode_pkg
 * ========================================================================= */

typedef struct {
    CrHashV2 *hasher;     /* non-NULL if hashing */
    uint8_t  *buf;        /* non-NULL if writing to buffer */
    uint32_t  cap;        /* buffer capacity */
    uint32_t  len;        /* bytes written to buffer */
    uint32_t  emitted;    /* bytes emitted in current canon_* call */
    uint32_t  canon_cap;  /* CR_MAX_CANON_BYTES */
} CrSink;

static int cr_sink_write(CrSink *s, const uint8_t *data, uint32_t n) {
    if (n > s->canon_cap || s->emitted > s->canon_cap - n) return CR_ERR_LIMIT;
    s->emitted += n;
    if (s->buf) {
        if (n > s->cap || s->len > s->cap - n) return CR_ERR_LIMIT;
        memcpy(s->buf + s->len, data, n);
        s->len += n;
    }
    if (s->hasher) {
        cr_hv2_update(s->hasher, data, n);
    }
    return CR_OK;
}

static int cr_sink_raw(CrSink *s, const uint8_t *data, uint32_t n) {
    if (s->buf) {
        if (n > s->cap || s->len > s->cap - n) return CR_ERR_LIMIT;
        memcpy(s->buf + s->len, data, n);
        s->len += n;
    }
    if (s->hasher) {
        cr_hv2_update(s->hasher, data, n);
    }
    return CR_OK;
}

typedef struct {
    uint8_t  is_term;
    uint32_t id;
} CrCanonItem;

static int cr_canon_stream(const CrKernel *k, CrSink *sink, uint8_t is_term, uint32_t root_id) {
    CrCanonItem *stk;
    uint32_t sp = 0u, cap = 4096u;
    int rc = CR_OK;

    sink->emitted = 0u;
    sink->canon_cap = CR_MAX_CANON_BYTES;
    stk = (CrCanonItem *)malloc((size_t)cap * sizeof(CrCanonItem));
    if (!stk) return CR_ERR_LIMIT;

    stk[sp].is_term = is_term;
    stk[sp].id = root_id;
    sp++;

    while (sp > 0u) {
        CrCanonItem it = stk[--sp];
        uint8_t hdr[8];
        if (!it.is_term) {
            const CrTypeNode *tn = &k->types[it.id];
            if (tn->tag == CR_TAG_TY_VAR) {
                hdr[0] = CR_TAG_TY_VAR;
                wr_le16(hdr + 1u, (uint16_t)tn->a);
                rc = cr_sink_write(sink, hdr, 3u);
                if (rc != CR_OK) break;
            } else {
                uint32_t i;
                hdr[0] = CR_TAG_TY_APP;
                wr_le32(hdr + 1u, k->ctors[tn->a].ext_id);
                wr_le16(hdr + 5u, (uint16_t)tn->n);
                rc = cr_sink_write(sink, hdr, 7u);
                if (rc != CR_OK) break;
                if (sp + tn->n > cap) {
                    uint32_t ncap = cap * 2u;
                    while (ncap < sp + tn->n) ncap *= 2u;
                    if (ncap > CR_MAX_CANON_BYTES) { rc = CR_ERR_LIMIT; break; }
                    {
                        CrCanonItem *ns = (CrCanonItem *)realloc(stk, (size_t)ncap * sizeof(CrCanonItem));
                        if (!ns) { rc = CR_ERR_LIMIT; break; }
                        stk = ns; cap = ncap;
                    }
                }
                i = tn->n;
                while (i > 0u) {
                    i--;
                    stk[sp].is_term = 0u;
                    stk[sp].id = k->ty_args[tn->off + i];
                    sp++;
                }
            }
        } else {
            const CrTermNode *tm = &k->terms[it.id];
            if (tm->tag == CR_TAG_TM_BVAR || tm->tag == CR_TAG_TM_FVAR) {
                hdr[0] = tm->tag;
                wr_le32(hdr + 1u, tm->a);
                rc = cr_sink_write(sink, hdr, 5u);
                if (rc != CR_OK) break;
                if (sp + 1u > cap) {
                    uint32_t ncap = cap * 2u;
                    CrCanonItem *ns;
                    if (ncap > CR_MAX_CANON_BYTES) { rc = CR_ERR_LIMIT; break; }
                    ns = (CrCanonItem *)realloc(stk, (size_t)ncap * sizeof(CrCanonItem));
                    if (!ns) { rc = CR_ERR_LIMIT; break; }
                    stk = ns; cap = ncap;
                }
                stk[sp].is_term = 0u;
                stk[sp].id = tm->b;
                sp++;
            } else if (tm->tag == CR_TAG_TM_CONST) {
                uint32_t i;
                hdr[0] = CR_TAG_TM_CONST;
                wr_le32(hdr + 1u, k->consts[tm->a].ext_id);
                wr_le16(hdr + 5u, (uint16_t)tm->n);
                rc = cr_sink_write(sink, hdr, 7u);
                if (rc != CR_OK) break;
                if (sp + tm->n > cap) {
                    uint32_t ncap = cap * 2u;
                    while (ncap < sp + tm->n) ncap *= 2u;
                    if (ncap > CR_MAX_CANON_BYTES) { rc = CR_ERR_LIMIT; break; }
                    {
                        CrCanonItem *ns = (CrCanonItem *)realloc(stk, (size_t)ncap * sizeof(CrCanonItem));
                        if (!ns) { rc = CR_ERR_LIMIT; break; }
                        stk = ns; cap = ncap;
                    }
                }
                i = tm->n;
                while (i > 0u) {
                    i--;
                    stk[sp].is_term = 0u;
                    stk[sp].id = k->ty_args[tm->b + i];
                    sp++;
                }
            } else if (tm->tag == CR_TAG_TM_APP) {
                hdr[0] = CR_TAG_TM_APP;
                rc = cr_sink_write(sink, hdr, 1u);
                if (rc != CR_OK) break;
                if (sp + 2u > cap) {
                    uint32_t ncap = cap * 2u;
                    CrCanonItem *ns;
                    if (ncap > CR_MAX_CANON_BYTES) { rc = CR_ERR_LIMIT; break; }
                    ns = (CrCanonItem *)realloc(stk, (size_t)ncap * sizeof(CrCanonItem));
                    if (!ns) { rc = CR_ERR_LIMIT; break; }
                    stk = ns; cap = ncap;
                }
                stk[sp].is_term = 1u; stk[sp].id = tm->b; sp++;
                stk[sp].is_term = 1u; stk[sp].id = tm->a; sp++;
            } else { /* CR_TAG_TM_ABS */
                hdr[0] = CR_TAG_TM_ABS;
                rc = cr_sink_write(sink, hdr, 1u);
                if (rc != CR_OK) break;
                if (sp + 2u > cap) {
                    uint32_t ncap = cap * 2u;
                    CrCanonItem *ns;
                    if (ncap > CR_MAX_CANON_BYTES) { rc = CR_ERR_LIMIT; break; }
                    ns = (CrCanonItem *)realloc(stk, (size_t)ncap * sizeof(CrCanonItem));
                    if (!ns) { rc = CR_ERR_LIMIT; break; }
                    stk = ns; cap = ncap;
                }
                stk[sp].is_term = 1u; stk[sp].id = tm->b; sp++;
                stk[sp].is_term = 0u; stk[sp].id = tm->a; sp++;
            }
        }
    }

    free(stk);
    return rc;
}

static int cr_thm_digest(const CrKernel *k, uint32_t concl, CrDigest *out) {
    CrHashV2 h;
    CrSink sink;
    int rc;
    cr_hv2_init(&h, "WRELA-V2-THM\0", 13u);
    memset(&sink, 0, sizeof(sink));
    sink.hasher = &h;
    rc = cr_canon_stream(k, &sink, 1u, concl);
    if (rc != CR_OK) return rc;
    cr_hv2_final(&h, out);
    return CR_OK;
}

/* Insert theorem with §4.6.1 AST collision guard */
static int cr_insert_thm(CrKernel *k, uint32_t concl, uint32_t axioms,
                         CrDigest *out_digest, uint32_t *out_idx) {
    CrDigest d;
    uint32_t existing;
    int rc;
    if ((axioms & ~CR_ALLOWED_AXIOMS) != 0u) return CR_ERR_AXIOM;
    rc = cr_thm_digest(k, concl, &d);
    if (rc != CR_OK) return rc;
    existing = cr_find_thm(k, &d);
    if (existing != CR_NONE_IDX) {
        if (k->thms[existing].concl != concl) return CR_ERR_HASH_COLLISION;
        if (out_digest) *out_digest = d;
        if (out_idx) *out_idx = existing;
        return CR_OK;
    }
    if (k->n_thms >= CR_CAP_THMS) return CR_ERR_LIMIT;
    if (k->n_thms == k->cap_thms) {
        uint32_t nc = k->cap_thms ? k->cap_thms * 2u : 1024u;
        CrThm *p = (CrThm *)realloc(k->thms, (size_t)nc * sizeof(CrThm));
        if (!p) return CR_ERR_LIMIT;
        k->thms = p;
        k->cap_thms = nc;
    }
    if (ht_ensure_entry(&k->ht_thms, k->n_thms, k->cap_thms) != CR_OK) return CR_ERR_LIMIT;
    {
        uint32_t idx = k->n_thms++;
        k->thms[idx].digest = d;
        k->thms[idx].concl  = concl;
        k->thms[idx].axioms = axioms;
        ht_insert(&k->ht_thms, idx, digest_bucket_hash(&d));
        if (out_digest) *out_digest = d;
        if (out_idx) *out_idx = idx;
    }
    return CR_OK;
}

/* --- encode_pkg (§3.2) --- */

typedef struct {
    uint32_t ext_id;
    uint32_t idx;
} CrExtPair;

static int cmp_ext_pair(const void *pa, const void *pb) {
    uint32_t a = ((const CrExtPair *)pa)->ext_id;
    uint32_t b = ((const CrExtPair *)pb)->ext_id;
    return (a > b) - (a < b);
}

static int cr_encode_pkg(CrKernel *k, const uint32_t *ctx_concls, uint32_t n_ctx,
                         uint32_t claim, uint8_t *buf, uint32_t cap, uint32_t *out_len) {
    uint8_t *seen_ctor = NULL, *seen_const = NULL;
    CrExtPair *ctors = NULL, *consts = NULL;
    uint32_t n_ctors = 0u, cap_ctors = 0u;
    uint32_t n_consts = 0u, cap_consts = 0u;
    CrCanonItem *stk = NULL;
    uint32_t sp = 0u, stk_cap = 4096u;
    uint32_t steps = 0u, i;
    int rc = CR_OK;

    seen_ctor  = (uint8_t *)calloc(k->n_ctors ? k->n_ctors : 1u, 1u);
    seen_const = (uint8_t *)calloc(k->n_consts ? k->n_consts : 1u, 1u);
    stk = (CrCanonItem *)malloc((size_t)stk_cap * sizeof(CrCanonItem));
    if (!seen_ctor || !seen_const || !stk) { rc = CR_ERR_LIMIT; goto cleanup; }

    cr_memo_reset(&k->memo_rw); /* level 0 = type, level 1 = term */

    for (i = 0; i < n_ctx; i++) {
        if (sp >= stk_cap) {
            stk_cap *= 2u;
            stk = (CrCanonItem *)realloc(stk, (size_t)stk_cap * sizeof(CrCanonItem));
            if (!stk) { rc = CR_ERR_LIMIT; goto cleanup; }
        }
        stk[sp].is_term = 1u; stk[sp].id = ctx_concls[i]; sp++;
    }
    if (sp >= stk_cap) {
        stk_cap *= 2u;
        stk = (CrCanonItem *)realloc(stk, (size_t)stk_cap * sizeof(CrCanonItem));
        if (!stk) { rc = CR_ERR_LIMIT; goto cleanup; }
    }
    stk[sp].is_term = 1u; stk[sp].id = claim; sp++;

    while (sp > 0u) {
        CrCanonItem it = stk[--sp];
        uint32_t dummy;
        if (cr_memo_get(&k->memo_rw, it.id, (uint32_t)it.is_term, &dummy)) continue;
        rc = cr_memo_put(&k->memo_rw, it.id, (uint32_t)it.is_term, 1u);
        if (rc != CR_OK) goto cleanup;
        steps++;
        if (steps > CR_MAX_TC_STEPS) { rc = CR_ERR_LIMIT; goto cleanup; }

        if (!it.is_term) {
            const CrTypeNode *tn = &k->types[it.id];
            if (tn->tag == CR_TAG_TY_APP) {
                uint32_t cidx = tn->a;
                if (k->ctors[cidx].ext_id > CR_TY_IND && !seen_ctor[cidx]) {
                    seen_ctor[cidx] = 1u;
                    if (n_ctors == cap_ctors) {
                        uint32_t nc = cap_ctors ? cap_ctors * 2u : 64u;
                        CrExtPair *p = (CrExtPair *)realloc(ctors, (size_t)nc * sizeof(CrExtPair));
                        if (!p) { rc = CR_ERR_LIMIT; goto cleanup; }
                        ctors = p; cap_ctors = nc;
                    }
                    ctors[n_ctors].ext_id = k->ctors[cidx].ext_id;
                    ctors[n_ctors].idx = cidx;
                    n_ctors++;
                }
                if (sp + tn->n > stk_cap) {
                    while (sp + tn->n > stk_cap) stk_cap *= 2u;
                    stk = (CrCanonItem *)realloc(stk, (size_t)stk_cap * sizeof(CrCanonItem));
                    if (!stk) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                for (i = 0; i < tn->n; i++) {
                    stk[sp].is_term = 0u; stk[sp].id = k->ty_args[tn->off + i]; sp++;
                }
            }
        } else {
            const CrTermNode *tm = &k->terms[it.id];
            if (tm->tag == CR_TAG_TM_BVAR || tm->tag == CR_TAG_TM_FVAR) {
                if (sp + 1u > stk_cap) {
                    stk_cap *= 2u;
                    stk = (CrCanonItem *)realloc(stk, (size_t)stk_cap * sizeof(CrCanonItem));
                    if (!stk) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                stk[sp].is_term = 0u; stk[sp].id = tm->b; sp++;
            } else if (tm->tag == CR_TAG_TM_CONST) {
                uint32_t cidx = tm->a;
                uint32_t need = tm->n + 1u;
                if (sp + need > stk_cap) {
                    while (sp + need > stk_cap) stk_cap *= 2u;
                    stk = (CrCanonItem *)realloc(stk, (size_t)stk_cap * sizeof(CrCanonItem));
                    if (!stk) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                if (k->consts[cidx].ext_id > CR_CONST_CHOICE && !seen_const[cidx]) {
                    seen_const[cidx] = 1u;
                    if (n_consts == cap_consts) {
                        uint32_t nc = cap_consts ? cap_consts * 2u : 64u;
                        CrExtPair *p = (CrExtPair *)realloc(consts, (size_t)nc * sizeof(CrExtPair));
                        if (!p) { rc = CR_ERR_LIMIT; goto cleanup; }
                        consts = p; cap_consts = nc;
                    }
                    consts[n_consts].ext_id = k->consts[cidx].ext_id;
                    consts[n_consts].idx = cidx;
                    n_consts++;
                    /* Also visit sig.ty for ctors */
                    stk[sp].is_term = 0u; stk[sp].id = k->consts[cidx].ty; sp++;
                }
                for (i = 0; i < tm->n; i++) {
                    stk[sp].is_term = 0u; stk[sp].id = k->ty_args[tm->b + i]; sp++;
                }
            } else if (tm->tag == CR_TAG_TM_APP) {
                if (sp + 2u > stk_cap) {
                    stk_cap *= 2u;
                    stk = (CrCanonItem *)realloc(stk, (size_t)stk_cap * sizeof(CrCanonItem));
                    if (!stk) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                stk[sp].is_term = 1u; stk[sp].id = tm->b; sp++;
                stk[sp].is_term = 1u; stk[sp].id = tm->a; sp++;
            } else { /* CR_TAG_TM_ABS */
                if (sp + 2u > stk_cap) {
                    stk_cap *= 2u;
                    stk = (CrCanonItem *)realloc(stk, (size_t)stk_cap * sizeof(CrCanonItem));
                    if (!stk) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                stk[sp].is_term = 1u; stk[sp].id = tm->b; sp++;
                stk[sp].is_term = 0u; stk[sp].id = tm->a; sp++;
            }
        }
    }

    if (n_ctors > 1u)  qsort(ctors,  n_ctors,  sizeof(CrExtPair), cmp_ext_pair);
    if (n_consts > 1u) qsort(consts, n_consts, sizeof(CrExtPair), cmp_ext_pair);

    {
        CrSink sink;
        uint8_t tmp[8];
        memset(&sink, 0, sizeof(sink));
        sink.buf = buf;
        sink.cap = cap;

        wr_le32(tmp, n_ctors);
        rc = cr_sink_raw(&sink, tmp, 4u);
        if (rc != CR_OK) goto cleanup;
        for (i = 0; i < n_ctors; i++) {
            const CrCtor *c = &k->ctors[ctors[i].idx];
            wr_le32(tmp, c->ext_id);
            wr_le16(tmp + 4u, c->arity);
            rc = cr_sink_raw(&sink, tmp, 6u);
            if (rc != CR_OK) goto cleanup;
        }

        wr_le32(tmp, n_consts);
        rc = cr_sink_raw(&sink, tmp, 4u);
        if (rc != CR_OK) goto cleanup;
        for (i = 0; i < n_consts; i++) {
            const CrConst *c = &k->consts[consts[i].idx];
            wr_le32(tmp, c->ext_id);
            wr_le16(tmp + 4u, c->arity);
            rc = cr_sink_raw(&sink, tmp, 6u);
            if (rc != CR_OK) goto cleanup;
            rc = cr_canon_stream(k, &sink, 0u, c->ty);
            if (rc != CR_OK) goto cleanup;
        }

        wr_le32(tmp, n_ctx);
        rc = cr_sink_raw(&sink, tmp, 4u);
        if (rc != CR_OK) goto cleanup;
        for (i = 0; i < n_ctx; i++) {
            rc = cr_canon_stream(k, &sink, 1u, ctx_concls[i]);
            if (rc != CR_OK) goto cleanup;
        }

        rc = cr_canon_stream(k, &sink, 1u, claim);
        if (rc != CR_OK) goto cleanup;
        *out_len = sink.len;
    }

cleanup:
    free(seen_ctor);
    free(seen_const);
    free(ctors);
    free(consts);
    free(stk);
    return rc;
}

/* =========================================================================
 * Section 8: Derived Connectives, Axioms, DefGraph Pin & Soundness Template
 * ========================================================================= */

static int cr_mk_eq(CrKernel *k, uint32_t ty, uint32_t l, uint32_t r, uint32_t *out) {
    uint32_t eq_c, ap1;
    int rc;
    rc = cr_intern_const(k, CR_CONST_EQ, &ty, 1u, &eq_c);
    if (rc != CR_OK) return rc;
    rc = cr_intern_app(k, eq_c, l, &ap1);
    if (rc != CR_OK) return rc;
    return cr_intern_app(k, ap1, r, out);
}

static int cr_split_eq(const CrKernel *k, uint32_t tm, uint32_t *lhs, uint32_t *rhs) {
    const CrTermNode *t = &k->terms[tm];
    const CrTermNode *f1, *f0;
    if (t->tag != CR_TAG_TM_APP) return 0;
    f1 = &k->terms[t->a];
    if (f1->tag != CR_TAG_TM_APP) return 0;
    f0 = &k->terms[f1->a];
    if (f0->tag != CR_TAG_TM_CONST || f0->a != CR_CONST_EQ || f0->n != 1u) return 0;
    *lhs = f1->b;
    *rhs = t->b;
    return 1;
}

static int cr_mk_true(CrKernel *k, uint32_t *out) {
    uint32_t bv, id_fn, b_to_b;
    int rc;
    rc = cr_intern_bvar(k, 0u, k->ty_bool, &bv);
    if (rc != CR_OK) return rc;
    rc = cr_intern_abs(k, k->ty_bool, bv, &id_fn);
    if (rc != CR_OK) return rc;
    rc = cr_intern_ty_fun(k, k->ty_bool, k->ty_bool, &b_to_b);
    if (rc != CR_OK) return rc;
    return cr_mk_eq(k, b_to_b, id_fn, id_fn, out);
}

static int cr_mk_false(CrKernel *k, uint32_t *out) {
    uint32_t bv, id_fn, t_tm, const_t, b_to_b;
    int rc;
    rc = cr_intern_bvar(k, 0u, k->ty_bool, &bv);
    if (rc != CR_OK) return rc;
    rc = cr_intern_abs(k, k->ty_bool, bv, &id_fn);
    if (rc != CR_OK) return rc;
    rc = cr_mk_true(k, &t_tm);
    if (rc != CR_OK) return rc;
    rc = cr_intern_abs(k, k->ty_bool, t_tm, &const_t);
    if (rc != CR_OK) return rc;
    rc = cr_intern_ty_fun(k, k->ty_bool, k->ty_bool, &b_to_b);
    if (rc != CR_OK) return rc;
    return cr_mk_eq(k, b_to_b, id_fn, const_t, out);
}

/* Rule 1.2: p, q MUST be locally closed (bvar_depth == 0) */
static int cr_mk_and(CrKernel *k, uint32_t p, uint32_t q, uint32_t *out) {
    uint32_t bb, bbb, bbb_b, f_bv, t_tm, a1, a2, lhs, b1, b2, rhs;
    int rc;
    if (k->terms[p].bvar_depth != 0u || k->terms[q].bvar_depth != 0u) return CR_ERR_RULE;
    rc = cr_intern_ty_fun(k, k->ty_bool, k->ty_bool, &bb);
    if (rc != CR_OK) return rc;
    rc = cr_intern_ty_fun(k, k->ty_bool, bb, &bbb);
    if (rc != CR_OK) return rc;
    rc = cr_intern_ty_fun(k, bbb, k->ty_bool, &bbb_b);
    if (rc != CR_OK) return rc;
    rc = cr_intern_bvar(k, 0u, bbb, &f_bv);
    if (rc != CR_OK) return rc;
    rc = cr_mk_true(k, &t_tm);
    if (rc != CR_OK) return rc;
    rc = cr_intern_app(k, f_bv, p, &a1);
    if (rc != CR_OK) return rc;
    rc = cr_intern_app(k, a1, q, &a2);
    if (rc != CR_OK) return rc;
    rc = cr_intern_abs(k, bbb, a2, &lhs);
    if (rc != CR_OK) return rc;
    rc = cr_intern_app(k, f_bv, t_tm, &b1);
    if (rc != CR_OK) return rc;
    rc = cr_intern_app(k, b1, t_tm, &b2);
    if (rc != CR_OK) return rc;
    rc = cr_intern_abs(k, bbb, b2, &rhs);
    if (rc != CR_OK) return rc;
    return cr_mk_eq(k, bbb_b, lhs, rhs, out);
}

static int cr_mk_imp(CrKernel *k, uint32_t p, uint32_t q, uint32_t *out) {
    uint32_t pq;
    int rc = cr_mk_and(k, p, q, &pq);
    if (rc != CR_OK) return rc;
    return cr_mk_eq(k, k->ty_bool, pq, p, out);
}

static int cr_mk_not(CrKernel *k, uint32_t p, uint32_t *out) {
    uint32_t f_tm;
    int rc = cr_mk_false(k, &f_tm);
    if (rc != CR_OK) return rc;
    return cr_mk_imp(k, p, f_tm, out);
}

static int cr_mk_forall(CrKernel *k, uint32_t var_id, uint32_t tau, uint32_t body, uint32_t *out) {
    uint32_t abs_b, lhs, t_tm, rhs, tau_b;
    int rc;
    rc = cr_abstract_fvar(k, body, var_id, tau, &abs_b);
    if (rc != CR_OK) return rc;
    rc = cr_intern_abs(k, tau, abs_b, &lhs);
    if (rc != CR_OK) return rc;
    rc = cr_mk_true(k, &t_tm);
    if (rc != CR_OK) return rc;
    rc = cr_intern_abs(k, tau, t_tm, &rhs);
    if (rc != CR_OK) return rc;
    rc = cr_intern_ty_fun(k, tau, k->ty_bool, &tau_b);
    if (rc != CR_OK) return rc;
    return cr_mk_eq(k, tau_b, lhs, rhs, out);
}

static int cr_mk_exists(CrKernel *k, uint32_t var_id, uint32_t tau, uint32_t body,
                        uint32_t q_id, uint32_t *out) {
    uint32_t qv, imp1, fa, imp2;
    int rc;
    rc = cr_intern_fvar(k, q_id, k->ty_bool, &qv);
    if (rc != CR_OK) return rc;
    rc = cr_mk_imp(k, body, qv, &imp1);
    if (rc != CR_OK) return rc;
    rc = cr_mk_forall(k, var_id, tau, imp1, &fa);
    if (rc != CR_OK) return rc;
    rc = cr_mk_imp(k, fa, qv, &imp2);
    if (rc != CR_OK) return rc;
    return cr_mk_forall(k, q_id, k->ty_bool, imp2, out);
}

static int cr_build_axiom(CrKernel *k, uint8_t ax_k, uint32_t *out_concl, uint32_t *out_ax) {
    int rc;
    if (ax_k == 0u) {
        /* AX_ETA: f := FVar(0, '0->'1); Eq_{'0->'1}(Abs('0, App(f, BVar(0,'0))), f) */
        uint32_t tv0, tv1, fty, f, bv, ap, lam;
        rc = cr_intern_ty_var(k, 0u, &tv0); if (rc != CR_OK) return rc;
        rc = cr_intern_ty_var(k, 1u, &tv1); if (rc != CR_OK) return rc;
        rc = cr_intern_ty_fun(k, tv0, tv1, &fty); if (rc != CR_OK) return rc;
        rc = cr_intern_fvar(k, 0u, fty, &f); if (rc != CR_OK) return rc;
        rc = cr_intern_bvar(k, 0u, tv0, &bv); if (rc != CR_OK) return rc;
        rc = cr_intern_app(k, f, bv, &ap); if (rc != CR_OK) return rc;
        rc = cr_intern_abs(k, tv0, ap, &lam); if (rc != CR_OK) return rc;
        *out_ax = CR_AX_ETA;
        return cr_mk_eq(k, fty, lam, f, out_concl);
    } else if (ax_k == 1u) {
        /* AX_CHOICE: P := FVar(0,'0->bool), x := FVar(1,'0); imp(P x, P (CHOICE['0] P)) */
        uint32_t tv0, pty, p, x, px, ch, chp, pchp;
        rc = cr_intern_ty_var(k, 0u, &tv0); if (rc != CR_OK) return rc;
        rc = cr_intern_ty_fun(k, tv0, k->ty_bool, &pty); if (rc != CR_OK) return rc;
        rc = cr_intern_fvar(k, 0u, pty, &p); if (rc != CR_OK) return rc;
        rc = cr_intern_fvar(k, 1u, tv0, &x); if (rc != CR_OK) return rc;
        rc = cr_intern_app(k, p, x, &px); if (rc != CR_OK) return rc;
        rc = cr_intern_const(k, CR_CONST_CHOICE, &tv0, 1u, &ch); if (rc != CR_OK) return rc;
        rc = cr_intern_app(k, ch, p, &chp); if (rc != CR_OK) return rc;
        rc = cr_intern_app(k, p, chp, &pchp); if (rc != CR_OK) return rc;
        *out_ax = CR_AX_CHOICE;
        return cr_mk_imp(k, px, pchp, out_concl);
    } else if (ax_k == 2u) {
        /* AX_INFINITY */
        uint32_t ind = k->ty_ind, ii, f, x, y, fx, fy, eq_f, eq_xy, imp1, fa_y, inj;
        uint32_t eq_fxy, ex_x, surj, nsurj, conj;
        rc = cr_intern_ty_fun(k, ind, ind, &ii); if (rc != CR_OK) return rc;
        rc = cr_intern_fvar(k, 0u, ii, &f); if (rc != CR_OK) return rc;
        rc = cr_intern_fvar(k, 1u, ind, &x); if (rc != CR_OK) return rc;
        rc = cr_intern_fvar(k, 2u, ind, &y); if (rc != CR_OK) return rc;
        rc = cr_intern_app(k, f, x, &fx); if (rc != CR_OK) return rc;
        rc = cr_intern_app(k, f, y, &fy); if (rc != CR_OK) return rc;
        rc = cr_mk_eq(k, ind, fx, fy, &eq_f); if (rc != CR_OK) return rc;
        rc = cr_mk_eq(k, ind, x, y, &eq_xy); if (rc != CR_OK) return rc;
        rc = cr_mk_imp(k, eq_f, eq_xy, &imp1); if (rc != CR_OK) return rc;
        rc = cr_mk_forall(k, 2u, ind, imp1, &fa_y); if (rc != CR_OK) return rc;
        rc = cr_mk_forall(k, 1u, ind, fa_y, &inj); if (rc != CR_OK) return rc;

        rc = cr_mk_eq(k, ind, fx, y, &eq_fxy); if (rc != CR_OK) return rc;
        rc = cr_mk_exists(k, 1u, ind, eq_fxy, 10u, &ex_x); if (rc != CR_OK) return rc;
        rc = cr_mk_forall(k, 2u, ind, ex_x, &surj); if (rc != CR_OK) return rc;

        rc = cr_mk_not(k, surj, &nsurj); if (rc != CR_OK) return rc;
        rc = cr_mk_and(k, inj, nsurj, &conj); if (rc != CR_OK) return rc;
        *out_ax = CR_AX_INFINITY;
        return cr_mk_exists(k, 0u, ii, conj, 11u, out_concl);
    }
    return CR_ERR_AXIOM;
}

/* --- defgraph_digest (§3.5) --- */

typedef struct {
    uint8_t  kind_tag; /* 0x01 const, 0x02 ctor */
    uint32_t ext_id;
    uint32_t idx;
} CrDefRec;

static int cmp_defrec(const void *pa, const void *pb) {
    const CrDefRec *a = (const CrDefRec *)pa;
    const CrDefRec *b = (const CrDefRec *)pb;
    if (a->kind_tag != b->kind_tag) return (a->kind_tag > b->kind_tag) - (a->kind_tag < b->kind_tag);
    return (a->ext_id > b->ext_id) - (a->ext_id < b->ext_id);
}

static int cr_defgraph_digest(CrKernel *k, CrDigest *out) {
    uint8_t *seen_const = NULL, *seen_ctor = NULL;
    CrDefRec *recs = NULL;
    uint32_t n_recs = 0u, cap_recs = 256u;
    CrCanonItem *wl = NULL; /* is_term: 0=type, 1=term, 2=const, 3=ctor */
    uint32_t sp = 0u, wl_cap = 4096u;
    uint32_t i;
    int rc = CR_OK;

    /* All 25 roots MUST exist with arity 0 and non-builtin */
    for (i = 0; i < 25u; i++) {
        uint32_t cidx = cr_find_const(k, CR_REFLECT_ROOTS[i]);
        if (cidx == CR_NONE_IDX || k->consts[cidx].arity != 0u || k->consts[cidx].kind == 0u) {
            return CR_ERR_PIN;
        }
    }

    seen_const = (uint8_t *)calloc(k->n_consts ? k->n_consts : 1u, 1u);
    seen_ctor  = (uint8_t *)calloc(k->n_ctors ? k->n_ctors : 1u, 1u);
    recs = (CrDefRec *)malloc((size_t)cap_recs * sizeof(CrDefRec));
    wl   = (CrCanonItem *)malloc((size_t)wl_cap * sizeof(CrCanonItem));
    if (!seen_const || !seen_ctor || !recs || !wl) { rc = CR_ERR_LIMIT; goto cleanup; }

    cr_memo_reset(&k->memo_rw); /* level 0=type, 1=term */

    for (i = 0; i < 25u; i++) {
        uint32_t cidx = cr_find_const(k, CR_REFLECT_ROOTS[i]);
        if (!seen_const[cidx]) {
            seen_const[cidx] = 1u;
            wl[sp].is_term = 2u; wl[sp].id = cidx; sp++;
        }
    }

    while (sp > 0u) {
        CrCanonItem it = wl[--sp];
        if (it.is_term == 2u) {
            /* Const */
            const CrConst *c = &k->consts[it.id];
            if (n_recs >= CR_MAX_DEFGRAPH) { rc = CR_ERR_LIMIT; goto cleanup; }
            if (n_recs == cap_recs) {
                cap_recs *= 2u;
                recs = (CrDefRec *)realloc(recs, (size_t)cap_recs * sizeof(CrDefRec));
                if (!recs) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            recs[n_recs].kind_tag = 0x01u;
            recs[n_recs].ext_id = c->ext_id;
            recs[n_recs].idx = it.id;
            n_recs++;

            if (sp + 2u > wl_cap) {
                wl_cap *= 2u;
                wl = (CrCanonItem *)realloc(wl, (size_t)wl_cap * sizeof(CrCanonItem));
                if (!wl) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            wl[sp].is_term = 0u; wl[sp].id = c->ty; sp++;
            if (c->kind == 1u) {
                wl[sp].is_term = 1u; wl[sp].id = c->rhs; sp++;
            } else if ((c->kind == 2u || c->kind == 3u) && c->owner != CR_NONE_IDX) {
                if (!seen_ctor[c->owner] && k->ctors[c->owner].kind == 1u) {
                    seen_ctor[c->owner] = 1u;
                    wl[sp].is_term = 3u; wl[sp].id = c->owner; sp++;
                }
            }
        } else if (it.is_term == 3u) {
            /* Ctor */
            const CrCtor *ct = &k->ctors[it.id];
            if (n_recs >= CR_MAX_DEFGRAPH) { rc = CR_ERR_LIMIT; goto cleanup; }
            if (n_recs == cap_recs) {
                cap_recs *= 2u;
                recs = (CrDefRec *)realloc(recs, (size_t)cap_recs * sizeof(CrDefRec));
                if (!recs) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            recs[n_recs].kind_tag = 0x02u;
            recs[n_recs].ext_id = ct->ext_id;
            recs[n_recs].idx = it.id;
            n_recs++;

            if (sp + 1u > wl_cap) {
                wl_cap *= 2u;
                wl = (CrCanonItem *)realloc(wl, (size_t)wl_cap * sizeof(CrCanonItem));
                if (!wl) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            wl[sp].is_term = 1u; wl[sp].id = k->thms[ct->rep_abs_thm].concl; sp++;
        } else if (it.is_term == 0u) {
            /* Type */
            uint32_t dummy;
            const CrTypeNode *tn = &k->types[it.id];
            if (cr_memo_get(&k->memo_rw, it.id, 0u, &dummy)) continue;
            rc = cr_memo_put(&k->memo_rw, it.id, 0u, 1u);
            if (rc != CR_OK) goto cleanup;
            if (tn->tag == CR_TAG_TY_APP) {
                uint32_t cidx = tn->a;
                if (sp + tn->n + 1u > wl_cap) {
                    while (sp + tn->n + 1u > wl_cap) wl_cap *= 2u;
                    wl = (CrCanonItem *)realloc(wl, (size_t)wl_cap * sizeof(CrCanonItem));
                    if (!wl) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                if (k->ctors[cidx].kind == 1u && !seen_ctor[cidx]) {
                    seen_ctor[cidx] = 1u;
                    wl[sp].is_term = 3u; wl[sp].id = cidx; sp++;
                }
                for (i = 0; i < tn->n; i++) {
                    wl[sp].is_term = 0u; wl[sp].id = k->ty_args[tn->off + i]; sp++;
                }
            }
        } else {
            /* Term */
            uint32_t dummy;
            const CrTermNode *tm = &k->terms[it.id];
            if (cr_memo_get(&k->memo_rw, it.id, 1u, &dummy)) continue;
            rc = cr_memo_put(&k->memo_rw, it.id, 1u, 1u);
            if (rc != CR_OK) goto cleanup;
            if (tm->tag == CR_TAG_TM_BVAR || tm->tag == CR_TAG_TM_FVAR) {
                if (sp + 1u > wl_cap) {
                    wl_cap *= 2u;
                    wl = (CrCanonItem *)realloc(wl, (size_t)wl_cap * sizeof(CrCanonItem));
                    if (!wl) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                wl[sp].is_term = 0u; wl[sp].id = tm->b; sp++;
            } else if (tm->tag == CR_TAG_TM_CONST) {
                uint32_t cidx = tm->a;
                if (sp + tm->n + 1u > wl_cap) {
                    while (sp + tm->n + 1u > wl_cap) wl_cap *= 2u;
                    wl = (CrCanonItem *)realloc(wl, (size_t)wl_cap * sizeof(CrCanonItem));
                    if (!wl) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                if (k->consts[cidx].kind != 0u && !seen_const[cidx]) {
                    seen_const[cidx] = 1u;
                    wl[sp].is_term = 2u; wl[sp].id = cidx; sp++;
                }
                for (i = 0; i < tm->n; i++) {
                    wl[sp].is_term = 0u; wl[sp].id = k->ty_args[tm->b + i]; sp++;
                }
            } else if (tm->tag == CR_TAG_TM_APP) {
                if (sp + 2u > wl_cap) {
                    wl_cap *= 2u;
                    wl = (CrCanonItem *)realloc(wl, (size_t)wl_cap * sizeof(CrCanonItem));
                    if (!wl) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                wl[sp].is_term = 1u; wl[sp].id = tm->b; sp++;
                wl[sp].is_term = 1u; wl[sp].id = tm->a; sp++;
            } else { /* ABS */
                if (sp + 2u > wl_cap) {
                    wl_cap *= 2u;
                    wl = (CrCanonItem *)realloc(wl, (size_t)wl_cap * sizeof(CrCanonItem));
                    if (!wl) { rc = CR_ERR_LIMIT; goto cleanup; }
                }
                wl[sp].is_term = 1u; wl[sp].id = tm->b; sp++;
                wl[sp].is_term = 0u; wl[sp].id = tm->a; sp++;
            }
        }
    }

    if (n_recs > 1u) qsort(recs, n_recs, sizeof(CrDefRec), cmp_defrec);

    {
        CrHashV2 h;
        CrSink sink;
        uint8_t tmp[16];
        cr_hv2_init(&h, "WRELA-V2-DEFGRAPH\0", 18u);
        memset(&sink, 0, sizeof(sink));
        sink.hasher = &h;

        wr_le32(tmp, n_recs);
        cr_hv2_update(&h, tmp, 4u);

        for (i = 0; i < n_recs; i++) {
            if (recs[i].kind_tag == 0x01u) {
                const CrConst *c = &k->consts[recs[i].idx];
                tmp[0] = 0x01u;
                wr_le32(tmp + 1u, c->ext_id);
                wr_le16(tmp + 5u, c->arity);
                tmp[7] = c->kind;
                cr_hv2_update(&h, tmp, 8u);
                rc = cr_canon_stream(k, &sink, 0u, c->ty);
                if (rc != CR_OK) goto cleanup;
                if (c->kind == 1u) {
                    rc = cr_canon_stream(k, &sink, 1u, c->rhs);
                    if (rc != CR_OK) goto cleanup;
                } else {
                    wr_le32(tmp, k->ctors[c->owner].ext_id);
                    cr_hv2_update(&h, tmp, 4u);
                }
            } else {
                const CrCtor *ct = &k->ctors[recs[i].idx];
                tmp[0] = 0x02u;
                wr_le32(tmp + 1u, ct->ext_id);
                wr_le16(tmp + 5u, ct->arity);
                wr_le32(tmp + 7u, k->consts[ct->abs_idx].ext_id);
                wr_le32(tmp + 11u, k->consts[ct->rep_idx].ext_id);
                cr_hv2_update(&h, tmp, 15u);
                rc = cr_canon_stream(k, &sink, 1u, k->thms[ct->rep_abs_thm].concl);
                if (rc != CR_OK) goto cleanup;
            }
        }
        cr_hv2_final(&h, out);
    }

cleanup:
    free(seen_const);
    free(seen_ctor);
    free(recs);
    free(wl);
    return rc;
}

/* --- Soundness Template & ProgTree (§3.7) --- */

static int cr_build_soundness_template(CrKernel *k, const uint8_t *code, uint32_t n_instrs,
                                       uint32_t *out_term) {
    uint32_t c_prov, c_vmrun, c_pack, c_acc, c_blen, c_n128, c_leaf, c_node, c_w32;
    uint32_t nib_tm[16];
    uint32_t tm_prov, tm_vmrun, tm_pack, tm_acc, tm_blen, tm_n128, tm_leaf, tm_node, tm_w32;
    uint32_t ty_B, ty_bool_chk, ty_Prog, ty_r1, ty_B2, ty_r2, ty_W, ty_VmRes;
    uint32_t ty_B3, ty_Nat;
    uint32_t *level = NULL;
    uint32_t len, i, j, prog_tm;
    uint32_t vh, vp, vc, vf, a1, a2, a3, env_t, run_t, imp1, imp2, f1, f2, f3;
    int rc = CR_OK;

    c_prov  = cr_find_const(k, CR_C_PROV_HOLW);
    c_vmrun = cr_find_const(k, CR_C_VM_RUN_SPEC);
    c_pack  = cr_find_const(k, CR_C_PACK_ENV);
    c_acc   = cr_find_const(k, CR_C_VM_ACCEPT);
    c_blen  = cr_find_const(k, CR_C_BYTES_LEN);
    c_n128  = cr_find_const(k, CR_C_N128);
    c_leaf  = cr_find_const(k, CR_C_PROG_LEAF);
    c_node  = cr_find_const(k, CR_C_PROG_NODE);
    c_w32   = cr_find_const(k, CR_C_W32);

    if (c_prov == CR_NONE_IDX || c_vmrun == CR_NONE_IDX || c_pack == CR_NONE_IDX ||
        c_acc == CR_NONE_IDX  || c_blen == CR_NONE_IDX  || c_n128 == CR_NONE_IDX ||
        c_leaf == CR_NONE_IDX || c_node == CR_NONE_IDX  || c_w32 == CR_NONE_IDX) {
        return CR_ERR_PIN;
    }

    /* Extract binder types from pinned signatures */
    if (!cr_split_ty_fun(k, k->consts[c_prov].ty, &ty_B, &ty_bool_chk) ||
        ty_bool_chk != k->ty_bool) return CR_ERR_PIN;
    if (!cr_split_ty_fun(k, k->consts[c_vmrun].ty, &ty_Prog, &ty_r1) ||
        !cr_split_ty_fun(k, ty_r1, &ty_B2, &ty_r2) ||
        !cr_split_ty_fun(k, ty_r2, &ty_W, &ty_VmRes) ||
        ty_B2 != ty_B || ty_VmRes != k->consts[c_acc].ty) return CR_ERR_PIN;
    if (!cr_split_ty_fun(k, k->consts[c_blen].ty, &ty_B3, &ty_Nat) ||
        ty_B3 != ty_B || k->consts[c_n128].ty != ty_Nat) return CR_ERR_PIN;

    rc = cr_intern_const(k, c_prov, NULL, 0u, &tm_prov);   if (rc != CR_OK) return rc;
    rc = cr_intern_const(k, c_vmrun, NULL, 0u, &tm_vmrun); if (rc != CR_OK) return rc;
    rc = cr_intern_const(k, c_pack, NULL, 0u, &tm_pack);   if (rc != CR_OK) return rc;
    rc = cr_intern_const(k, c_acc, NULL, 0u, &tm_acc);     if (rc != CR_OK) return rc;
    rc = cr_intern_const(k, c_blen, NULL, 0u, &tm_blen);   if (rc != CR_OK) return rc;
    rc = cr_intern_const(k, c_n128, NULL, 0u, &tm_n128);   if (rc != CR_OK) return rc;
    rc = cr_intern_const(k, c_leaf, NULL, 0u, &tm_leaf);   if (rc != CR_OK) return rc;
    rc = cr_intern_const(k, c_node, NULL, 0u, &tm_node);   if (rc != CR_OK) return rc;
    rc = cr_intern_const(k, c_w32, NULL, 0u, &tm_w32);     if (rc != CR_OK) return rc;

    for (i = 0; i < 16u; i++) {
        uint32_t cn = cr_find_const(k, CR_C_NIB_BASE + i);
        if (cn == CR_NONE_IDX) return CR_ERR_PIN;
        rc = cr_intern_const(k, cn, NULL, 0u, &nib_tm[i]);
        if (rc != CR_OK) return rc;
    }

    level = (uint32_t *)malloc((size_t)n_instrs * sizeof(uint32_t));
    if (!level) return CR_ERR_LIMIT;

    for (i = 0; i < n_instrs; i++) {
        uint32_t w = rd_le32(code + 4u * i);
        uint32_t t = tm_w32;
        for (j = 0; j < 8u; j++) {
            uint32_t nib = (w >> (4u * j)) & 0xFu;
            rc = cr_intern_app(k, t, nib_tm[nib], &t);
            if (rc != CR_OK) goto cleanup;
        }
        rc = cr_intern_app(k, tm_leaf, t, &level[i]);
        if (rc != CR_OK) goto cleanup;
    }

    len = n_instrs;
    while (len > 1u) {
        uint32_t out_len = 0u;
        for (i = 0; i + 1u < len; i += 2u) {
            uint32_t t1;
            rc = cr_intern_app(k, tm_node, level[i], &t1);
            if (rc != CR_OK) goto cleanup;
            rc = cr_intern_app(k, t1, level[i + 1u], &level[out_len++]);
            if (rc != CR_OK) goto cleanup;
        }
        if ((len & 1u) != 0u) {
            level[out_len++] = level[len - 1u];
        }
        len = out_len;
    }
    prog_tm = level[0];

    rc = cr_intern_fvar(k, 0u, ty_B, &vh); if (rc != CR_OK) goto cleanup;
    rc = cr_intern_fvar(k, 1u, ty_B, &vp); if (rc != CR_OK) goto cleanup;
    rc = cr_intern_fvar(k, 2u, ty_B, &vc); if (rc != CR_OK) goto cleanup;
    rc = cr_intern_fvar(k, 3u, ty_W, &vf); if (rc != CR_OK) goto cleanup;

    {
        uint32_t len_h;
        rc = cr_intern_app(k, tm_blen, vh, &len_h); if (rc != CR_OK) goto cleanup;
        rc = cr_mk_eq(k, ty_Nat, len_h, tm_n128, &a1); if (rc != CR_OK) goto cleanup;
    }
    {
        uint32_t p1, p2, r1, r2;
        rc = cr_intern_app(k, tm_pack, vh, &p1); if (rc != CR_OK) goto cleanup;
        rc = cr_intern_app(k, p1, vp, &p2);      if (rc != CR_OK) goto cleanup;
        rc = cr_intern_app(k, p2, vc, &env_t);   if (rc != CR_OK) goto cleanup;

        rc = cr_intern_app(k, tm_vmrun, prog_tm, &r1); if (rc != CR_OK) goto cleanup;
        rc = cr_intern_app(k, r1, env_t, &r2);         if (rc != CR_OK) goto cleanup;
        rc = cr_intern_app(k, r2, vf, &run_t);         if (rc != CR_OK) goto cleanup;
        rc = cr_mk_eq(k, ty_VmRes, run_t, tm_acc, &a2); if (rc != CR_OK) goto cleanup;
    }
    rc = cr_intern_app(k, tm_prov, vp, &a3); if (rc != CR_OK) goto cleanup;

    rc = cr_mk_imp(k, a2, a3, &imp1); if (rc != CR_OK) goto cleanup;
    rc = cr_mk_imp(k, a1, imp1, &imp2); if (rc != CR_OK) goto cleanup;
    rc = cr_mk_forall(k, 3u, ty_W, imp2, &f1); if (rc != CR_OK) goto cleanup;
    rc = cr_mk_forall(k, 2u, ty_B, f1, &f2);   if (rc != CR_OK) goto cleanup;
    rc = cr_mk_forall(k, 1u, ty_B, f2, &f3);   if (rc != CR_OK) goto cleanup;
    rc = cr_mk_forall(k, 0u, ty_B, f3, out_term);

cleanup:
    free(level);
    return rc;
}

/* =========================================================================
 * Section 9: Wire Decoders, 14 ProofOps, Reflect, Ledger & Replay
 * ========================================================================= */

typedef struct {
    const uint8_t *p;
    uint32_t len;
    uint32_t pos;
} CrReader;

static int rd_u8(CrReader *r, uint8_t *out) {
    if (r->pos >= r->len) return CR_ERR_DECODE;
    *out = r->p[r->pos++];
    return CR_OK;
}

static int rd_u16(CrReader *r, uint16_t *out) {
    if (r->len - r->pos < 2u) return CR_ERR_DECODE;
    *out = rd_le16(r->p + r->pos);
    r->pos += 2u;
    return CR_OK;
}

static int rd_u32(CrReader *r, uint32_t *out) {
    if (r->len - r->pos < 4u) return CR_ERR_DECODE;
    *out = rd_le32(r->p + r->pos);
    r->pos += 4u;
    return CR_OK;
}

static int rd_u64(CrReader *r, uint64_t *out) {
    if (r->len - r->pos < 8u) return CR_ERR_DECODE;
    *out = rd_le64(r->p + r->pos);
    r->pos += 8u;
    return CR_OK;
}

static int rd_bytes(CrReader *r, uint8_t *dst, uint32_t n) {
    if (r->len - r->pos < n) return CR_ERR_DECODE;
    memcpy(dst, r->p + r->pos, n);
    r->pos += n;
    return CR_OK;
}

static int rd_header(CrReader *r, const char magic[4]) {
    uint8_t h[8];
    if (rd_bytes(r, h, 8u) != CR_OK) return CR_ERR_DECODE;
    if (memcmp(h, magic, 4u) != 0) return CR_ERR_DECODE;
    if (h[4] != 2u || h[5] != 2u || rd_le16(h + 6u) != 0u) return CR_ERR_DECODE;
    return CR_OK;
}

/* Per-transaction hypothesis pool */
typedef struct {
    uint32_t *data;
    uint32_t  len;
    uint32_t  cap;
} CrHypPool;

static int cmp_u32(const void *pa, const void *pb) {
    uint32_t a = *(const uint32_t *)pa;
    uint32_t b = *(const uint32_t *)pb;
    return (a > b) - (a < b);
}

static int hyps_reserve(CrHypPool *hp, uint32_t add) {
    if (add > CR_CAP_HYP_POOL || hp->len > CR_CAP_HYP_POOL - add) return CR_ERR_LIMIT;
    if (hp->len + add > hp->cap) {
        uint32_t nc = hp->cap ? hp->cap * 2u : 256u;
        while (nc < hp->len + add) nc *= 2u;
        {
            uint32_t *p = (uint32_t *)realloc(hp->data, (size_t)nc * sizeof(uint32_t));
            if (!p) return CR_ERR_LIMIT;
            hp->data = p;
            hp->cap = nc;
        }
    }
    return CR_OK;
}

static int hyps_union(CrHypPool *hp, uint32_t off1, uint32_t len1,
                      uint32_t off2, uint32_t len2, uint32_t *out_off, uint32_t *out_len) {
    uint32_t i = 0u, j = 0u, start;
    int rc = hyps_reserve(hp, len1 + len2);
    if (rc != CR_OK) return rc;
    start = hp->len;
    while (i < len1 && j < len2) {
        uint32_t a = hp->data[off1 + i];
        uint32_t b = hp->data[off2 + j];
        if (a < b) { hp->data[hp->len++] = a; i++; }
        else if (b < a) { hp->data[hp->len++] = b; j++; }
        else { hp->data[hp->len++] = a; i++; j++; }
    }
    while (i < len1) hp->data[hp->len++] = hp->data[off1 + i++];
    while (j < len2) hp->data[hp->len++] = hp->data[off2 + j++];
    *out_off = start;
    *out_len = hp->len - start;
    return CR_OK;
}

static int hyps_deduct(CrHypPool *hp,
                       uint32_t off1, uint32_t len1, uint32_t excl1,
                       uint32_t off2, uint32_t len2, uint32_t excl2,
                       uint32_t *out_off, uint32_t *out_len) {
    uint32_t i = 0u, j = 0u, start;
    int rc = hyps_reserve(hp, len1 + len2);
    if (rc != CR_OK) return rc;
    start = hp->len;
    while (i < len1 || j < len2) {
        while (i < len1 && hp->data[off1 + i] == excl1) i++;
        while (j < len2 && hp->data[off2 + j] == excl2) j++;
        if (i < len1 && j < len2) {
            uint32_t a = hp->data[off1 + i];
            uint32_t b = hp->data[off2 + j];
            if (a < b) { hp->data[hp->len++] = a; i++; }
            else if (b < a) { hp->data[hp->len++] = b; j++; }
            else { hp->data[hp->len++] = a; i++; j++; }
        } else if (i < len1) {
            hp->data[hp->len++] = hp->data[off1 + i++];
        } else if (j < len2) {
            hp->data[hp->len++] = hp->data[off2 + j++];
        }
    }
    *out_off = start;
    *out_len = hp->len - start;
    return CR_OK;
}

static void hyps_sort_dedup(CrHypPool *hp, uint32_t start, uint32_t *out_len) {
    uint32_t n = hp->len - start;
    uint32_t w = 0u, i;
    if (n > 1u) {
        qsort(hp->data + start, n, sizeof(uint32_t), cmp_u32);
        for (i = 0; i < n; i++) {
            if (w == 0u || hp->data[start + i] != hp->data[start + w - 1u]) {
                hp->data[start + w++] = hp->data[start + i];
            }
        }
        hp->len = start + w;
        *out_len = w;
    } else {
        *out_len = n;
    }
}

/* Decode record stream (shared by .holb, .chk, .reg) */
static int cr_decode_stream(CrKernel *k, CrReader *r, int allow_ops,
                            uint32_t **out_tm_pool, uint32_t *out_n_tm,
                            CrStep *out_last_step, uint32_t *out_n_ops) {
    uint32_t n_records = 0u, rec_i;
    uint32_t *ty_pool = NULL, n_ty = 0u, cap_ty = 0u;
    uint32_t *tm_pool = NULL, n_tm = 0u, cap_tm = 0u;
    CrStep   *steps   = NULL;
    uint32_t  n_ops   = 0u, cap_ops = 0u;
    CrHypPool hyps;
    uint8_t   last_was_op = 0u;
    int rc = CR_OK;

    memset(&hyps, 0, sizeof(hyps));
    if (rd_u32(r, &n_records) != CR_OK) return CR_ERR_DECODE;
    if (n_records > CR_MAX_RECORDS) return CR_ERR_LIMIT;

    for (rec_i = 0; rec_i < n_records; rec_i++) {
        uint8_t tag;
        if (rd_u8(r, &tag) != CR_OK) { rc = CR_ERR_DECODE; goto cleanup; }

        if (tag == CR_TAG_TY_VAR) {
            uint16_t vid;
            uint32_t tid;
            last_was_op = 0u;
            if (rd_u16(r, &vid) != CR_OK) { rc = CR_ERR_DECODE; goto cleanup; }
            rc = cr_intern_ty_var(k, vid, &tid);
            if (rc != CR_OK) goto cleanup;
            if (n_ty == cap_ty) {
                cap_ty = cap_ty ? cap_ty * 2u : 128u;
                ty_pool = (uint32_t *)realloc(ty_pool, (size_t)cap_ty * sizeof(uint32_t));
                if (!ty_pool) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            ty_pool[n_ty++] = tid;
        } else if (tag == CR_TAG_TY_APP) {
            uint32_t ctor_ext, ctor_idx, tid, args[CR_MAX_TY_ARITY], i;
            uint16_t arity;
            last_was_op = 0u;
            if (rd_u32(r, &ctor_ext) != CR_OK || rd_u16(r, &arity) != CR_OK) {
                rc = CR_ERR_DECODE; goto cleanup;
            }
            if (arity > CR_MAX_TY_ARITY) { rc = CR_ERR_LIMIT; goto cleanup; }
            for (i = 0; i < arity; i++) {
                uint32_t pidx;
                if (rd_u32(r, &pidx) != CR_OK || pidx >= n_ty) { rc = CR_ERR_DECODE; goto cleanup; }
                args[i] = ty_pool[pidx];
            }
            ctor_idx = cr_find_ctor(k, ctor_ext);
            if (ctor_idx == CR_NONE_IDX) { rc = CR_ERR_UNKNOWN; goto cleanup; }
            rc = cr_intern_ty_app(k, ctor_idx, args, arity, &tid);
            if (rc != CR_OK) goto cleanup;
            if (n_ty == cap_ty) {
                cap_ty = cap_ty ? cap_ty * 2u : 128u;
                ty_pool = (uint32_t *)realloc(ty_pool, (size_t)cap_ty * sizeof(uint32_t));
                if (!ty_pool) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            ty_pool[n_ty++] = tid;
        } else if (tag == CR_TAG_TM_BVAR || tag == CR_TAG_TM_FVAR) {
            uint32_t val, ty_pidx, tm_id;
            last_was_op = 0u;
            if (rd_u32(r, &val) != CR_OK || rd_u32(r, &ty_pidx) != CR_OK || ty_pidx >= n_ty) {
                rc = CR_ERR_DECODE; goto cleanup;
            }
            rc = (tag == CR_TAG_TM_BVAR)
                     ? cr_intern_bvar(k, val, ty_pool[ty_pidx], &tm_id)
                     : cr_intern_fvar(k, val, ty_pool[ty_pidx], &tm_id);
            if (rc != CR_OK) goto cleanup;
            if (n_tm == cap_tm) {
                cap_tm = cap_tm ? cap_tm * 2u : 256u;
                tm_pool = (uint32_t *)realloc(tm_pool, (size_t)cap_tm * sizeof(uint32_t));
                if (!tm_pool) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            tm_pool[n_tm++] = tm_id;
        } else if (tag == CR_TAG_TM_CONST) {
            uint32_t c_ext, c_idx, tm_id, args[CR_MAX_TY_ARITY], i;
            uint16_t arity;
            last_was_op = 0u;
            if (rd_u32(r, &c_ext) != CR_OK || rd_u16(r, &arity) != CR_OK) {
                rc = CR_ERR_DECODE; goto cleanup;
            }
            if (arity > CR_MAX_TY_ARITY) { rc = CR_ERR_LIMIT; goto cleanup; }
            for (i = 0; i < arity; i++) {
                uint32_t pidx;
                if (rd_u32(r, &pidx) != CR_OK || pidx >= n_ty) { rc = CR_ERR_DECODE; goto cleanup; }
                args[i] = ty_pool[pidx];
            }
            c_idx = cr_find_const(k, c_ext);
            if (c_idx == CR_NONE_IDX) { rc = CR_ERR_UNKNOWN; goto cleanup; }
            rc = cr_intern_const(k, c_idx, args, arity, &tm_id);
            if (rc != CR_OK) goto cleanup;
            if (n_tm == cap_tm) {
                cap_tm = cap_tm ? cap_tm * 2u : 256u;
                tm_pool = (uint32_t *)realloc(tm_pool, (size_t)cap_tm * sizeof(uint32_t));
                if (!tm_pool) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            tm_pool[n_tm++] = tm_id;
        } else if (tag == CR_TAG_TM_APP) {
            uint32_t fi, ai, tm_id;
            last_was_op = 0u;
            if (rd_u32(r, &fi) != CR_OK || rd_u32(r, &ai) != CR_OK || fi >= n_tm || ai >= n_tm) {
                rc = CR_ERR_DECODE; goto cleanup;
            }
            rc = cr_intern_app(k, tm_pool[fi], tm_pool[ai], &tm_id);
            if (rc != CR_OK) goto cleanup;
            if (n_tm == cap_tm) {
                cap_tm = cap_tm ? cap_tm * 2u : 256u;
                tm_pool = (uint32_t *)realloc(tm_pool, (size_t)cap_tm * sizeof(uint32_t));
                if (!tm_pool) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            tm_pool[n_tm++] = tm_id;
        } else if (tag == CR_TAG_TM_ABS) {
            uint32_t di, bi, tm_id;
            last_was_op = 0u;
            if (rd_u32(r, &di) != CR_OK || rd_u32(r, &bi) != CR_OK || di >= n_ty || bi >= n_tm) {
                rc = CR_ERR_DECODE; goto cleanup;
            }
            rc = cr_intern_abs(k, ty_pool[di], tm_pool[bi], &tm_id);
            if (rc != CR_OK) goto cleanup;
            if (n_tm == cap_tm) {
                cap_tm = cap_tm ? cap_tm * 2u : 256u;
                tm_pool = (uint32_t *)realloc(tm_pool, (size_t)cap_tm * sizeof(uint32_t));
                if (!tm_pool) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            tm_pool[n_tm++] = tm_id;
        } else if (allow_ops && tag >= 0x20u && tag <= 0x2Du) {
            uint8_t op = (uint8_t)(tag - 0x20u);
            CrStep st;
            memset(&st, 0, sizeof(st));
            last_was_op = 1u;
            if (n_ops >= CR_MAX_PROOF_OPS) { rc = CR_ERR_LIMIT; goto cleanup; }

            if (op == 0u) { /* REFL(t) */
                uint32_t ti, t;
                if (rd_u32(r, &ti) != CR_OK || ti >= n_tm) { rc = CR_ERR_DECODE; goto cleanup; }
                t = tm_pool[ti];
                if (k->terms[t].bvar_depth != 0u) { rc = CR_ERR_RULE; goto cleanup; }
                rc = cr_mk_eq(k, k->terms[t].ty, t, t, &st.concl);
                if (rc != CR_OK) goto cleanup;
            } else if (op == 1u) { /* TRANS(s1, s2) */
                uint32_t s1, s2, a, b, b2, c;
                if (rd_u32(r, &s1) != CR_OK || rd_u32(r, &s2) != CR_OK || s1 >= n_ops || s2 >= n_ops) {
                    rc = CR_ERR_DECODE; goto cleanup;
                }
                if (!cr_split_eq(k, steps[s1].concl, &a, &b) ||
                    !cr_split_eq(k, steps[s2].concl, &b2, &c) || b != b2) {
                    rc = CR_ERR_RULE; goto cleanup;
                }
                rc = cr_mk_eq(k, k->terms[a].ty, a, c, &st.concl);
                if (rc != CR_OK) goto cleanup;
                rc = hyps_union(&hyps, steps[s1].hyp_off, steps[s1].hyp_len,
                                steps[s2].hyp_off, steps[s2].hyp_len, &st.hyp_off, &st.hyp_len);
                if (rc != CR_OK) goto cleanup;
                st.axioms = steps[s1].axioms | steps[s2].axioms;
            } else if (op == 2u) { /* MK_COMB(s1, s2) */
                uint32_t s1, s2, f, g, x, y, fx, gy;
                if (rd_u32(r, &s1) != CR_OK || rd_u32(r, &s2) != CR_OK || s1 >= n_ops || s2 >= n_ops) {
                    rc = CR_ERR_DECODE; goto cleanup;
                }
                if (!cr_split_eq(k, steps[s1].concl, &f, &g) ||
                    !cr_split_eq(k, steps[s2].concl, &x, &y)) {
                    rc = CR_ERR_RULE; goto cleanup;
                }
                rc = cr_intern_app(k, f, x, &fx); if (rc != CR_OK) goto cleanup;
                rc = cr_intern_app(k, g, y, &gy); if (rc != CR_OK) goto cleanup;
                rc = cr_mk_eq(k, k->terms[fx].ty, fx, gy, &st.concl);
                if (rc != CR_OK) goto cleanup;
                rc = hyps_union(&hyps, steps[s1].hyp_off, steps[s1].hyp_len,
                                steps[s2].hyp_off, steps[s2].hyp_len, &st.hyp_off, &st.hyp_len);
                if (rc != CR_OK) goto cleanup;
                st.axioms = steps[s1].axioms | steps[s2].axioms;
            } else if (op == 3u) { /* ABS(fvar_id, ty, s) */
                uint32_t vid, tyi, si, ty, l, rr, al, ar, lam_l, lam_r, j;
                if (rd_u32(r, &vid) != CR_OK || rd_u32(r, &tyi) != CR_OK ||
                    rd_u32(r, &si) != CR_OK || tyi >= n_ty || si >= n_ops) {
                    rc = CR_ERR_DECODE; goto cleanup;
                }
                ty = ty_pool[tyi];
                if (!cr_split_eq(k, steps[si].concl, &l, &rr)) { rc = CR_ERR_RULE; goto cleanup; }
                for (j = 0; j < steps[si].hyp_len; j++) {
                    int found = 0;
                    rc = cr_has_free_var(k, hyps.data[steps[si].hyp_off + j], vid, ty, &found);
                    if (rc != CR_OK) goto cleanup;
                    if (found) { rc = CR_ERR_RULE; goto cleanup; }
                }
                rc = cr_abstract_fvar(k, l, vid, ty, &al);  if (rc != CR_OK) goto cleanup;
                rc = cr_abstract_fvar(k, rr, vid, ty, &ar); if (rc != CR_OK) goto cleanup;
                rc = cr_intern_abs(k, ty, al, &lam_l);      if (rc != CR_OK) goto cleanup;
                rc = cr_intern_abs(k, ty, ar, &lam_r);      if (rc != CR_OK) goto cleanup;
                rc = cr_mk_eq(k, k->terms[lam_l].ty, lam_l, lam_r, &st.concl);
                if (rc != CR_OK) goto cleanup;
                st.hyp_off = steps[si].hyp_off;
                st.hyp_len = steps[si].hyp_len;
                st.axioms  = steps[si].axioms;
            } else if (op == 4u) { /* BETA(abs_t, arg) */
                uint32_t absi, argi, abs_t, arg, lhs, rhs;
                if (rd_u32(r, &absi) != CR_OK || rd_u32(r, &argi) != CR_OK ||
                    absi >= n_tm || argi >= n_tm) {
                    rc = CR_ERR_DECODE; goto cleanup;
                }
                abs_t = tm_pool[absi];
                arg   = tm_pool[argi];
                if (k->terms[abs_t].bvar_depth != 0u || k->terms[arg].bvar_depth != 0u ||
                    k->terms[abs_t].tag != CR_TAG_TM_ABS) {
                    rc = CR_ERR_RULE; goto cleanup;
                }
                if (k->terms[arg].ty != k->terms[abs_t].a) { rc = CR_ERR_TYPE; goto cleanup; }
                rc = cr_intern_app(k, abs_t, arg, &lhs);
                if (rc != CR_OK) goto cleanup;
                rc = cr_inst_bvar(k, k->terms[abs_t].b, arg, &rhs);
                if (rc != CR_OK) goto cleanup;
                rc = cr_mk_eq(k, k->terms[lhs].ty, lhs, rhs, &st.concl);
                if (rc != CR_OK) goto cleanup;
            } else if (op == 5u) { /* ASSUME(p) */
                uint32_t pi, p;
                if (rd_u32(r, &pi) != CR_OK || pi >= n_tm) { rc = CR_ERR_DECODE; goto cleanup; }
                p = tm_pool[pi];
                if (k->terms[p].bvar_depth != 0u) { rc = CR_ERR_RULE; goto cleanup; }
                if (k->terms[p].ty != k->ty_bool) { rc = CR_ERR_TYPE; goto cleanup; }
                rc = hyps_reserve(&hyps, 1u);
                if (rc != CR_OK) goto cleanup;
                st.hyp_off = hyps.len;
                st.hyp_len = 1u;
                hyps.data[hyps.len++] = p;
                st.concl = p;
            } else if (op == 6u) { /* EQ_MP(s_eq, s_p) */
                uint32_t seq, sp_i, p, q;
                if (rd_u32(r, &seq) != CR_OK || rd_u32(r, &sp_i) != CR_OK ||
                    seq >= n_ops || sp_i >= n_ops) {
                    rc = CR_ERR_DECODE; goto cleanup;
                }
                if (!cr_split_eq(k, steps[seq].concl, &p, &q) || steps[sp_i].concl != p) {
                    rc = CR_ERR_RULE; goto cleanup;
                }
                rc = hyps_union(&hyps, steps[seq].hyp_off, steps[seq].hyp_len,
                                steps[sp_i].hyp_off, steps[sp_i].hyp_len, &st.hyp_off, &st.hyp_len);
                if (rc != CR_OK) goto cleanup;
                st.concl = q;
                st.axioms = steps[seq].axioms | steps[sp_i].axioms;
            } else if (op == 7u) { /* DEDUCT_ANTISYM(s1, s2) */
                uint32_t s1, s2;
                if (rd_u32(r, &s1) != CR_OK || rd_u32(r, &s2) != CR_OK ||
                    s1 >= n_ops || s2 >= n_ops) {
                    rc = CR_ERR_DECODE; goto cleanup;
                }
                rc = hyps_deduct(&hyps,
                                 steps[s1].hyp_off, steps[s1].hyp_len, steps[s2].concl,
                                 steps[s2].hyp_off, steps[s2].hyp_len, steps[s1].concl,
                                 &st.hyp_off, &st.hyp_len);
                if (rc != CR_OK) goto cleanup;
                rc = cr_mk_eq(k, k->ty_bool, steps[s1].concl, steps[s2].concl, &st.concl);
                if (rc != CR_OK) goto cleanup;
                st.axioms = steps[s1].axioms | steps[s2].axioms;
            } else if (op == 8u) { /* INST_TYPE(n, n*(u16,u32), s) */
                uint32_t n, si, j;
                CrTySubstEntry *map = NULL;
                if (rd_u32(r, &n) != CR_OK) { rc = CR_ERR_DECODE; goto cleanup; }
                if (n > CR_MAX_SUBST_LEN) { rc = CR_ERR_LIMIT; goto cleanup; }
                if (n > 0u) {
                    map = (CrTySubstEntry *)malloc((size_t)n * sizeof(CrTySubstEntry));
                    if (!map) { rc = CR_ERR_LIMIT; goto cleanup; }
                    for (j = 0; j < n; j++) {
                        uint16_t v;
                        uint32_t tyi;
                        if (rd_u16(r, &v) != CR_OK || rd_u32(r, &tyi) != CR_OK || tyi >= n_ty) {
                            free(map); rc = CR_ERR_DECODE; goto cleanup;
                        }
                        map[j].var = v;
                        map[j].ty  = ty_pool[tyi];
                    }
                    qsort(map, n, sizeof(CrTySubstEntry), cmp_ty_subst);
                    for (j = 1u; j < n; j++) {
                        if (map[j].var == map[j - 1u].var) {
                            free(map); rc = CR_ERR_DUPLICATE; goto cleanup;
                        }
                    }
                }
                if (rd_u32(r, &si) != CR_OK || si >= n_ops) {
                    free(map); rc = CR_ERR_DECODE; goto cleanup;
                }
                rc = cr_subst_type_in_term(k, steps[si].concl, map, n, &st.concl);
                if (rc != CR_OK) { free(map); goto cleanup; }
                st.axioms = steps[si].axioms;
                if (steps[si].hyp_len > 0u) {
                    uint32_t start = hyps.len;
                    rc = hyps_reserve(&hyps, steps[si].hyp_len);
                    if (rc != CR_OK) { free(map); goto cleanup; }
                    for (j = 0; j < steps[si].hyp_len; j++) {
                        uint32_t nh;
                        rc = cr_subst_type_in_term(k, hyps.data[steps[si].hyp_off + j], map, n, &nh);
                        if (rc != CR_OK) { free(map); goto cleanup; }
                        hyps.data[hyps.len++] = nh;
                    }
                    st.hyp_off = start;
                    hyps_sort_dedup(&hyps, start, &st.hyp_len);
                }
                free(map);
            } else if (op == 9u) { /* INST_TERM(n, n*(u32 id, u32 ty, u32 t), s) */
                uint32_t n, si, j;
                CrTmSubstEntry *map = NULL;
                if (rd_u32(r, &n) != CR_OK) { rc = CR_ERR_DECODE; goto cleanup; }
                if (n > CR_MAX_SUBST_LEN) { rc = CR_ERR_LIMIT; goto cleanup; }
                if (n > 0u) {
                    map = (CrTmSubstEntry *)malloc((size_t)n * sizeof(CrTmSubstEntry));
                    if (!map) { rc = CR_ERR_LIMIT; goto cleanup; }
                    for (j = 0; j < n; j++) {
                        uint32_t id, tyi, ti;
                        if (rd_u32(r, &id) != CR_OK || rd_u32(r, &tyi) != CR_OK ||
                            rd_u32(r, &ti) != CR_OK || tyi >= n_ty || ti >= n_tm) {
                            free(map); rc = CR_ERR_DECODE; goto cleanup;
                        }
                        if (k->terms[tm_pool[ti]].bvar_depth != 0u) {
                            free(map); rc = CR_ERR_RULE; goto cleanup;
                        }
                        if (k->terms[tm_pool[ti]].ty != ty_pool[tyi]) {
                            free(map); rc = CR_ERR_TYPE; goto cleanup;
                        }
                        map[j].id   = id;
                        map[j].ty   = ty_pool[tyi];
                        map[j].repl = tm_pool[ti];
                    }
                    qsort(map, n, sizeof(CrTmSubstEntry), cmp_tm_subst);
                    for (j = 1u; j < n; j++) {
                        if (map[j].id == map[j - 1u].id && map[j].ty == map[j - 1u].ty) {
                            free(map); rc = CR_ERR_DUPLICATE; goto cleanup;
                        }
                    }
                }
                if (rd_u32(r, &si) != CR_OK || si >= n_ops) {
                    free(map); rc = CR_ERR_DECODE; goto cleanup;
                }
                rc = cr_subst_fvar_in_term(k, steps[si].concl, map, n, &st.concl);
                if (rc != CR_OK) { free(map); goto cleanup; }
                st.axioms = steps[si].axioms;
                if (steps[si].hyp_len > 0u) {
                    uint32_t start = hyps.len;
                    rc = hyps_reserve(&hyps, steps[si].hyp_len);
                    if (rc != CR_OK) { free(map); goto cleanup; }
                    for (j = 0; j < steps[si].hyp_len; j++) {
                        uint32_t nh;
                        rc = cr_subst_fvar_in_term(k, hyps.data[steps[si].hyp_off + j], map, n, &nh);
                        if (rc != CR_OK) { free(map); goto cleanup; }
                        hyps.data[hyps.len++] = nh;
                    }
                    st.hyp_off = start;
                    hyps_sort_dedup(&hyps, start, &st.hyp_len);
                }
                free(map);
            } else if (op == 10u) { /* DEF_CONST(ext_id, arity, rhs) */
                uint32_t ext_id, rhsi, rhs, c_idx, lhs, def_eq, j;
                uint16_t arity;
                uint32_t tvars[CR_MAX_TY_ARITY];
                CrConst ce;
                if (rd_u32(r, &ext_id) != CR_OK || rd_u16(r, &arity) != CR_OK ||
                    rd_u32(r, &rhsi) != CR_OK || rhsi >= n_tm) {
                    rc = CR_ERR_DECODE; goto cleanup;
                }
                if (arity > CR_MAX_TY_ARITY) { rc = CR_ERR_LIMIT; goto cleanup; }
                if (cr_find_const(k, ext_id) != CR_NONE_IDX) { rc = CR_ERR_DUPLICATE; goto cleanup; }
                rhs = tm_pool[rhsi];
                if (k->terms[rhs].bvar_depth != 0u || k->terms[rhs].has_fvar) {
                    rc = CR_ERR_RULE; goto cleanup;
                }
                if (k->terms[rhs].max_tyvar >= (int32_t)arity ||
                    k->types[k->terms[rhs].ty].max_tyvar >= (int32_t)arity) {
                    rc = CR_ERR_RULE; goto cleanup;
                }
                ce.ext_id = ext_id;
                ce.arity  = arity;
                ce.kind   = 1u;
                ce.ty     = k->terms[rhs].ty;
                ce.rhs    = rhs;
                ce.owner  = CR_NONE_IDX;
                rc = cr_add_const(k, &ce, &c_idx);
                if (rc != CR_OK) goto cleanup;
                for (j = 0; j < arity; j++) {
                    rc = cr_intern_ty_var(k, (uint16_t)j, &tvars[j]);
                    if (rc != CR_OK) goto cleanup;
                }
                rc = cr_intern_const(k, c_idx, tvars, arity, &lhs);
                if (rc != CR_OK) goto cleanup;
                rc = cr_mk_eq(k, k->terms[rhs].ty, lhs, rhs, &def_eq);
                if (rc != CR_OK) goto cleanup;
                rc = cr_insert_thm(k, def_eq, 0u, NULL, NULL);
                if (rc != CR_OK) goto cleanup;
                st.concl = def_eq;
                st.axioms = 0u;
            } else if (op == 11u) { /* DEF_TYPE(ty_ext, arity, abs_ext, rep_ext, s_wit) */
                uint32_t ty_ext, abs_ext, rep_ext, swit, P, ty_R, ty_b, ctor_idx, abs_idx, rep_idx;
                uint32_t Tn, ty_abs, ty_rep, abs_c, rep_c, j;
                uint32_t bv_tn, rep_bv, abs_rep_bv, lam1, lam2, ty_tn_tn, abs_rep;
                uint32_t bv_r, p_bv, abs_bv, rep_abs_bv, eq_r, lam3, lam4, ty_r_b, rep_abs;
                uint32_t abs_rep_thm_idx, rep_abs_thm_idx;
                uint16_t arity;
                uint32_t tvars[CR_MAX_TY_ARITY];
                CrCtor ct;
                CrConst ca, cr_c;
                if (rd_u32(r, &ty_ext) != CR_OK || rd_u16(r, &arity) != CR_OK ||
                    rd_u32(r, &abs_ext) != CR_OK || rd_u32(r, &rep_ext) != CR_OK ||
                    rd_u32(r, &swit) != CR_OK || swit >= n_ops) {
                    rc = CR_ERR_DECODE; goto cleanup;
                }
                if (arity > CR_MAX_TY_ARITY) { rc = CR_ERR_LIMIT; goto cleanup; }
                if (cr_find_ctor(k, ty_ext) != CR_NONE_IDX ||
                    cr_find_const(k, abs_ext) != CR_NONE_IDX ||
                    cr_find_const(k, rep_ext) != CR_NONE_IDX ||
                    abs_ext == rep_ext) {
                    rc = CR_ERR_DUPLICATE; goto cleanup;
                }
                if (steps[swit].hyp_len != 0u) { rc = CR_ERR_RULE; goto cleanup; }
                if (k->terms[steps[swit].concl].tag != CR_TAG_TM_APP) { rc = CR_ERR_RULE; goto cleanup; }
                P = k->terms[steps[swit].concl].a;
                if (k->terms[P].bvar_depth != 0u || k->terms[P].has_fvar) {
                    rc = CR_ERR_RULE; goto cleanup;
                }
                if (!cr_split_ty_fun(k, k->terms[P].ty, &ty_R, &ty_b) || ty_b != k->ty_bool) {
                    rc = CR_ERR_TYPE; goto cleanup;
                }
                if (k->terms[P].max_tyvar >= (int32_t)arity ||
                    k->types[ty_R].max_tyvar >= (int32_t)arity) {
                    rc = CR_ERR_RULE; goto cleanup;
                }

                memset(&ct, 0, sizeof(ct));
                ct.ext_id = ty_ext; ct.arity = arity; ct.kind = 1u;
                rc = cr_add_ctor(k, &ct, &ctor_idx); if (rc != CR_OK) goto cleanup;

                for (j = 0; j < arity; j++) {
                    rc = cr_intern_ty_var(k, (uint16_t)j, &tvars[j]);
                    if (rc != CR_OK) goto cleanup;
                }
                rc = cr_intern_ty_app(k, ctor_idx, tvars, arity, &Tn); if (rc != CR_OK) goto cleanup;
                rc = cr_intern_ty_fun(k, ty_R, Tn, &ty_abs);           if (rc != CR_OK) goto cleanup;
                rc = cr_intern_ty_fun(k, Tn, ty_R, &ty_rep);           if (rc != CR_OK) goto cleanup;

                ca.ext_id = abs_ext; ca.arity = arity; ca.kind = 2u;
                ca.ty = ty_abs; ca.rhs = CR_NONE_IDX; ca.owner = ctor_idx;
                rc = cr_add_const(k, &ca, &abs_idx); if (rc != CR_OK) goto cleanup;

                cr_c.ext_id = rep_ext; cr_c.arity = arity; cr_c.kind = 3u;
                cr_c.ty = ty_rep; cr_c.rhs = CR_NONE_IDX; cr_c.owner = ctor_idx;
                rc = cr_add_const(k, &cr_c, &rep_idx); if (rc != CR_OK) goto cleanup;

                rc = cr_intern_const(k, abs_idx, tvars, arity, &abs_c); if (rc != CR_OK) goto cleanup;
                rc = cr_intern_const(k, rep_idx, tvars, arity, &rep_c); if (rc != CR_OK) goto cleanup;

                /* abs_rep := Eq_{Tn->Tn}(Abs(Tn, abs (rep (BVar 0 Tn))), Abs(Tn, BVar 0 Tn)) */
                rc = cr_intern_bvar(k, 0u, Tn, &bv_tn);             if (rc != CR_OK) goto cleanup;
                rc = cr_intern_app(k, rep_c, bv_tn, &rep_bv);       if (rc != CR_OK) goto cleanup;
                rc = cr_intern_app(k, abs_c, rep_bv, &abs_rep_bv);  if (rc != CR_OK) goto cleanup;
                rc = cr_intern_abs(k, Tn, abs_rep_bv, &lam1);       if (rc != CR_OK) goto cleanup;
                rc = cr_intern_abs(k, Tn, bv_tn, &lam2);            if (rc != CR_OK) goto cleanup;
                rc = cr_intern_ty_fun(k, Tn, Tn, &ty_tn_tn);        if (rc != CR_OK) goto cleanup;
                rc = cr_mk_eq(k, ty_tn_tn, lam1, lam2, &abs_rep);   if (rc != CR_OK) goto cleanup;

                /* rep_abs := Eq_{R->bool}(Abs(R, P (BVar 0 R)), Abs(R, Eq_R(rep (abs (BVar 0 R)), BVar 0 R))) */
                rc = cr_intern_bvar(k, 0u, ty_R, &bv_r);            if (rc != CR_OK) goto cleanup;
                rc = cr_intern_app(k, P, bv_r, &p_bv);              if (rc != CR_OK) goto cleanup;
                rc = cr_intern_app(k, abs_c, bv_r, &abs_bv);        if (rc != CR_OK) goto cleanup;
                rc = cr_intern_app(k, rep_c, abs_bv, &rep_abs_bv);  if (rc != CR_OK) goto cleanup;
                rc = cr_mk_eq(k, ty_R, rep_abs_bv, bv_r, &eq_r);    if (rc != CR_OK) goto cleanup;
                rc = cr_intern_abs(k, ty_R, p_bv, &lam3);           if (rc != CR_OK) goto cleanup;
                rc = cr_intern_abs(k, ty_R, eq_r, &lam4);           if (rc != CR_OK) goto cleanup;
                rc = cr_intern_ty_fun(k, ty_R, k->ty_bool, &ty_r_b); if (rc != CR_OK) goto cleanup;
                rc = cr_mk_eq(k, ty_r_b, lam3, lam4, &rep_abs);     if (rc != CR_OK) goto cleanup;

                rc = cr_insert_thm(k, abs_rep, steps[swit].axioms, NULL, &abs_rep_thm_idx);
                if (rc != CR_OK) goto cleanup;
                rc = cr_insert_thm(k, rep_abs, steps[swit].axioms, NULL, &rep_abs_thm_idx);
                if (rc != CR_OK) goto cleanup;

                k->ctors[ctor_idx].abs_idx     = abs_idx;
                k->ctors[ctor_idx].rep_idx     = rep_idx;
                k->ctors[ctor_idx].abs_rep_thm = abs_rep_thm_idx;
                k->ctors[ctor_idx].rep_abs_thm = rep_abs_thm_idx;

                st.concl  = abs_rep;
                st.axioms = steps[swit].axioms;
            } else if (op == 12u) { /* AXIOM(k) */
                uint8_t ax_k;
                if (rd_u8(r, &ax_k) != CR_OK) { rc = CR_ERR_DECODE; goto cleanup; }
                rc = cr_build_axiom(k, ax_k, &st.concl, &st.axioms);
                if (rc != CR_OK) goto cleanup;
            } else { /* op == 13u: REF_THM(d[128]) */
                CrDigest d;
                uint32_t tidx;
                if (rd_bytes(r, d.b, 128u) != CR_OK) { rc = CR_ERR_DECODE; goto cleanup; }
                tidx = cr_find_thm(k, &d);
                if (tidx == CR_NONE_IDX) { rc = CR_ERR_UNKNOWN; goto cleanup; }
                st.concl  = k->thms[tidx].concl;
                st.axioms = k->thms[tidx].axioms;
            }

            if (n_ops == cap_ops) {
                cap_ops = cap_ops ? cap_ops * 2u : 128u;
                steps = (CrStep *)realloc(steps, (size_t)cap_ops * sizeof(CrStep));
                if (!steps) { rc = CR_ERR_LIMIT; goto cleanup; }
            }
            steps[n_ops++] = st;
        } else {
            rc = CR_ERR_DECODE;
            goto cleanup;
        }
    }

    if (allow_ops) {
        if (n_ops == 0u || !last_was_op) { rc = CR_ERR_DECODE; goto cleanup; }
        *out_last_step = steps[n_ops - 1u];
        *out_n_ops = n_ops;
    } else {
        *out_tm_pool = tm_pool;
        *out_n_tm = n_tm;
        tm_pool = NULL; /* transferred to caller */
    }

cleanup:
    free(ty_pool);
    free(tm_pool);
    free(steps);
    free(hyps.data);
    return rc;
}

/* Shared reflection execution for .chk admission and .reg witness (§3.4, §3.6) */
static int cr_reflect_run(CrKernel *k, uint32_t chk_idx,
                          const CrDigest *used, uint32_t n_used,
                          uint32_t claim, const uint8_t *cert, uint32_t cert_len,
                          uint64_t fuel, uint32_t *out_vm_status) {
    uint32_t ctx_concls[CR_MAX_CHK_REFS];
    uint32_t i, claim_len = 0u, env_len;
    CrDigest claim_hash;
    int rc;

    if (fuel > CR_MAX_CHK_FUEL || n_used > CR_MAX_CHK_REFS) return CR_ERR_LIMIT;
    for (i = 0; i < n_used; i++) {
        uint32_t tidx = cr_find_thm(k, &used[i]);
        if (tidx == CR_NONE_IDX) return CR_ERR_UNKNOWN;
        ctx_concls[i] = k->thms[tidx].concl;
    }
    if (k->terms[claim].bvar_depth != 0u) return CR_ERR_RULE;
    if (k->terms[claim].ty != k->ty_bool) return CR_ERR_TYPE;

    rc = cr_thm_digest(k, claim, &claim_hash);
    if (rc != CR_OK) return rc;

    /* Rule 2.4: clear dirty prefix before packing */
    if (k->mem_hi > 0u) {
        memset(k->vm_mem, 0, k->mem_hi);
        k->mem_hi = 0u;
    }

    rc = cr_encode_pkg(k, ctx_concls, n_used, claim,
                       k->vm_mem + 136u, CR_MAX_CHK_ENV - 136u, &claim_len);
    if (rc != CR_OK) return rc;

    if (cert_len > CR_MAX_CHK_ENV - 136u - claim_len) return CR_ERR_LIMIT;
    if (cert_len > 0u) {
        memcpy(k->vm_mem + 136u + claim_len, cert, cert_len);
    }
    memcpy(k->vm_mem, claim_hash.b, 128u);
    wr_le32(k->vm_mem + 128u, claim_len);
    wr_le32(k->vm_mem + 132u, cert_len);

    env_len = 136u + claim_len + cert_len;
    k->mem_hi = env_len;

    {
        const CrChecker *chk = &k->checkers[chk_idx];
        uint32_t st = cr_vm_run(k->chk_code + chk->code_off, chk->n_instrs,
                                k->vm_mem, env_len, fuel, &k->mem_hi, &k->last_vm);
        *out_vm_status = st;
    }
    return CR_OK;
}

static void cr_ledger_build_record(uint8_t rec[CR_LEDGER_REC_BYTES],
                                   uint64_t entry_id, uint8_t kind,
                                   const CrDigest *blob_d, const CrDigest *res_d) {
    memcpy(rec, "LDG2", 4u);
    wr_le64(rec + 4u, entry_id);
    rec[12] = kind;
    rec[13] = 0u; rec[14] = 0u; rec[15] = 0u;
    memcpy(rec + 16u, blob_d->b, 128u);
    memcpy(rec + 144u, res_d->b, 128u);
}

static void cr_ledger_advance(CrKernel *k, const uint8_t rec[CR_LEDGER_REC_BYTES]) {
    CrHashV2 h;
    cr_hv2_init(&h, "WRELA-V2-LEDGER\0", 16u);
    cr_hv2_update(&h, k->tip.b, 128u);
    cr_hv2_update(&h, rec, CR_LEDGER_REC_BYTES);
    cr_hv2_final(&h, &k->tip);
    k->n_entries++;
}

/* Internal apply functions (no ledger advance; caller commits or rolls back) */
static int cr_apply_holb(CrKernel *k, const uint8_t *blob, uint32_t len, CrDigest *res_out) {
    CrReader r;
    CrStep last_step;
    uint32_t n_ops = 0u;
    int rc;

    if (len > CR_MAX_BLOB_BYTES) return CR_ERR_LIMIT;
    r.p = blob; r.len = len; r.pos = 0u;
    if (rd_header(&r, "HOLB") != CR_OK) return CR_ERR_DECODE;
    rc = cr_decode_stream(k, &r, 1, NULL, NULL, &last_step, &n_ops);
    if (rc != CR_OK) return rc;
    if (r.pos != r.len) return CR_ERR_DECODE;
    if (last_step.hyp_len != 0u) return CR_ERR_RULE;
    return cr_insert_thm(k, last_step.concl, last_step.axioms, res_out, NULL);
}

static int cr_apply_chk(CrKernel *k, const uint8_t *blob, uint32_t len, CrDigest *res_out) {
    CrReader r;
    CrDigest chk_hash;
    CrDigest used[CR_MAX_CHK_REFS];
    uint64_t fuel = 0u;
    uint32_t n_used = 0u, claim_idx = 0u, cert_len = 0u, chk_idx, i, vm_st = 0u;
    uint32_t *tm_pool = NULL, n_tm = 0u;
    const uint8_t *cert;
    int rc;

    if (len > CR_MAX_BLOB_BYTES) return CR_ERR_LIMIT;
    r.p = blob; r.len = len; r.pos = 0u;
    if (rd_header(&r, "CHKA") != CR_OK) return CR_ERR_DECODE;
    if (rd_bytes(&r, chk_hash.b, 128u) != CR_OK ||
        rd_u64(&r, &fuel) != CR_OK ||
        rd_u32(&r, &n_used) != CR_OK) return CR_ERR_DECODE;
    if (fuel > CR_MAX_CHK_FUEL || n_used > CR_MAX_CHK_REFS) return CR_ERR_LIMIT;
    for (i = 0; i < n_used; i++) {
        if (rd_bytes(&r, used[i].b, 128u) != CR_OK) return CR_ERR_DECODE;
    }

    rc = cr_decode_stream(k, &r, 0, &tm_pool, &n_tm, NULL, NULL);
    if (rc != CR_OK) return rc;

    if (rd_u32(&r, &claim_idx) != CR_OK || rd_u32(&r, &cert_len) != CR_OK) {
        free(tm_pool); return CR_ERR_DECODE;
    }
    if (r.len - r.pos != cert_len || claim_idx >= n_tm) {
        free(tm_pool); return CR_ERR_DECODE;
    }
    cert = r.p + r.pos;

    chk_idx = cr_find_checker(k, &chk_hash);
    if (chk_idx == CR_NONE_IDX) { free(tm_pool); return CR_ERR_UNKNOWN; }

    rc = cr_reflect_run(k, chk_idx, used, n_used, tm_pool[claim_idx], cert, cert_len, fuel, &vm_st);
    if (rc != CR_OK) { free(tm_pool); return rc; }
    if (vm_st != CR_VM_ACCEPT) { free(tm_pool); return CR_ERR_REJECT; }

    rc = cr_insert_thm(k, tm_pool[claim_idx], CR_ALLOWED_AXIOMS, res_out, NULL);
    free(tm_pool);
    return rc;
}

static int cr_apply_reg(CrKernel *k, const uint8_t *blob, uint32_t len, CrDigest *res_out) {
    CrReader r;
    uint32_t n_instrs = 0u, code_bytes, w_n_used = 0u, w_claim_idx = 0u, w_cert_len = 0u;
    uint64_t w_fuel = 0u;
    const uint8_t *code, *w_cert;
    CrDigest chk_hash, sound_thm, dg_digest;
    CrDigest w_used[CR_MAX_CHK_REFS];
    uint32_t *tm_pool = NULL, n_tm = 0u;
    uint32_t existing, sound_idx, s_expected = 0u, chk_idx, vm_st = 0u, i;
    int rc;

    if (len > CR_MAX_BLOB_BYTES) return CR_ERR_LIMIT;
    r.p = blob; r.len = len; r.pos = 0u;
    if (rd_header(&r, "CHKR") != CR_OK) return CR_ERR_DECODE;
    if (rd_u32(&r, &n_instrs) != CR_OK) return CR_ERR_DECODE;
    if (n_instrs == 0u) return CR_ERR_DECODE;
    if (n_instrs > CR_MAX_CHK_INSTRS) return CR_ERR_LIMIT;
    code_bytes = n_instrs * 4u;
    if (r.len - r.pos < code_bytes) return CR_ERR_DECODE;
    code = r.p + r.pos;
    r.pos += code_bytes;

    if (rd_bytes(&r, sound_thm.b, 128u) != CR_OK ||
        rd_u64(&r, &w_fuel) != CR_OK ||
        rd_u32(&r, &w_n_used) != CR_OK) return CR_ERR_DECODE;
    if (w_fuel > CR_MAX_CHK_FUEL || w_n_used > CR_MAX_CHK_REFS) return CR_ERR_LIMIT;
    for (i = 0; i < w_n_used; i++) {
        if (rd_bytes(&r, w_used[i].b, 128u) != CR_OK) return CR_ERR_DECODE;
    }

    rc = cr_decode_stream(k, &r, 0, &tm_pool, &n_tm, NULL, NULL);
    if (rc != CR_OK) return rc;

    if (rd_u32(&r, &w_claim_idx) != CR_OK || rd_u32(&r, &w_cert_len) != CR_OK) {
        free(tm_pool); return CR_ERR_DECODE;
    }
    if (r.len - r.pos != w_cert_len || w_claim_idx >= n_tm) {
        free(tm_pool); return CR_ERR_DECODE;
    }
    w_cert = r.p + r.pos;

    /* Step 1: checker_hash + §4.6.2 bytecode collision guard */
    {
        CrHashV2 h;
        uint8_t nbuf[4];
        wr_le32(nbuf, n_instrs);
        cr_hv2_init(&h, "WRELA-V2-PROG\0", 14u);
        cr_hv2_update(&h, nbuf, 4u);
        cr_hv2_update(&h, code, code_bytes);
        cr_hv2_final(&h, &chk_hash);
    }

    existing = cr_find_checker(k, &chk_hash);
    if (existing != CR_NONE_IDX) {
        const CrChecker *ex = &k->checkers[existing];
        if (ex->n_instrs != n_instrs ||
            memcmp(k->chk_code + ex->code_off, code, code_bytes) != 0) {
            free(tm_pool);
            return CR_ERR_HASH_COLLISION;
        }
        *res_out = chk_hash;
        free(tm_pool);
        return CR_OK;
    }

    /* Step 2: lookup sound_thm */
    sound_idx = cr_find_thm(k, &sound_thm);
    if (sound_idx == CR_NONE_IDX) { free(tm_pool); return CR_ERR_UNKNOWN; }

    /* Step 3: verify pinned roots + PIN_REFLECT_DEFGRAPH */
    rc = cr_defgraph_digest(k, &dg_digest);
    if (rc != CR_OK) { free(tm_pool); return rc; }
    {
        const CrDigest *expected_pin = &k->pin_defgraph;
#ifdef HOLW_CLEANROOM_TEST_HOOKS
        if (g_cr_test_override_pin) expected_pin = &g_cr_test_pin_override;
#endif
        if (memcmp(dg_digest.b, expected_pin->b, 128u) != 0) {
            free(tm_pool);
            return CR_ERR_PIN;
        }
    }

    /* Step 4: build S_expected and check single TermId equality */
    rc = cr_build_soundness_template(k, code, n_instrs, &s_expected);
    if (rc != CR_OK) { free(tm_pool); return rc; }
    if (k->thms[sound_idx].concl != s_expected) {
        free(tm_pool);
        return CR_ERR_SHAPE;
    }

    /* Step 5: stage checker entry & run operational non-vacuity witness */
    if (k->n_checkers >= CR_CAP_CHECKERS ||
        k->n_chk_code > CR_CAP_CHK_CODE - code_bytes) {
        free(tm_pool);
        return CR_ERR_LIMIT;
    }
    if (k->n_checkers == k->cap_checkers) {
        uint32_t nc = k->cap_checkers ? k->cap_checkers * 2u : 32u;
        CrChecker *p = (CrChecker *)realloc(k->checkers, (size_t)nc * sizeof(CrChecker));
        if (!p) { free(tm_pool); return CR_ERR_LIMIT; }
        k->checkers = p; k->cap_checkers = nc;
    }
    if (ht_ensure_entry(&k->ht_checkers, k->n_checkers, k->cap_checkers) != CR_OK) {
        free(tm_pool); return CR_ERR_LIMIT;
    }
    if (k->n_chk_code + code_bytes > k->cap_chk_code) {
        uint32_t nc = k->cap_chk_code ? k->cap_chk_code * 2u : 4096u;
        while (nc < k->n_chk_code + code_bytes) nc *= 2u;
        {
            uint8_t *p = (uint8_t *)realloc(k->chk_code, (size_t)nc);
            if (!p) { free(tm_pool); return CR_ERR_LIMIT; }
            k->chk_code = p; k->cap_chk_code = nc;
        }
    }
    chk_idx = k->n_checkers++;
    k->checkers[chk_idx].hash      = chk_hash;
    k->checkers[chk_idx].code_off  = k->n_chk_code;
    k->checkers[chk_idx].n_instrs  = n_instrs;
    k->checkers[chk_idx].sound_thm = sound_idx;
    memcpy(k->chk_code + k->n_chk_code, code, code_bytes);
    k->n_chk_code += code_bytes;
    ht_insert(&k->ht_checkers, chk_idx, digest_bucket_hash(&chk_hash));

    rc = cr_reflect_run(k, chk_idx, w_used, w_n_used, tm_pool[w_claim_idx],
                        w_cert, w_cert_len, w_fuel, &vm_st);
    free(tm_pool);
    if (rc != CR_OK) return rc;
    if (vm_st != CR_VM_ACCEPT) return CR_ERR_VACUOUS;

    *res_out = chk_hash;
    return CR_OK;
}

/* Public atomic entry points (§5.3) */

static int cr_admit(CrKernel *k, uint32_t kind, const uint8_t *blob, uint32_t len,
                    CrDigest *thm_out, uint8_t rec_out[CR_LEDGER_REC_BYTES]) {
    CrTxMark mark = cr_tx_begin(k);
    CrDigest res, blob_d;
    const char *tag;
    size_t tag_len;
    int rc;

    if (kind == CR_KIND_HOLB) rc = cr_apply_holb(k, blob, len, &res);
    else if (kind == CR_KIND_CHK) rc = cr_apply_chk(k, blob, len, &res);
    else return CR_ERR_DECODE;

    if (rc != CR_OK) {
        cr_tx_rollback(k, &mark);
        return rc;
    }

    tag = cr_kind_tag((uint8_t)kind, &tag_len);
    cr_hv2_oneshot(tag, tag_len, blob, len, &blob_d);
    cr_ledger_build_record(rec_out, k->n_entries, (uint8_t)kind, &blob_d, &res);
    cr_ledger_advance(k, rec_out);
    if (thm_out) *thm_out = res;
    return CR_OK;
}

static int cr_register_checker(CrKernel *k, const uint8_t *blob, uint32_t len,
                               CrDigest *chk_out, uint8_t rec_out[CR_LEDGER_REC_BYTES]) {
    CrTxMark mark = cr_tx_begin(k);
    CrDigest res, blob_d;
    int rc = cr_apply_reg(k, blob, len, &res);
    if (rc != CR_OK) {
        cr_tx_rollback(k, &mark);
        return rc;
    }
    cr_hv2_oneshot("WRELA-V2-REG\0", 13u, blob, len, &blob_d);
    cr_ledger_build_record(rec_out, k->n_entries, CR_KIND_REG, &blob_d, &res);
    cr_ledger_advance(k, rec_out);
    if (chk_out) *chk_out = res;
    return CR_OK;
}

static int cr_replay(CrKernel *k, const uint8_t rec[CR_LEDGER_REC_BYTES],
                     const uint8_t *blob, uint32_t len) {
    uint64_t entry_id;
    uint8_t kind;
    const char *tag;
    size_t tag_len;
    CrDigest calc_blob, res;
    CrTxMark mark;
    int rc;

    if (memcmp(rec, "LDG2", 4u) != 0 || rec[13] != 0u || rec[14] != 0u || rec[15] != 0u) {
        return CR_ERR_LEDGER;
    }
    entry_id = rd_le64(rec + 4u);
    kind = rec[12];
    if (entry_id != k->n_entries) return CR_ERR_LEDGER;
    tag = cr_kind_tag(kind, &tag_len);
    if (!tag) return CR_ERR_LEDGER;

    if (len > CR_MAX_BLOB_BYTES) return CR_ERR_LIMIT;
    cr_hv2_oneshot(tag, tag_len, blob, len, &calc_blob);
    if (memcmp(calc_blob.b, rec + 16u, 128u) != 0) return CR_ERR_LEDGER;

    mark = cr_tx_begin(k);
    if (kind == CR_KIND_HOLB) rc = cr_apply_holb(k, blob, len, &res);
    else if (kind == CR_KIND_REG) rc = cr_apply_reg(k, blob, len, &res);
    else rc = cr_apply_chk(k, blob, len, &res);

    if (rc != CR_OK) {
        cr_tx_rollback(k, &mark);
        return rc;
    }
    if (memcmp(res.b, rec + 144u, 128u) != 0) {
        cr_tx_rollback(k, &mark);
        return CR_ERR_LEDGER;
    }
    cr_ledger_advance(k, rec);
    return CR_OK;
}

static int cr_has_thm(const CrKernel *k, const CrDigest *d) {
    return cr_find_thm(k, d) != CR_NONE_IDX ? 1 : 0;
}

static int cr_thm_canon(const CrKernel *k, const CrDigest *d,
                        uint8_t *out, uint32_t cap, uint32_t *out_len, uint32_t *out_axioms) {
    uint32_t tidx = cr_find_thm(k, d);
    CrSink sink;
    int rc;
    if (tidx == CR_NONE_IDX) return CR_ERR_UNKNOWN;
    memset(&sink, 0, sizeof(sink));
    sink.buf = out;
    sink.cap = cap;
    rc = cr_canon_stream(k, &sink, 1u, k->thms[tidx].concl);
    if (rc != CR_OK) return rc;
    *out_len = sink.len;
    *out_axioms = k->thms[tidx].axioms;
    return CR_OK;
}

static CrKernel *cr_kernel_new(void) {
    CrKernel *k = (CrKernel *)calloc(1u, sizeof(CrKernel));
    CrCtor ct;
    CrConst cc;
    uint32_t idx, tv0, a_to_b, eq_ty, ch_ty;
    if (!k) return NULL;

    if (ht_init(&k->ht_types,    2048u, 1024u) != CR_OK ||
        ht_init(&k->ht_terms,    4096u, 2048u) != CR_OK ||
        ht_init(&k->ht_ctors,     512u,  256u) != CR_OK ||
        ht_init(&k->ht_consts,   1024u,  512u) != CR_OK ||
        ht_init(&k->ht_thms,     2048u, 1024u) != CR_OK ||
        ht_init(&k->ht_checkers,  128u,   32u) != CR_OK ||
        cr_memo_init(&k->memo_rw,  4096u) != CR_OK ||
        cr_memo_init(&k->memo_ty,  4096u) != CR_OK ||
        cr_memo_init(&k->memo_aux, 4096u) != CR_OK) {
        goto fail;
    }

    k->vm_mem = (uint8_t *)calloc(CR_VM_MEM_BYTES, 1u);
    if (!k->vm_mem) goto fail;

    if (hex_to_bytes(CR_PIN_REFLECT_DEFGRAPH_HEX, k->pin_defgraph.b, 128u) != 0) goto fail;

    /* Intern 3 built-in type ctors: BOOL=0, FUN=1, IND=2 */
    memset(&ct, 0, sizeof(ct));
    ct.ext_id = CR_TY_BOOL; ct.arity = 0u; ct.kind = 0u;
    if (cr_add_ctor(k, &ct, &idx) != CR_OK) goto fail;
    ct.ext_id = CR_TY_FUN;  ct.arity = 2u; ct.kind = 0u;
    if (cr_add_ctor(k, &ct, &idx) != CR_OK) goto fail;
    ct.ext_id = CR_TY_IND;  ct.arity = 0u; ct.kind = 0u;
    if (cr_add_ctor(k, &ct, &idx) != CR_OK) goto fail;

    if (cr_intern_ty_app(k, CR_TY_BOOL, NULL, 0u, &k->ty_bool) != CR_OK) goto fail;
    if (cr_intern_ty_app(k, CR_TY_IND,  NULL, 0u, &k->ty_ind)  != CR_OK) goto fail;

    /* Intern 2 built-in consts: EQ=0 ('0->'0->bool), CHOICE=1 (('0->bool)->'0) */
    if (cr_intern_ty_var(k, 0u, &tv0) != CR_OK) goto fail;
    if (cr_intern_ty_fun(k, tv0, k->ty_bool, &a_to_b) != CR_OK) goto fail;
    if (cr_intern_ty_fun(k, tv0, a_to_b, &eq_ty) != CR_OK) goto fail;
    if (cr_intern_ty_fun(k, a_to_b, tv0, &ch_ty) != CR_OK) goto fail;

    memset(&cc, 0, sizeof(cc));
    cc.ext_id = CR_CONST_EQ; cc.arity = 1u; cc.kind = 0u;
    cc.ty = eq_ty; cc.rhs = CR_NONE_IDX; cc.owner = CR_NONE_IDX;
    if (cr_add_const(k, &cc, &idx) != CR_OK) goto fail;

    cc.ext_id = CR_CONST_CHOICE; cc.arity = 1u; cc.kind = 0u;
    cc.ty = ch_ty; cc.rhs = CR_NONE_IDX; cc.owner = CR_NONE_IDX;
    if (cr_add_const(k, &cc, &idx) != CR_OK) goto fail;

    return k;

fail:
    free(k->vm_mem);
    ht_free(&k->ht_types);
    ht_free(&k->ht_terms);
    ht_free(&k->ht_ctors);
    ht_free(&k->ht_consts);
    ht_free(&k->ht_thms);
    ht_free(&k->ht_checkers);
    cr_memo_free(&k->memo_rw);
    cr_memo_free(&k->memo_ty);
    cr_memo_free(&k->memo_aux);
    free(k->types);
    free(k->ty_args);
    free(k->terms);
    free(k->ctors);
    free(k->consts);
    free(k->thms);
    free(k->checkers);
    free(k->chk_code);
    free(k);
    return NULL;
}

static void cr_kernel_free(CrKernel *k) {
    if (!k) return;
    free(k->vm_mem);
    ht_free(&k->ht_types);
    ht_free(&k->ht_terms);
    ht_free(&k->ht_ctors);
    ht_free(&k->ht_consts);
    ht_free(&k->ht_thms);
    ht_free(&k->ht_checkers);
    cr_memo_free(&k->memo_rw);
    cr_memo_free(&k->memo_ty);
    cr_memo_free(&k->memo_aux);
    free(k->types);
    free(k->ty_args);
    free(k->terms);
    free(k->ctors);
    free(k->consts);
    free(k->thms);
    free(k->checkers);
    free(k->chk_code);
    free(k);
}

/* =========================================================================
 * Section 10: CAS Layout, Byte Collision Guard, CLI & Lock 1 §5.5 IPC
 * ========================================================================= */

static const char *cr_kind_ext(uint8_t kind) {
    switch (kind) {
    case CR_KIND_HOLB: return "holb";
    case CR_KIND_REG:  return "reg";
    case CR_KIND_CHK:  return "chk";
    default:           return NULL;
    }
}

/* Read blob from <cas>/v2/<sha512[0:2]>/<sha512[2:128]>.<ext> with §4.6.3 guard */
static int cr_cas_get_blob(const char *cas_dir, uint8_t kind, const CrDigest *expected_d,
                           uint8_t **out_buf, uint32_t *out_len) {
    char sha512_hex[129];
    char path[4096];
    const char *ext = cr_kind_ext(kind);
    const char *tag;
    size_t tag_len;
    FILE *fp;
    long sz;
    uint8_t *buf;
    CrDigest calc_d;

    if (!ext) return CR_ERR_LEDGER;
    tag = cr_kind_tag(kind, &tag_len);
    bytes_to_hex(expected_d->b, 64u, sha512_hex);
    if (snprintf(path, sizeof(path), "%s/v2/%.2s/%s.%s",
                 cas_dir, sha512_hex, sha512_hex + 2, ext) >= (int)sizeof(path)) {
        return CR_ERR_LIMIT;
    }

    fp = fopen(path, "rb");
    if (!fp) return CR_ERR_LEDGER;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return CR_ERR_LEDGER; }
    sz = ftell(fp);
    if (sz < 0) { fclose(fp); return CR_ERR_LEDGER; }
    if ((unsigned long)sz > (unsigned long)CR_MAX_BLOB_BYTES) { fclose(fp); return CR_ERR_LIMIT; }
    if (fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return CR_ERR_LEDGER; }

    buf = (uint8_t *)malloc((size_t)(sz ? sz : 1));
    if (!buf) { fclose(fp); return CR_ERR_LIMIT; }
    if (sz > 0 && fread(buf, 1u, (size_t)sz, fp) != (size_t)sz) {
        free(buf); fclose(fp); return CR_ERR_LEDGER;
    }
    fclose(fp);

    /* §4.4 / §4.6.3: recompute full 128-byte v2 digest; mismatch => ERR_HASH_COLLISION */
    cr_hv2_oneshot(tag, tag_len, buf, (size_t)sz, &calc_d);
    if (memcmp(calc_d.b, expected_d->b, 128u) != 0) {
        free(buf);
        return CR_ERR_HASH_COLLISION;
    }

    *out_buf = buf;
    *out_len = (uint32_t)sz;
    return CR_OK;
}

static int cr_cas_replay_dir(CrKernel *k, const char *cas_dir) {
    char ledger_path[4096];
    FILE *fp;
    uint8_t rec[CR_LEDGER_REC_BYTES];
    size_t nread;

    if (snprintf(ledger_path, sizeof(ledger_path), "%s/v2/ledger.bin", cas_dir) >= (int)sizeof(ledger_path)) {
        return CR_ERR_LIMIT;
    }
    fp = fopen(ledger_path, "rb");
    if (!fp) return CR_ERR_LEDGER;

    while ((nread = fread(rec, 1u, CR_LEDGER_REC_BYTES, fp)) > 0u) {
        CrDigest blob_d;
        uint8_t *blob = NULL;
        uint32_t blob_len = 0u;
        int rc;

        if (nread != CR_LEDGER_REC_BYTES) {
            fclose(fp);
            return CR_ERR_LEDGER;
        }
        memcpy(blob_d.b, rec + 16u, 128u);
        rc = cr_cas_get_blob(cas_dir, rec[12], &blob_d, &blob, &blob_len);
        if (rc != CR_OK) {
            fclose(fp);
            return rc;
        }
        rc = cr_replay(k, rec, blob, blob_len);
        free(blob);
        if (rc != CR_OK) {
            fclose(fp);
            return rc;
        }
    }
    if (ferror(fp)) { fclose(fp); return CR_ERR_LEDGER; }
    fclose(fp);
    return CR_OK;
}

/* --- Lock 1 §5.5 Binary IPC (serve) --- */

static int ipc_read_exact(FILE *fp, uint8_t *buf, size_t n) {
    size_t off = 0u;
    while (off < n) {
        size_t got = fread(buf + off, 1u, n - off, fp);
        if (got == 0u) return (off == 0u && feof(fp)) ? 1 : -1;
        off += got;
    }
    return 0;
}

static int ipc_send_resp(FILE *fp, int32_t status, const uint8_t *payload, uint32_t len) {
    uint8_t hdr[8];
    wr_le32(hdr, (uint32_t)status);
    wr_le32(hdr + 4u, len);
    if (fwrite(hdr, 1u, 8u, fp) != 8u) return -1;
    if (len > 0u && fwrite(payload, 1u, len, fp) != len) return -1;
    if (fflush(fp) != 0) return -1;
    return 0;
}

static int cr_serve_loop(CrKernel *k, FILE *in_fp, FILE *out_fp) {
    uint8_t hdr[8];
    uint8_t *canon_buf = NULL;
    for (;;) {
        int rrc = ipc_read_exact(in_fp, hdr, 8u);
        uint8_t cmd;
        uint32_t len;
        uint8_t *payload = NULL;
        if (rrc == 1) break; /* clean EOF */
        if (rrc < 0) { free(canon_buf); return 2; }

        cmd = hdr[0];
        len = rd_le32(hdr + 4u);
        if (hdr[1] != 0u || hdr[2] != 0u || hdr[3] != 0u) {
            free(canon_buf);
            return 2;
        }
        if (len > CR_MAX_BLOB_BYTES + CR_LEDGER_REC_BYTES) {
            free(canon_buf);
            return 2;
        }
        if (len > 0u) {
            payload = (uint8_t *)malloc(len);
            if (!payload) { free(canon_buf); return 2; }
            if (ipc_read_exact(in_fp, payload, len) != 0) {
                free(payload); free(canon_buf); return 2;
            }
        }

        if (cmd == 0u) { /* QUIT */
            free(payload);
            (void)ipc_send_resp(out_fp, 0, NULL, 0u);
            break;
        } else if (cmd == 1u || cmd == 2u || cmd == 3u) {
            uint8_t out[400];
            CrDigest d;
            int rc;
            if (cmd == 1u) rc = cr_admit(k, CR_KIND_HOLB, payload, len, &d, out + 128u);
            else if (cmd == 2u) rc = cr_register_checker(k, payload, len, &d, out + 128u);
            else rc = cr_admit(k, CR_KIND_CHK, payload, len, &d, out + 128u);
            free(payload);
            if (rc == CR_OK) {
                memcpy(out, d.b, 128u);
                if (ipc_send_resp(out_fp, 0, out, 400u) != 0) { free(canon_buf); return 2; }
            } else {
                if (ipc_send_resp(out_fp, rc, NULL, 0u) != 0) { free(canon_buf); return 2; }
            }
        } else if (cmd == 4u) { /* REPLAY */
            int rc = (len < CR_LEDGER_REC_BYTES)
                         ? CR_ERR_DECODE
                         : cr_replay(k, payload, payload + CR_LEDGER_REC_BYTES, len - CR_LEDGER_REC_BYTES);
            free(payload);
            if (ipc_send_resp(out_fp, rc, NULL, 0u) != 0) { free(canon_buf); return 2; }
        } else if (cmd == 5u) { /* HAS_THM */
            int rc;
            uint8_t ans = 0u;
            if (len != 128u) {
                free(payload);
                if (ipc_send_resp(out_fp, CR_ERR_DECODE, NULL, 0u) != 0) { free(canon_buf); return 2; }
            } else {
                CrDigest d;
                memcpy(d.b, payload, 128u);
                free(payload);
                ans = (uint8_t)cr_has_thm(k, &d);
                rc = ipc_send_resp(out_fp, 0, &ans, 1u);
                if (rc != 0) { free(canon_buf); return 2; }
            }
        } else if (cmd == 6u) { /* THM_CANON */
            if (len != 128u) {
                free(payload);
                if (ipc_send_resp(out_fp, CR_ERR_DECODE, NULL, 0u) != 0) { free(canon_buf); return 2; }
            } else {
                CrDigest d;
                uint32_t clen = 0u, axioms = 0u;
                int rc;
                memcpy(d.b, payload, 128u);
                free(payload);
                if (!canon_buf) {
                    canon_buf = (uint8_t *)malloc(4u + CR_MAX_CANON_BYTES);
                    if (!canon_buf) return 2;
                }
                rc = cr_thm_canon(k, &d, canon_buf + 4u, CR_MAX_CANON_BYTES, &clen, &axioms);
                if (rc == CR_OK) {
                    wr_le32(canon_buf, axioms);
                    if (ipc_send_resp(out_fp, 0, canon_buf, 4u + clen) != 0) {
                        free(canon_buf); return 2;
                    }
                } else {
                    if (ipc_send_resp(out_fp, rc, NULL, 0u) != 0) {
                        free(canon_buf); return 2;
                    }
                }
            }
        } else if (cmd == 7u) { /* TIP */
            uint8_t out[136];
            free(payload);
            if (len != 0u) {
                if (ipc_send_resp(out_fp, CR_ERR_DECODE, NULL, 0u) != 0) { free(canon_buf); return 2; }
            } else {
                memcpy(out, k->tip.b, 128u);
                wr_le64(out + 128u, k->n_entries);
                if (ipc_send_resp(out_fp, 0, out, 136u) != 0) { free(canon_buf); return 2; }
            }
        } else if (cmd == 8u) { /* LAST_VM */
            uint8_t out[24];
            free(payload);
            if (len != 0u) {
                if (ipc_send_resp(out_fp, CR_ERR_DECODE, NULL, 0u) != 0) { free(canon_buf); return 2; }
            } else {
                wr_le32(out + 0u,  k->last_vm.status);
                wr_le32(out + 4u,  k->last_vm.trap);
                wr_le32(out + 8u,  k->last_vm.pc);
                wr_le32(out + 12u, k->last_vm.pad);
                wr_le64(out + 16u, k->last_vm.fuel_used);
                if (ipc_send_resp(out_fp, 0, out, 24u) != 0) { free(canon_buf); return 2; }
            }
        } else if (cmd == 9u) { /* DEFGRAPH */
            CrDigest d;
            int rc;
            free(payload);
            if (len != 0u) {
                if (ipc_send_resp(out_fp, CR_ERR_DECODE, NULL, 0u) != 0) { free(canon_buf); return 2; }
            } else {
                rc = cr_defgraph_digest(k, &d);
                if (rc == CR_OK) {
                    if (ipc_send_resp(out_fp, 0, d.b, 128u) != 0) { free(canon_buf); return 2; }
                } else {
                    if (ipc_send_resp(out_fp, rc, NULL, 0u) != 0) { free(canon_buf); return 2; }
                }
            }
        } else {
            free(payload);
            if (ipc_send_resp(out_fp, CR_ERR_DECODE, NULL, 0u) != 0) { free(canon_buf); return 2; }
        }
    }
    free(canon_buf);
    return 0;
}

#ifndef HOLW_CLEANROOM_NO_MAIN
int main(int argc, char **argv) {
    CrKernel *k;
    int exit_code = 2;

    if (argc < 2) {
        fprintf(stderr, "usage: holw-cleanroom <replay --cas DIR | has-thm --cas DIR HEX256 | serve>\n");
        return 2;
    }

    k = cr_kernel_new();
    if (!k) {
        fprintf(stderr, "error: out of memory\n");
        return 2;
    }

    if (strcmp(argv[1], "replay") == 0) {
        int rc;
        char tip_hex[257];
        if (argc != 4 || strcmp(argv[2], "--cas") != 0) {
            fprintf(stderr, "usage: holw-cleanroom replay --cas <dir>\n");
            cr_kernel_free(k);
            return 2;
        }
        rc = cr_cas_replay_dir(k, argv[3]);
        if (rc != CR_OK) {
            fprintf(stderr, "replay failed: err=%d\n", rc);
            cr_kernel_free(k);
            return 2;
        }
        bytes_to_hex(k->tip.b, 128u, tip_hex);
        printf("tip %s entries %llu\n", tip_hex, (unsigned long long)k->n_entries);
        exit_code = 0;
    } else if (strcmp(argv[1], "has-thm") == 0) {
        CrDigest d;
        int rc;
        if (argc != 5 || strcmp(argv[2], "--cas") != 0) {
            fprintf(stderr, "usage: holw-cleanroom has-thm --cas <dir> <256hex>\n");
            cr_kernel_free(k);
            return 2;
        }
        if (hex_to_bytes(argv[4], d.b, 128u) != 0) {
            fprintf(stderr, "invalid 256-hex digest\n");
            cr_kernel_free(k);
            return 2;
        }
        rc = cr_cas_replay_dir(k, argv[3]);
        if (rc != CR_OK) {
            fprintf(stderr, "replay failed: err=%d\n", rc);
            cr_kernel_free(k);
            return 2;
        }
        exit_code = cr_has_thm(k, &d) ? 0 : 1;
    } else if (strcmp(argv[1], "serve") == 0) {
        if (argc != 2) {
            fprintf(stderr, "usage: holw-cleanroom serve\n");
            cr_kernel_free(k);
            return 2;
        }
        exit_code = cr_serve_loop(k, stdin, stdout);
    } else {
        fprintf(stderr, "unknown subcommand: %s\n", argv[1]);
        exit_code = 2;
    }

    cr_kernel_free(k);
    return exit_code;
}
#endif /* HOLW_CLEANROOM_NO_MAIN */
