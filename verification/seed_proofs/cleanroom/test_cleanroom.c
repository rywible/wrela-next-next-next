/*
 * Comprehensive Unit, Conformance, DoS, Collision & Live Parity Test Suite
 * for the Independent Clean-Room Layer-0 C99 Checker (Stage 4 PR-52).
 */

#define _POSIX_C_SOURCE 200809L
#define HOLW_CLEANROOM_NO_MAIN
#include "holw_cleanroom.c"

#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg)); \
        g_fail++; \
        return; \
    } \
} while (0)

#define CHECK_EQ_INT(a, b, msg) do { \
    int _a = (a), _b = (b); \
    if (_a != _b) { \
        fprintf(stderr, "FAIL [%s:%d]: %s (got %d, expected %d)\n", __FILE__, __LINE__, (msg), _a, _b); \
        g_fail++; \
        return; \
    } \
} while (0)

#define CHECK_EQ_U64(a, b, msg) do { \
    uint64_t _a = (uint64_t)(a), _b = (uint64_t)(b); \
    if (_a != _b) { \
        fprintf(stderr, "FAIL [%s:%d]: %s (got %llu, expected %llu)\n", __FILE__, __LINE__, (msg), \
                (unsigned long long)_a, (unsigned long long)_b); \
        g_fail++; \
        return; \
    } \
} while (0)

/* =========================================================================
 * Helper: Byte Buffer Builder for .holb / .reg / .chk / ChkISA
 * ========================================================================= */

typedef struct {
    uint8_t *d;
    uint32_t len;
    uint32_t cap;
} Buf;

static void buf_init(Buf *b) { b->d = NULL; b->len = 0u; b->cap = 0u; }
static void buf_free(Buf *b) { free(b->d); b->d = NULL; b->len = 0u; b->cap = 0u; }

static void buf_reserve(Buf *b, uint32_t add) {
    if (b->len + add > b->cap) {
        uint32_t nc = b->cap ? b->cap * 2u : 256u;
        while (nc < b->len + add) nc *= 2u;
        b->d = (uint8_t *)realloc(b->d, nc);
        b->cap = nc;
    }
}

static void buf_u8(Buf *b, uint8_t v)   { buf_reserve(b, 1u); b->d[b->len++] = v; }
static void buf_u16(Buf *b, uint16_t v) { buf_reserve(b, 2u); wr_le16(b->d + b->len, v); b->len += 2u; }
static void buf_u32(Buf *b, uint32_t v) { buf_reserve(b, 4u); wr_le32(b->d + b->len, v); b->len += 4u; }
static void buf_u64(Buf *b, uint64_t v) { buf_reserve(b, 8u); wr_le64(b->d + b->len, v); b->len += 8u; }
static void buf_bytes(Buf *b, const void *p, uint32_t n) {
    if (n == 0u) return;
    buf_reserve(b, n);
    memcpy(b->d + b->len, p, n);
    b->len += n;
}

static void buf_instr(Buf *b, uint8_t op, uint8_t dst, uint8_t a, uint8_t b_arg) {
    buf_u8(b, op); buf_u8(b, dst); buf_u8(b, a); buf_u8(b, b_arg);
}

static void buf_instr_imm16(Buf *b, uint8_t op, uint8_t dst, uint16_t imm16) {
    buf_u8(b, op); buf_u8(b, dst);
    buf_u8(b, (uint8_t)(imm16 & 0xFFu));
    buf_u8(b, (uint8_t)((imm16 >> 8) & 0xFFu));
}

typedef struct {
    Buf      b;
    uint32_t n_rec_off;
    uint32_t n_recs;
    uint32_t n_ty;
    uint32_t n_tm;
    uint32_t n_ops;
} StreamB;

static void sb_init_holb(StreamB *s) {
    memset(s, 0, sizeof(*s));
    buf_bytes(&s->b, "HOLB", 4u);
    buf_u8(&s->b, 2u); buf_u8(&s->b, 2u); buf_u16(&s->b, 0u);
    s->n_rec_off = s->b.len;
    buf_u32(&s->b, 0u);
}

static void sb_init_pool(StreamB *s, Buf *existing) {
    memset(s, 0, sizeof(*s));
    s->b = *existing;
    s->n_rec_off = s->b.len;
    buf_u32(&s->b, 0u);
}

static void sb_finish(StreamB *s) {
    wr_le32(s->b.d + s->n_rec_off, s->n_recs);
}

static uint32_t sb_ty_var(StreamB *s, uint16_t v) {
    buf_u8(&s->b, CR_TAG_TY_VAR); buf_u16(&s->b, v);
    s->n_recs++; return s->n_ty++;
}
static uint32_t sb_ty_app0(StreamB *s, uint32_t ctor) {
    buf_u8(&s->b, CR_TAG_TY_APP); buf_u32(&s->b, ctor); buf_u16(&s->b, 0u);
    s->n_recs++; return s->n_ty++;
}
static uint32_t sb_ty_app1(StreamB *s, uint32_t ctor, uint32_t a0) {
    buf_u8(&s->b, CR_TAG_TY_APP); buf_u32(&s->b, ctor); buf_u16(&s->b, 1u); buf_u32(&s->b, a0);
    s->n_recs++; return s->n_ty++;
}
static uint32_t sb_ty_fun(StreamB *s, uint32_t d, uint32_t r) {
    buf_u8(&s->b, CR_TAG_TY_APP); buf_u32(&s->b, CR_TY_FUN); buf_u16(&s->b, 2u);
    buf_u32(&s->b, d); buf_u32(&s->b, r);
    s->n_recs++; return s->n_ty++;
}
static uint32_t sb_tm_bvar(StreamB *s, uint32_t idx, uint32_t ty) {
    buf_u8(&s->b, CR_TAG_TM_BVAR); buf_u32(&s->b, idx); buf_u32(&s->b, ty);
    s->n_recs++; return s->n_tm++;
}
static uint32_t sb_tm_fvar(StreamB *s, uint32_t id, uint32_t ty) {
    buf_u8(&s->b, CR_TAG_TM_FVAR); buf_u32(&s->b, id); buf_u32(&s->b, ty);
    s->n_recs++; return s->n_tm++;
}
static uint32_t sb_tm_const0(StreamB *s, uint32_t c) {
    buf_u8(&s->b, CR_TAG_TM_CONST); buf_u32(&s->b, c); buf_u16(&s->b, 0u);
    s->n_recs++; return s->n_tm++;
}
static uint32_t sb_tm_const1(StreamB *s, uint32_t c, uint32_t t0) {
    buf_u8(&s->b, CR_TAG_TM_CONST); buf_u32(&s->b, c); buf_u16(&s->b, 1u); buf_u32(&s->b, t0);
    s->n_recs++; return s->n_tm++;
}
static uint32_t sb_tm_app(StreamB *s, uint32_t f, uint32_t a) {
    buf_u8(&s->b, CR_TAG_TM_APP); buf_u32(&s->b, f); buf_u32(&s->b, a);
    s->n_recs++; return s->n_tm++;
}
static uint32_t sb_tm_abs(StreamB *s, uint32_t d, uint32_t b) {
    buf_u8(&s->b, CR_TAG_TM_ABS); buf_u32(&s->b, d); buf_u32(&s->b, b);
    s->n_recs++; return s->n_tm++;
}
static uint32_t sb_tm_eq(StreamB *s, uint32_t ty, uint32_t l, uint32_t r) {
    uint32_t eqc = sb_tm_const1(s, CR_CONST_EQ, ty);
    uint32_t ap1 = sb_tm_app(s, eqc, l);
    return sb_tm_app(s, ap1, r);
}
static uint32_t sb_tm_true(StreamB *s, uint32_t t_bool) {
    uint32_t bv = sb_tm_bvar(s, 0u, t_bool);
    uint32_t id = sb_tm_abs(s, t_bool, bv);
    uint32_t bb = sb_ty_fun(s, t_bool, t_bool);
    return sb_tm_eq(s, bb, id, id);
}

static uint32_t sb_op_refl(StreamB *s, uint32_t t) {
    buf_u8(&s->b, 0x20u); buf_u32(&s->b, t); s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_trans(StreamB *s, uint32_t s1, uint32_t s2) {
    buf_u8(&s->b, 0x21u); buf_u32(&s->b, s1); buf_u32(&s->b, s2); s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_mk_comb(StreamB *s, uint32_t s1, uint32_t s2) {
    buf_u8(&s->b, 0x22u); buf_u32(&s->b, s1); buf_u32(&s->b, s2); s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_abs(StreamB *s, uint32_t vid, uint32_t ty, uint32_t st) {
    buf_u8(&s->b, 0x23u); buf_u32(&s->b, vid); buf_u32(&s->b, ty); buf_u32(&s->b, st);
    s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_beta(StreamB *s, uint32_t abst, uint32_t arg) {
    buf_u8(&s->b, 0x24u); buf_u32(&s->b, abst); buf_u32(&s->b, arg); s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_assume(StreamB *s, uint32_t p) {
    buf_u8(&s->b, 0x25u); buf_u32(&s->b, p); s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_eq_mp(StreamB *s, uint32_t seq, uint32_t sp) {
    buf_u8(&s->b, 0x26u); buf_u32(&s->b, seq); buf_u32(&s->b, sp); s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_deduct(StreamB *s, uint32_t s1, uint32_t s2) {
    buf_u8(&s->b, 0x27u); buf_u32(&s->b, s1); buf_u32(&s->b, s2); s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_inst_type1(StreamB *s, uint16_t v, uint32_t ty, uint32_t st) {
    buf_u8(&s->b, 0x28u); buf_u32(&s->b, 1u); buf_u16(&s->b, v); buf_u32(&s->b, ty); buf_u32(&s->b, st);
    s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_inst_term1(StreamB *s, uint32_t id, uint32_t ty, uint32_t repl, uint32_t st) {
    buf_u8(&s->b, 0x29u); buf_u32(&s->b, 1u);
    buf_u32(&s->b, id); buf_u32(&s->b, ty); buf_u32(&s->b, repl); buf_u32(&s->b, st);
    s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_def_const(StreamB *s, uint32_t ext, uint16_t arity, uint32_t rhs) {
    buf_u8(&s->b, 0x2Au); buf_u32(&s->b, ext); buf_u16(&s->b, arity); buf_u32(&s->b, rhs);
    s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_def_type(StreamB *s, uint32_t ty_ext, uint16_t arity,
                               uint32_t abs_ext, uint32_t rep_ext, uint32_t swit) {
    buf_u8(&s->b, 0x2Bu); buf_u32(&s->b, ty_ext); buf_u16(&s->b, arity);
    buf_u32(&s->b, abs_ext); buf_u32(&s->b, rep_ext); buf_u32(&s->b, swit);
    s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_axiom(StreamB *s, uint8_t ax_k) {
    buf_u8(&s->b, 0x2Cu); buf_u8(&s->b, ax_k); s->n_recs++; return s->n_ops++;
}
static uint32_t sb_op_ref_thm(StreamB *s, const CrDigest *d) {
    buf_u8(&s->b, 0x2Du); buf_bytes(&s->b, d->b, 128u); s->n_recs++; return s->n_ops++;
}

/* =========================================================================
 * Test A: Official NIST FIPS 180-4 SHA-512 & FIPS 202 SHA3-512 Vectors
 * ========================================================================= */

static void check_sha512(const uint8_t *msg, size_t len, const char *exp_hex, const char *label) {
    CrSha512 ctx;
    uint8_t out[64];
    char hex[129];
    size_t off;
    cr_sha512_init(&ctx);
    cr_sha512_update(&ctx, msg, len);
    cr_sha512_final(&ctx, out);
    bytes_to_hex(out, 64u, hex);
    if (strcmp(hex, exp_hex) != 0) {
        fprintf(stderr, "FAIL SHA-512 %s:\n  got: %s\n  exp: %s\n", label, hex, exp_hex);
        g_fail++;
        return;
    }
    /* Streaming multi-chunk check */
    cr_sha512_init(&ctx);
    off = 0u;
    while (off < len) {
        size_t step = (off % 17u) + 1u;
        if (off + step > len) step = len - off;
        cr_sha512_update(&ctx, msg + off, step);
        off += step;
    }
    cr_sha512_final(&ctx, out);
    bytes_to_hex(out, 64u, hex);
    CHECK(strcmp(hex, exp_hex) == 0, label);
    g_pass++;
}

static void check_sha3_512(const uint8_t *msg, size_t len, const char *exp_hex, const char *label) {
    CrSha3_512 ctx;
    uint8_t out[64];
    char hex[129];
    size_t off;
    cr_sha3_512_init(&ctx);
    cr_sha3_512_update(&ctx, msg, len);
    cr_sha3_512_final(&ctx, out);
    bytes_to_hex(out, 64u, hex);
    if (strcmp(hex, exp_hex) != 0) {
        fprintf(stderr, "FAIL SHA3-512 %s:\n  got: %s\n  exp: %s\n", label, hex, exp_hex);
        g_fail++;
        return;
    }
    cr_sha3_512_init(&ctx);
    off = 0u;
    while (off < len) {
        size_t step = (off % 13u) + 1u;
        if (off + step > len) step = len - off;
        cr_sha3_512_update(&ctx, msg + off, step);
        off += step;
    }
    cr_sha3_512_final(&ctx, out);
    bytes_to_hex(out, 64u, hex);
    CHECK(strcmp(hex, exp_hex) == 0, label);
    g_pass++;
}

static void test_nist_hashes(void) {
    const char *m896 =
        "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
        "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
    uint8_t *million_a = (uint8_t *)malloc(1000000u);
    CHECK(million_a != NULL, "alloc 1M");
    memset(million_a, 'a', 1000000u);

    /* NIST FIPS 180-4 SHA-512 */
    check_sha512((const uint8_t *)"", 0u,
        "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
        "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e", "sha512_empty");
    check_sha512((const uint8_t *)"abc", 3u,
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
        "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f", "sha512_abc");
    check_sha512((const uint8_t *)m896, 112u,
        "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
        "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909", "sha512_896bit");
    check_sha512(million_a, 1000000u,
        "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb"
        "de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b", "sha512_1M_a");
    check_sha512(million_a, 111u,
        "fa9121c7b32b9e01733d034cfc78cbf67f926c7ed83e82200ef8681819692176"
        "0b4beff48404df811b953828274461673c68d04e297b0eb7b2b4d60fc6b566a2", "sha512_111");
    check_sha512(million_a, 127u,
        "828613968b501dc00a97e08c73b118aa8876c26b8aac93df128502ab360f91ba"
        "b50a51e088769a5c1eff4782ace147dce3642554199876374291f5d921629502", "sha512_127");
    check_sha512(million_a, 128u,
        "b73d1929aa615934e61a871596b3f3b33359f42b8175602e89f7e06e5f658a24"
        "3667807ed300314b95cacdd579f3e33abdfbe351909519a846d465c59582f321", "sha512_128");

    /* NIST FIPS 202 SHA3-512 */
    check_sha3_512((const uint8_t *)"", 0u,
        "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
        "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26", "sha3_512_empty");
    check_sha3_512((const uint8_t *)"abc", 3u,
        "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e"
        "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0", "sha3_512_abc");
    check_sha3_512((const uint8_t *)m896, 112u,
        "afebb2ef542e6579c50cad06d2e578f9f8dd6881d7dc824d26360feebf18a4fa"
        "73e3261122948efcfd492e74e82e2189ed0fb440d187f382270cb455f21dd185", "sha3_512_896bit");
    check_sha3_512(million_a, 1000000u,
        "3c3a876da14034ab60627c077bb98f7e120a2a5370212dffb3385a18d4f38859"
        "ed311d0a9d5141ce9cc5c66ee689b266a8aa18ace8282a0e0db596c90b0a7b87", "sha3_512_1M_a");
    check_sha3_512(million_a, 71u,
        "070faf98d2a8fddf8ed886408744dc06456096c2e045f26f3c7b010530e6bbb3"
        "db535a54d636856f4e0e1e982461cb9a7e8e57ff8895cff1619af9f0e486e28c", "sha3_512_71_0x86");
    check_sha3_512(million_a, 72u,
        "a8ae722a78e10cbbc413886c02eb5b369a03f6560084aff566bd597bb7ad8c1c"
        "cd86e81296852359bf2faddb5153c0a7445722987875e74287adac21adebe952", "sha3_512_72");
    check_sha3_512(million_a, 143u,
        "1dfc536c0ef79e004ec6f18e3b24fd6c4c3076556424ef369e8734312d6594ff"
        "9b92a8f02d2980ab51c191a9cc3cf47d06265e81d306d4098cdf2b6bada1db27", "sha3_512_143");
    check_sha3_512(million_a, 144u,
        "446cd4d7ba19510dcc776b21045bc68d424b5b840e14685e149bb238b5f473c0"
        "356b69e04f0f5785eefce20ff09e678b080d8aac64568c5edf001cd32b2ed7a8", "sha3_512_144");

    /* Domain tag separation */
    {
        CrDigest d1, d2;
        cr_hv2_oneshot("WRELA-V2-THM\0", 13u, (const uint8_t *)"xyz", 3u, &d1);
        cr_hv2_oneshot("WRELA-V2-HOLB\0", 14u, (const uint8_t *)"xyz", 3u, &d2);
        CHECK(memcmp(d1.b, d2.b, 128u) != 0, "hv2 domain tag separation");
        g_pass++;
    }

    free(million_a);
}

/* =========================================================================
 * Test B: All 23 ChkISA Opcodes, All 6 Traps, VM_OOF, RO Guard, Rule 2.4
 * ========================================================================= */

static void test_chkisa_vm(void) {
    uint8_t *mem = (uint8_t *)calloc(CR_VM_MEM_BYTES, 1u);
    uint32_t hi = 0u;
    CrVmOut out;
    Buf p;
    CHECK(mem != NULL, "alloc vm mem");

    /* 1. Exercise ALL 23 opcodes in one deterministic program!
     * RO prefix = 256 bytes, scratch starts at 256.
     * Preload mem[0..8) with 0x1122334455667788 LE. */
    wr_le64(mem + 0u, 0x1122334455667788ULL);
    buf_init(&p);
    /* CONST MOVZ/MOVK all 4 lanes -> r1 = 0x1122334455667788 */
    buf_instr_imm16(&p, CR_OP_CONST, (uint8_t)(1u | (0u << 4) | (0u << 6)), 0x7788u);
    buf_instr_imm16(&p, CR_OP_CONST, (uint8_t)(1u | (1u << 4) | (1u << 6)), 0x5566u);
    buf_instr_imm16(&p, CR_OP_CONST, (uint8_t)(1u | (2u << 4) | (1u << 6)), 0x3344u);
    buf_instr_imm16(&p, CR_OP_CONST, (uint8_t)(1u | (3u << 4) | (1u << 6)), 0x1122u);
    /* LOAD64 r2, [r0 + 0], EQ r3, r1, r2 -> r3 == 1 */
    buf_instr(&p, CR_OP_LOAD64, 2u, 0u, 0u);
    buf_instr(&p, CR_OP_EQ, 3u, 1u, 2u);
    buf_instr_imm16(&p, CR_OP_JZ, 3u, 99u); /* not taken (r3==1) */
    /* LOAD8 r4, [r0+0] (=0x88), LOAD32 r5, [r0+0] (=0x55667788) */
    buf_instr(&p, CR_OP_LOAD8, 4u, 0u, 0u);
    buf_instr(&p, CR_OP_LOAD32, 5u, 0u, 0u);
    /* MOV r6, r4 */
    buf_instr(&p, CR_OP_MOV, 6u, 4u, 0u);
    /* ADD/SUB/MUL/DIVU/MODU */
    buf_instr_imm16(&p, CR_OP_CONST, 7u, 10u);
    buf_instr(&p, CR_OP_ADD, 8u, 6u, 7u);  /* 0x88 + 10 = 146 */
    buf_instr(&p, CR_OP_SUB, 8u, 8u, 7u);  /* 136 */
    buf_instr(&p, CR_OP_MUL, 8u, 8u, 7u);  /* 1360 */
    buf_instr(&p, CR_OP_DIVU, 9u, 8u, 7u); /* 136 */
    buf_instr_imm16(&p, CR_OP_CONST, 10u, 13u);
    buf_instr(&p, CR_OP_MODU, 11u, 9u, 10u); /* 136 % 13 = 6 */
    /* AND/OR/XOR/SHL/SHRU (including shift >= 64 masked & 63) */
    buf_instr_imm16(&p, CR_OP_CONST, 12u, 66u); /* 66 & 63 == 2 */
    buf_instr(&p, CR_OP_SHL, 11u, 11u, 12u);    /* 6 << 2 = 24 */
    buf_instr(&p, CR_OP_SHRU, 11u, 11u, 12u);   /* 24 >> 2 = 6 */
    buf_instr_imm16(&p, CR_OP_CONST, 13u, 0x0Fu);
    buf_instr(&p, CR_OP_AND, 11u, 11u, 13u);    /* 6 & 15 = 6 */
    buf_instr_imm16(&p, CR_OP_CONST, 13u, 0x10u);
    buf_instr(&p, CR_OP_OR,  11u, 11u, 13u);    /* 22 */
    buf_instr(&p, CR_OP_XOR, 11u, 11u, 13u);    /* 6 */
    /* LTU: 6 < 10 -> 1 */
    buf_instr(&p, CR_OP_LTU, 14u, 11u, 7u);
    buf_instr_imm16(&p, CR_OP_JZ, 14u, 99u);
    /* STORE8/32/64 into scratch >= 256 */
    buf_instr_imm16(&p, CR_OP_CONST, 15u, 256u);
    buf_instr(&p, CR_OP_STORE8,  11u, 15u, 0u);
    buf_instr(&p, CR_OP_STORE32, 5u,  15u, 4u);
    buf_instr(&p, CR_OP_STORE64, 1u,  15u, 8u);
    /* JMP over HALT(0) to HALT(1) */
    {
        uint16_t target = (uint16_t)(p.len / 4u + 2u);
        buf_instr_imm16(&p, CR_OP_JMP, 0u, target);
    }
    buf_instr(&p, CR_OP_HALT, 0u, 0u, 0u);
    buf_instr(&p, CR_OP_HALT, 1u, 0u, 0u);

    hi = 256u;
    cr_vm_run(p.d, p.len / 4u, mem, 256u, 1000u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_ACCEPT, "23-op program accept");
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_NONE, "23-op no trap");
    CHECK_EQ_U64(mem[256], 6u, "STORE8 value");
    CHECK_EQ_U64(rd_le32(mem + 260u), 0x55667788u, "STORE32 value");
    CHECK_EQ_U64(rd_le64(mem + 264u), 0x1122334455667788ULL, "STORE64 value");
    CHECK_EQ_U64(hi, 272u, "mem_hi updated by STORE64");
    buf_free(&p);
    g_pass++;

    /* 2. HALT 0 (REJECT) and HALT 2 (FALLBACK) */
    buf_init(&p); buf_instr(&p, CR_OP_HALT, 0u, 0u, 0u);
    cr_vm_run(p.d, 1u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_REJECT, "HALT 0 -> REJECT");
    p.d[1] = 2u;
    cr_vm_run(p.d, 1u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_FALLBACK, "HALT 2 -> FALLBACK");
    buf_free(&p);
    g_pass++;

    /* 3. TRAP_PC (fall-off & bad JMP target) */
    buf_init(&p); buf_instr(&p, CR_OP_MOV, 0u, 0u, 0u);
    cr_vm_run(p.d, 1u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_TRAP, "fall-off trap");
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_PC, "TRAP_PC fall-off");
    buf_free(&p);

    buf_init(&p); buf_instr_imm16(&p, CR_OP_JMP, 0u, 500u);
    cr_vm_run(p.d, 1u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_TRAP, "bad jmp trap");
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_PC, "TRAP_PC bad jmp");
    CHECK_EQ_U64(out.fuel_used, 1u, "bad jmp caught on next fetch after 1 step");
    buf_free(&p);
    g_pass++;

    /* 4. TRAP_BAD_OP */
    buf_init(&p); buf_instr(&p, 23u, 0u, 0u, 0u);
    cr_vm_run(p.d, 1u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_TRAP, "op 23 trap");
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_BAD_OP, "TRAP_BAD_OP");
    buf_free(&p);
    g_pass++;

    /* 5. TRAP_BAD_FIELD (CONST bit7, MOV b!=0, ADD reg16, JMP dst!=0, HALT dst=3) */
    {
        uint8_t cases[5][4] = {
            { CR_OP_CONST, 0x80u, 0u, 0u },
            { CR_OP_MOV,   0u,    0u, 1u },
            { CR_OP_ADD,   16u,   0u, 0u },
            { CR_OP_JMP,   1u,    0u, 0u },
            { CR_OP_HALT,  3u,    0u, 0u }
        };
        int ci;
        for (ci = 0; ci < 5; ci++) {
            cr_vm_run(cases[ci], 1u, mem, 0u, 10u, &hi, &out);
            CHECK_EQ_INT((int)out.status, (int)CR_VM_TRAP, "bad field status");
            CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_BAD_FIELD, "TRAP_BAD_FIELD");
        }
    }
    g_pass++;

    /* 6. TRAP_MEM_OOB (including base = UINT64_MAX overflow check!) */
    buf_init(&p);
    buf_instr_imm16(&p, CR_OP_CONST, 1u, 1u);
    buf_instr(&p, CR_OP_SUB, 2u, 0u, 1u); /* r2 = UINT64_MAX */
    buf_instr(&p, CR_OP_LOAD8, 3u, 2u, 1u); /* wraparound attempt */
    cr_vm_run(p.d, p.len / 4u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_TRAP, "oob wraparound trap");
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_MEM_OOB, "TRAP_MEM_OOB wraparound");
    buf_free(&p);

    buf_init(&p);
    /* base = VM_MEM_BYTES - 4, LOAD64 needs 8 bytes -> OOB */
    buf_instr_imm16(&p, CR_OP_CONST, (uint8_t)(1u | (1u << 4)), 0x0080u); /* 0x800000 = 8 MiB */
    buf_instr_imm16(&p, CR_OP_CONST, 2u, 4u);
    buf_instr(&p, CR_OP_SUB, 1u, 1u, 2u);
    buf_instr(&p, CR_OP_LOAD64, 3u, 1u, 0u);
    cr_vm_run(p.d, p.len / 4u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_MEM_OOB, "TRAP_MEM_OOB exact edge");
    buf_free(&p);
    g_pass++;

    /* 7. TRAP_RO_WRITE */
    buf_init(&p);
    buf_instr_imm16(&p, CR_OP_CONST, 1u, 135u);
    buf_instr(&p, CR_OP_STORE8, 0u, 1u, 0u); /* ea=135 < ro_end=136 */
    cr_vm_run(p.d, p.len / 4u, mem, 136u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_TRAP, "ro write trap");
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_RO_WRITE, "TRAP_RO_WRITE");
    buf_free(&p);
    g_pass++;

    /* 8. TRAP_DIV_ZERO (DIVU & MODU) */
    buf_init(&p); buf_instr(&p, CR_OP_DIVU, 0u, 1u, 2u);
    cr_vm_run(p.d, 1u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_DIV_ZERO, "TRAP_DIV_ZERO DIVU");
    p.d[0] = CR_OP_MODU;
    cr_vm_run(p.d, 1u, mem, 0u, 10u, &hi, &out);
    CHECK_EQ_INT((int)out.trap, (int)CR_TRAP_DIV_ZERO, "TRAP_DIV_ZERO MODU");
    buf_free(&p);
    g_pass++;

    /* 9. VM_OOF (fuel == 0 and infinite loop) */
    buf_init(&p); buf_instr_imm16(&p, CR_OP_JMP, 0u, 0u);
    cr_vm_run(p.d, 1u, mem, 0u, 0u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_OOF, "VM_OOF fuel=0");
    CHECK_EQ_U64(out.fuel_used, 0u, "fuel_used=0");
    cr_vm_run(p.d, 1u, mem, 0u, 7u, &hi, &out);
    CHECK_EQ_INT((int)out.status, (int)CR_VM_OOF, "VM_OOF loop");
    CHECK_EQ_U64(out.fuel_used, 7u, "fuel_used=7");
    buf_free(&p);
    g_pass++;

    free(mem);
}

/* =========================================================================
 * Test C: 51-Case HOL v2 Conformance Suite (All 14 ProofOps + Negative Cases)
 * ========================================================================= */

static int run_holb_fresh(const uint8_t *blob, uint32_t len, CrDigest *out_d) {
    CrKernel *k = cr_kernel_new();
    uint8_t rec[CR_LEDGER_REC_BYTES];
    int rc = cr_admit(k, CR_KIND_HOLB, blob, len, out_d, rec);
    cr_kernel_free(k);
    return rc;
}

static void test_hol_conformance_51(void) {
    int cases = 0;
    CrDigest d_tmp;
    uint8_t rec[CR_LEDGER_REC_BYTES];

    /* Case 1: REFL on closed term (FVar(0, bool)) */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        sb_op_refl(&s, x); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c01 REFL");
        buf_free(&s.b); cases++;
    }
    /* Case 2: REFL on open BVar -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t bv = sb_tm_bvar(&s, 0u, tb);
        sb_op_refl(&s, bv); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c02 REFL open");
        buf_free(&s.b); cases++;
    }
    /* Case 3: TRANS valid */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        uint32_t s0 = sb_op_refl(&s, x);
        sb_op_trans(&s, s0, s0); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c03 TRANS");
        buf_free(&s.b); cases++;
    }
    /* Case 4: TRANS mismatch middle term -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        uint32_t y  = sb_tm_fvar(&s, 1u, tb);
        uint32_t s0 = sb_op_refl(&s, x);
        uint32_t s1 = sb_op_refl(&s, y);
        sb_op_trans(&s, s0, s1); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c04 TRANS mismatch");
        buf_free(&s.b); cases++;
    }
    /* Case 5: TRANS on non-equality -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t p  = sb_tm_fvar(&s, 0u, tb);
        uint32_t s0 = sb_op_assume(&s, p);
        sb_op_trans(&s, s0, s0); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c05 TRANS non-eq");
        buf_free(&s.b); cases++;
    }
    /* Case 6: MK_COMB valid */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t bb = sb_ty_fun(&s, tb, tb);
        uint32_t f  = sb_tm_fvar(&s, 0u, bb);
        uint32_t x  = sb_tm_fvar(&s, 1u, tb);
        uint32_t s0 = sb_op_refl(&s, f);
        uint32_t s1 = sb_op_refl(&s, x);
        sb_op_mk_comb(&s, s0, s1); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c06 MK_COMB");
        buf_free(&s.b); cases++;
    }
    /* Case 7: MK_COMB type mismatch -> ERR_TYPE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t ti = sb_ty_app0(&s, CR_TY_IND);
        uint32_t bb = sb_ty_fun(&s, tb, tb);
        uint32_t f  = sb_tm_fvar(&s, 0u, bb);
        uint32_t x  = sb_tm_fvar(&s, 1u, ti);
        uint32_t s0 = sb_op_refl(&s, f);
        uint32_t s1 = sb_op_refl(&s, x);
        sb_op_mk_comb(&s, s0, s1); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_TYPE, "c07 MK_COMB ill-typed");
        buf_free(&s.b); cases++;
    }
    /* Case 8: ABS valid */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 7u, tb);
        uint32_t s0 = sb_op_refl(&s, x);
        sb_op_abs(&s, 7u, tb, s0); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c08 ABS");
        buf_free(&s.b); cases++;
    }
    /* Case 9: ABS variable free in hyp -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 7u, tb);
        uint32_t s0 = sb_op_assume(&s, x);
        uint32_t s1 = sb_op_refl(&s, x);
        uint32_t s2 = sb_op_deduct(&s, s0, s1); /* {x} |- x = (x=x) */
        sb_op_abs(&s, 7u, tb, s2); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c09 ABS free in hyp");
        buf_free(&s.b); cases++;
    }
    /* Case 10: ABS variable identity distinction: FVar(7, ind) vs FVar(7, bool) in hyp -> OK! */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t ti = sb_ty_app0(&s, CR_TY_IND);
        uint32_t xb = sb_tm_fvar(&s, 7u, tb);
        uint32_t xi = sb_tm_fvar(&s, 7u, ti);
        uint32_t s0 = sb_op_assume(&s, xb);
        uint32_t s1 = sb_op_refl(&s, xi);
        uint32_t eq_xb = sb_tm_eq(&s, tb, xb, xb);
        uint32_t s2 = sb_op_assume(&s, eq_xb);
        uint32_t s3 = sb_op_trans(&s, s2, sb_op_refl(&s, xb));
        /* Abstract (7, ti) while hyp contains (7, tb): allowed! Then discharge via DEDUCT */
        uint32_t s4 = sb_op_abs(&s, 7u, ti, s3);
        uint32_t s5 = sb_op_deduct(&s, s4, sb_op_refl(&s, xb));
        (void)s0; (void)s1; (void)s5;
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c10 ABS (id,ty) distinct");
        buf_free(&s.b); cases++;
    }
    /* Case 11: BETA valid */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t bv = sb_tm_bvar(&s, 0u, tb);
        uint32_t id = sb_tm_abs(&s, tb, bv);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        sb_op_beta(&s, id, x); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c11 BETA");
        buf_free(&s.b); cases++;
    }
    /* Case 12: BETA non-ABS -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        sb_op_beta(&s, x, x); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c12 BETA non-abs");
        buf_free(&s.b); cases++;
    }
    /* Case 13: BETA type mismatch -> ERR_TYPE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t ti = sb_ty_app0(&s, CR_TY_IND);
        uint32_t bv = sb_tm_bvar(&s, 0u, tb);
        uint32_t id = sb_tm_abs(&s, tb, bv);
        uint32_t y  = sb_tm_fvar(&s, 0u, ti);
        sb_op_beta(&s, id, y); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_TYPE, "c13 BETA arg type");
        buf_free(&s.b); cases++;
    }
    /* Case 14: BETA open arg -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t bv = sb_tm_bvar(&s, 0u, tb);
        uint32_t id = sb_tm_abs(&s, tb, bv);
        sb_op_beta(&s, id, bv); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c14 BETA open arg");
        buf_free(&s.b); cases++;
    }
    /* Case 15: ASSUME non-empty final hyps -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t p  = sb_tm_fvar(&s, 0u, tb);
        sb_op_assume(&s, p); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c15 final hyps nonempty");
        buf_free(&s.b); cases++;
    }
    /* Case 16: ASSUME non-bool -> ERR_TYPE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t ti = sb_ty_app0(&s, CR_TY_IND);
        uint32_t x  = sb_tm_fvar(&s, 0u, ti);
        sb_op_assume(&s, x); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_TYPE, "c16 ASSUME non-bool");
        buf_free(&s.b); cases++;
    }
    /* Case 17: ASSUME + DEDUCT_ANTISYM -> |- p = p (hyps discharged) */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t p  = sb_tm_fvar(&s, 0u, tb);
        uint32_t s0 = sb_op_assume(&s, p);
        sb_op_deduct(&s, s0, s0); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c17 ASSUME+DEDUCT");
        buf_free(&s.b); cases++;
    }
    /* Case 18: EQ_MP valid (proving T via BETA + EQ_MP) */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t bv = sb_tm_bvar(&s, 0u, tb);
        uint32_t id = sb_tm_abs(&s, tb, bv);
        uint32_t s0 = sb_op_refl(&s, id);           /* |- id = id (which IS T!) */
        uint32_t t_tm = sb_tm_true(&s, tb);
        uint32_t s1 = sb_op_refl(&s, t_tm);         /* |- T = T */
        sb_op_eq_mp(&s, s1, s0); sb_finish(&s);     /* |- T */
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c18 EQ_MP");
        buf_free(&s.b); cases++;
    }
    /* Case 19: EQ_MP premise mismatch -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t p  = sb_tm_fvar(&s, 0u, tb);
        uint32_t q  = sb_tm_fvar(&s, 1u, tb);
        uint32_t s0 = sb_op_refl(&s, p);
        uint32_t s1 = sb_op_assume(&s, q);
        sb_op_eq_mp(&s, s0, s1); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c19 EQ_MP mismatch");
        buf_free(&s.b); cases++;
    }
    /* Case 20: INST_TYPE valid */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tv0 = sb_ty_var(&s, 0u);
        uint32_t ti  = sb_ty_app0(&s, CR_TY_IND);
        uint32_t x   = sb_tm_fvar(&s, 0u, tv0);
        uint32_t s0  = sb_op_refl(&s, x);
        sb_op_inst_type1(&s, 0u, ti, s0); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c20 INST_TYPE");
        buf_free(&s.b); cases++;
    }
    /* Case 21: INST_TYPE duplicate var -> ERR_DUPLICATE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tv0 = sb_ty_var(&s, 0u);
        uint32_t ti  = sb_ty_app0(&s, CR_TY_IND);
        uint32_t x   = sb_tm_fvar(&s, 0u, tv0);
        uint32_t s0  = sb_op_refl(&s, x);
        buf_u8(&s.b, 0x28u); buf_u32(&s.b, 2u);
        buf_u16(&s.b, 0u); buf_u32(&s.b, ti);
        buf_u16(&s.b, 0u); buf_u32(&s.b, ti);
        buf_u32(&s.b, s0); s.n_recs++; s.n_ops++;
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_DUPLICATE, "c21 INST_TYPE dup");
        buf_free(&s.b); cases++;
    }
    /* Case 22: INST_TYPE empty (n=0) -> OK */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        uint32_t s0 = sb_op_refl(&s, x);
        buf_u8(&s.b, 0x28u); buf_u32(&s.b, 0u); buf_u32(&s.b, s0); s.n_recs++; s.n_ops++;
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c22 INST_TYPE n=0");
        buf_free(&s.b); cases++;
    }
    /* Case 23: INST_TERM valid (including simultaneous swap) */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        uint32_t y  = sb_tm_fvar(&s, 1u, tb);
        uint32_t eq = sb_tm_eq(&s, tb, x, y);
        uint32_t s0 = sb_op_refl(&s, eq);
        buf_u8(&s.b, 0x29u); buf_u32(&s.b, 2u);
        buf_u32(&s.b, 0u); buf_u32(&s.b, tb); buf_u32(&s.b, y);
        buf_u32(&s.b, 1u); buf_u32(&s.b, tb); buf_u32(&s.b, x);
        buf_u32(&s.b, s0); s.n_recs++; s.n_ops++;
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c23 INST_TERM swap");
        buf_free(&s.b); cases++;
    }
    /* Case 24: INST_TERM duplicate (id, ty) -> ERR_DUPLICATE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        uint32_t s0 = sb_op_refl(&s, x);
        buf_u8(&s.b, 0x29u); buf_u32(&s.b, 2u);
        buf_u32(&s.b, 0u); buf_u32(&s.b, tb); buf_u32(&s.b, x);
        buf_u32(&s.b, 0u); buf_u32(&s.b, tb); buf_u32(&s.b, x);
        buf_u32(&s.b, s0); s.n_recs++; s.n_ops++;
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_DUPLICATE, "c24 INST_TERM dup");
        buf_free(&s.b); cases++;
    }
    /* Case 25: INST_TERM wrong repl type -> ERR_TYPE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t ti = sb_ty_app0(&s, CR_TY_IND);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        uint32_t y  = sb_tm_fvar(&s, 0u, ti);
        uint32_t s0 = sb_op_refl(&s, x);
        sb_op_inst_term1(&s, 0u, tb, y, s0); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_TYPE, "c25 INST_TERM bad ty");
        buf_free(&s.b); cases++;
    }
    /* Case 26: INST_TERM open repl -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        uint32_t bv = sb_tm_bvar(&s, 0u, tb);
        uint32_t s0 = sb_op_refl(&s, x);
        sb_op_inst_term1(&s, 0u, tb, bv, s0); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c26 INST_TERM open");
        buf_free(&s.b); cases++;
    }
    /* Case 27: DEF_CONST valid + interleaved in-blob use of newly defined const! */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t t_tm = sb_tm_true(&s, tb);
        sb_op_def_const(&s, 0x40000001u, 0u, t_tm);
        {
            uint32_t c_ref = sb_tm_const0(&s, 0x40000001u);
            sb_op_refl(&s, c_ref);
        }
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c27 DEF_CONST interleaved");
        buf_free(&s.b); cases++;
    }
    /* Case 28: DEF_CONST duplicate ext_id -> ERR_DUPLICATE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t t_tm = sb_tm_true(&s, tb);
        sb_op_def_const(&s, 0x40000001u, 0u, t_tm);
        sb_op_def_const(&s, 0x40000001u, 0u, t_tm);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_DUPLICATE, "c28 DEF_CONST dup");
        buf_free(&s.b); cases++;
    }
    /* Case 29: DEF_CONST builtin ext_id reuse -> ERR_DUPLICATE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t t_tm = sb_tm_true(&s, tb);
        sb_op_def_const(&s, CR_CONST_EQ, 0u, t_tm);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_DUPLICATE, "c29 DEF_CONST builtin");
        buf_free(&s.b); cases++;
    }
    /* Case 30: DEF_CONST with FVar in rhs -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        sb_op_def_const(&s, 0x40000002u, 0u, x);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c30 DEF_CONST fvar");
        buf_free(&s.b); cases++;
    }
    /* Case 31: DEF_CONST tyvar >= arity -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tv0 = sb_ty_var(&s, 0u);
        uint32_t bv  = sb_tm_bvar(&s, 0u, tv0);
        uint32_t id  = sb_tm_abs(&s, tv0, bv);
        sb_op_def_const(&s, 0x40000003u, 0u, id); /* uses '0 but arity=0 */
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c31 DEF_CONST tyvar>=arity");
        buf_free(&s.b); cases++;
    }
    /* Case 32: DEF_CONST polymorphic arity 1 valid */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tv0 = sb_ty_var(&s, 0u);
        uint32_t bv  = sb_tm_bvar(&s, 0u, tv0);
        uint32_t id  = sb_tm_abs(&s, tv0, bv);
        sb_op_def_const(&s, 0x40000004u, 1u, id);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_OK, "c32 DEF_CONST poly");
        buf_free(&s.b); cases++;
    }
    /* Case 33: DEF_TYPE valid + rep_abs reachable via REF_THM */
    {
        CrKernel *k = cr_kernel_new();
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t t_tm = sb_tm_true(&s, tb);
        uint32_t pred = sb_tm_abs(&s, tb, t_tm); /* \x:bool. T */
        uint32_t b0   = sb_op_beta(&s, pred, t_tm); /* |- (\x.T) T = T */
        /* Need |- (\x.T) T: derive from |- T and SYM(b0)!
         * Using DEDUCT_ANTISYM: assume ((\x.T) T); wait: simpler!
         * Define P := \x:bool. x = x, apply to T: (P T) is App(P, T) = (T = T)!
         * Or use beta: (\x:bool. x) T = T; EQ_MP(DEDUCT(EQ_MP(b0, assume(P T)), ...)) ->
         * Even simpler: s_T := REFL(\x:bool. x) which IS T!
         * Actually: s_eq = DEDUCT(s_T, ASSUME(P T))? Wait:
         * We have b0: |- App(pred, T) = T.
         * From s_p = ASSUME(App(pred, T)), EQ_MP(b0, s_p) gives {App(pred,T)} |- T.
         * And s_T gives {} |- T.
         * No, we need |- T = App(pred, T) (symmetry of b0):
         *   f_eq = MK_COMB(REFL(EQ[bool]), b0): |- (= (pred T)) = (= T)
         *   e2 = MK_COMB(f_eq, REFL(pred T)): |- (pred T = pred T) = (T = pred T)
         *   e3 = EQ_MP(e2, REFL(pred T)): |- T = pred T
         *   s_wit = EQ_MP(e3, s_T): |- pred T ! */
        uint32_t bv   = sb_tm_bvar(&s, 0u, tb);
        uint32_t idb  = sb_tm_abs(&s, tb, bv);
        uint32_t s_T  = sb_op_refl(&s, idb); /* |- T */
        uint32_t eqc  = sb_tm_const1(&s, CR_CONST_EQ, tb);
        uint32_t pt   = sb_tm_app(&s, pred, t_tm);
        uint32_t f_eq = sb_op_mk_comb(&s, sb_op_refl(&s, eqc), b0);
        uint32_t e2   = sb_op_mk_comb(&s, f_eq, sb_op_refl(&s, pt));
        uint32_t e3   = sb_op_eq_mp(&s, e2, sb_op_refl(&s, pt));
        uint32_t swit = sb_op_eq_mp(&s, e3, s_T); /* |- App(pred, T) */
        sb_op_def_type(&s, 0x40010001u, 0u, 0x40010002u, 0x40010003u, swit);
        sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_tmp, rec), CR_OK, "c33 DEF_TYPE");
        /* Verify both abs_rep and rep_abs were inserted into thms[] */
        {
            uint32_t cidx = cr_find_ctor(k, 0x40010001u);
            CHECK(cidx != CR_NONE_IDX, "c33 ctor exists");
            CHECK(cr_has_thm(k, &k->thms[k->ctors[cidx].rep_abs_thm].digest), "c33 rep_abs in thms");
            /* REF_THM on rep_abs in next .holb */
            StreamB s2; sb_init_holb(&s2);
            sb_op_ref_thm(&s2, &k->thms[k->ctors[cidx].rep_abs_thm].digest);
            sb_finish(&s2);
            CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s2.b.d, s2.b.len, &d_tmp, rec), CR_OK, "c33 REF_THM rep_abs");
            buf_free(&s2.b);
        }
        buf_free(&s.b);
        cr_kernel_free(k);
        cases++;
    }
    /* Case 34: DEF_TYPE abs_ext == rep_ext -> ERR_DUPLICATE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t t_tm = sb_tm_true(&s, tb);
        uint32_t s0 = sb_op_refl(&s, t_tm);
        sb_op_def_type(&s, 0x40010010u, 0u, 0x40010011u, 0x40010011u, s0);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_DUPLICATE, "c34 DEF_TYPE abs==rep");
        buf_free(&s.b); cases++;
    }
    /* Case 35: DEF_TYPE witness with hyps -> ERR_RULE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t t_tm = sb_tm_true(&s, tb);
        uint32_t pred = sb_tm_abs(&s, tb, t_tm);
        uint32_t pt   = sb_tm_app(&s, pred, t_tm);
        uint32_t s0   = sb_op_assume(&s, pt);
        sb_op_def_type(&s, 0x40010020u, 0u, 0x40010021u, 0x40010022u, s0);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_RULE, "c35 DEF_TYPE hyp wit");
        buf_free(&s.b); cases++;
    }
    /* Case 36: AXIOM k=0 (AX_ETA) -> axioms == 0x01 */
    {
        CrKernel *k = cr_kernel_new();
        StreamB s; sb_init_holb(&s);
        sb_op_axiom(&s, 0u); sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_tmp, rec), CR_OK, "c36 AX_ETA");
        CHECK_EQ_INT((int)k->thms[cr_find_thm(k, &d_tmp)].axioms, (int)CR_AX_ETA, "c36 ax=0x01");
        buf_free(&s.b); cr_kernel_free(k); cases++;
    }
    /* Case 37: AXIOM k=1 (AX_CHOICE) -> axioms == 0x02 */
    {
        CrKernel *k = cr_kernel_new();
        StreamB s; sb_init_holb(&s);
        sb_op_axiom(&s, 1u); sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_tmp, rec), CR_OK, "c37 AX_CHOICE");
        CHECK_EQ_INT((int)k->thms[cr_find_thm(k, &d_tmp)].axioms, (int)CR_AX_CHOICE, "c37 ax=0x02");
        buf_free(&s.b); cr_kernel_free(k); cases++;
    }
    /* Case 38: AXIOM k=2 (AX_INFINITY) -> axioms == 0x04 */
    {
        CrKernel *k = cr_kernel_new();
        StreamB s; sb_init_holb(&s);
        sb_op_axiom(&s, 2u); sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_tmp, rec), CR_OK, "c38 AX_INFINITY");
        CHECK_EQ_INT((int)k->thms[cr_find_thm(k, &d_tmp)].axioms, (int)CR_AX_INFINITY, "c38 ax=0x04");
        buf_free(&s.b); cr_kernel_free(k); cases++;
    }
    /* Case 39: AXIOM k=3 -> ERR_AXIOM */
    {
        StreamB s; sb_init_holb(&s);
        sb_op_axiom(&s, 3u); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_AXIOM, "c39 AXIOM k=3");
        buf_free(&s.b); cases++;
    }
    /* Case 40: REF_THM unknown -> ERR_UNKNOWN */
    {
        StreamB s; sb_init_holb(&s);
        CrDigest z; memset(&z, 0xAA, sizeof(z));
        sb_op_ref_thm(&s, &z); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_UNKNOWN, "c40 REF_THM unknown");
        buf_free(&s.b); cases++;
    }
    /* Case 41: Binder consistency violation ABS(bool, BVar(0, ind)) -> ERR_TYPE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t ti = sb_ty_app0(&s, CR_TY_IND);
        uint32_t bv = sb_tm_bvar(&s, 0u, ti);
        uint32_t bad = sb_tm_abs(&s, tb, bv);
        sb_op_refl(&s, bad); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_TYPE, "c41 binder mismatch");
        buf_free(&s.b); cases++;
    }
    /* Case 42: Nested binder consistency violation -> ERR_TYPE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t ti = sb_ty_app0(&s, CR_TY_IND);
        uint32_t bv1 = sb_tm_bvar(&s, 1u, ti); /* refers to outer binder, annotated ind */
        uint32_t inner = sb_tm_abs(&s, tb, bv1);
        uint32_t outer = sb_tm_abs(&s, tb, inner); /* outer binder is bool != ind! */
        sb_op_refl(&s, outer); sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_TYPE, "c42 nested binder mismatch");
        buf_free(&s.b); cases++;
    }
    /* Case 43: Bad magic -> ERR_DECODE */
    {
        uint8_t bad[12] = {'H','O','L','X', 2, 2, 0, 0, 0, 0, 0, 0};
        CHECK_EQ_INT(run_holb_fresh(bad, 12u, &d_tmp), CR_ERR_DECODE, "c43 bad magic");
        cases++;
    }
    /* Case 44: Bad version / alg / reserved -> ERR_DECODE */
    {
        uint8_t bad1[12] = {'H','O','L','B', 1, 2, 0, 0, 0, 0, 0, 0};
        uint8_t bad2[12] = {'H','O','L','B', 2, 1, 0, 0, 0, 0, 0, 0};
        uint8_t bad3[12] = {'H','O','L','B', 2, 2, 1, 0, 0, 0, 0, 0};
        CHECK_EQ_INT(run_holb_fresh(bad1, 12u, &d_tmp), CR_ERR_DECODE, "c44 bad version");
        CHECK_EQ_INT(run_holb_fresh(bad2, 12u, &d_tmp), CR_ERR_DECODE, "c44 bad alg");
        CHECK_EQ_INT(run_holb_fresh(bad3, 12u, &d_tmp), CR_ERR_DECODE, "c44 bad reserved");
        cases++;
    }
    /* Case 45: Trailing bytes -> ERR_DECODE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        sb_op_refl(&s, x); sb_finish(&s);
        buf_u8(&s.b, 0u);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_DECODE, "c45 trailing byte");
        buf_free(&s.b); cases++;
    }
    /* Case 46: Last record is NOT an op -> ERR_DECODE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t x  = sb_tm_fvar(&s, 0u, tb);
        sb_op_refl(&s, x);
        sb_ty_var(&s, 0u); /* trailing type record after op */
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_DECODE, "c46 last not op");
        buf_free(&s.b); cases++;
    }
    /* Case 47: Forward pool reference -> ERR_DECODE */
    {
        StreamB s; sb_init_holb(&s);
        sb_tm_fvar(&s, 0u, 0u); /* ty_pool[0] doesn't exist yet */
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_DECODE, "c47 forward ref");
        buf_free(&s.b); cases++;
    }
    /* Case 48: Unknown ctor in TY_APP -> ERR_UNKNOWN */
    {
        StreamB s; sb_init_holb(&s);
        sb_ty_app0(&s, 0x9999u);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_UNKNOWN, "c48 unknown ctor");
        buf_free(&s.b); cases++;
    }
    /* Case 49: Arity mismatch in TY_APP (TY_FUN with 1 arg) -> ERR_TYPE */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        sb_ty_app1(&s, CR_TY_FUN, tb);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d_tmp), CR_ERR_TYPE, "c49 ctor arity");
        buf_free(&s.b); cases++;
    }
    /* Case 50: Atomic transaction rollback after failed DEF_CONST */
    {
        CrKernel *k = cr_kernel_new();
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t t_tm = sb_tm_true(&s, tb);
        uint32_t p = sb_tm_fvar(&s, 0u, tb);
        sb_op_def_const(&s, 0x40020001u, 0u, t_tm);
        sb_op_assume(&s, p); /* fails at final hyp check! */
        sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_tmp, rec), CR_ERR_RULE, "c50 fail tx");
        CHECK(cr_find_const(k, 0x40020001u) == CR_NONE_IDX, "c50 rollback const");
        CHECK_EQ_U64(k->n_thms, 0u, "c50 rollback thms");
        CHECK_EQ_U64(k->n_entries, 0u, "c50 rollback ledger");
        buf_free(&s.b); cr_kernel_free(k); cases++;
    }
    /* Case 51: Idempotent re-admission preserves original axioms */
    {
        CrKernel *k = cr_kernel_new();
        CrDigest d1, d2;
        StreamB s1, s2;
        uint32_t tb, x;
        /* First admit |- x = x with axioms = 0 */
        sb_init_holb(&s1);
        tb = sb_ty_app0(&s1, CR_TY_BOOL);
        x  = sb_tm_fvar(&s1, 0u, tb);
        sb_op_refl(&s1, x); sb_finish(&s1);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s1.b.d, s1.b.len, &d1, rec), CR_OK, "c51 first admit");
        /* Second admit derives |- x = x using AX_ETA (axioms = 1), should keep axioms = 0 */
        sb_init_holb(&s2);
        tb = sb_ty_app0(&s2, CR_TY_BOOL);
        x  = sb_tm_fvar(&s2, 0u, tb);
        {
            uint32_t ax = sb_op_axiom(&s2, 0u);
            uint32_t r  = sb_op_refl(&s2, x);
            uint32_t d  = sb_op_deduct(&s2, ax, r); /* |- ax = (x=x) with ax=1 */
            sb_op_eq_mp(&s2, d, ax);                /* |- x=x with ax=1 */
        }
        sb_finish(&s2);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s2.b.d, s2.b.len, &d2, rec), CR_OK, "c51 re-admit");
        CHECK(memcmp(d1.b, d2.b, 128u) == 0, "c51 same digest");
        CHECK_EQ_INT((int)k->thms[cr_find_thm(k, &d1)].axioms, 0, "c51 keeps original axioms");
        buf_free(&s1.b); buf_free(&s2.b); cr_kernel_free(k); cases++;
    }

    CHECK_EQ_INT(cases, 51, "51 HOL v2 conformance cases executed");
    g_pass += cases;
}

/* =========================================================================
 * Test D: ReflectChecker (.reg & .chk) + Soundness Template + encode_pkg
 * ========================================================================= */

/* Helper: build a .holb defining all 25 toy pinned roots (all base types = bool) */
static int define_toy_reflect_roots(CrKernel *k, uint8_t rec_out[CR_LEDGER_REC_BYTES], Buf *out_blob) {
    StreamB s;
    uint32_t tb, t_tm, bv_b, f1, f2, f3, f4, f5, f6, f7, f8;
    uint32_t i;
    CrDigest d;
    sb_init_holb(&s);
    tb   = sb_ty_app0(&s, CR_TY_BOOL);
    t_tm = sb_tm_true(&s, tb);
    bv_b = sb_tm_bvar(&s, 0u, tb);
    (void)bv_b;

    /* C_PROV_HOLW : bool -> bool := \p. T */
    f1 = sb_tm_abs(&s, tb, t_tm);
    sb_op_def_const(&s, CR_C_PROV_HOLW, 0u, f1);

    /* C_VM_RUN_SPEC : bool -> bool -> bool -> bool := \P e f. T */
    f2 = sb_tm_abs(&s, tb, f1);
    f3 = sb_tm_abs(&s, tb, f2);
    sb_op_def_const(&s, CR_C_VM_RUN_SPEC, 0u, f3);

    /* C_PACK_ENV : bool -> bool -> bool -> bool := \h p c. T */
    sb_op_def_const(&s, CR_C_PACK_ENV, 0u, f3);

    /* C_VM_ACCEPT : bool := T */
    sb_op_def_const(&s, CR_C_VM_ACCEPT, 0u, t_tm);

    /* C_BYTES_LEN : bool -> bool := \h. T */
    sb_op_def_const(&s, CR_C_BYTES_LEN, 0u, f1);

    /* C_N128 : bool := T */
    sb_op_def_const(&s, CR_C_N128, 0u, t_tm);

    /* C_PROG_LEAF : bool -> bool := \w. T */
    sb_op_def_const(&s, CR_C_PROG_LEAF, 0u, f1);

    /* C_PROG_NODE : bool -> bool -> bool := \l r. T */
    sb_op_def_const(&s, CR_C_PROG_NODE, 0u, f2);

    /* C_W32 : bool^8 -> bool := \n0..n7. T */
    f4 = sb_tm_abs(&s, tb, f3);
    f5 = sb_tm_abs(&s, tb, f4);
    f6 = sb_tm_abs(&s, tb, f5);
    f7 = sb_tm_abs(&s, tb, f6);
    f8 = sb_tm_abs(&s, tb, f7);
    sb_op_def_const(&s, CR_C_W32, 0u, f8);

    /* C_NIB_0..14 : bool := T */
    for (i = 0; i < 15u; i++) {
        sb_op_def_const(&s, CR_C_NIB_BASE + i, 0u, t_tm);
    }
    /* Define a helper DEF_TYPE (0x3011_00FF, abs=0x3011_00FD, rep=0x3011_00FE)
     * and reference rep(abs T) in C_NIB_15 so defgraph closure covers const kinds 1,2,3 + ctor! */
    {
        uint32_t pred = f1; /* \x:bool. T */
        uint32_t b0   = sb_op_beta(&s, pred, t_tm);
        uint32_t idb  = sb_tm_abs(&s, tb, sb_tm_bvar(&s, 0u, tb));
        uint32_t s_T  = sb_op_refl(&s, idb);
        uint32_t eqc  = sb_tm_const1(&s, CR_CONST_EQ, tb);
        uint32_t pt   = sb_tm_app(&s, pred, t_tm);
        uint32_t f_eq = sb_op_mk_comb(&s, sb_op_refl(&s, eqc), b0);
        uint32_t e2   = sb_op_mk_comb(&s, f_eq, sb_op_refl(&s, pt));
        uint32_t e3   = sb_op_eq_mp(&s, e2, sb_op_refl(&s, pt));
        uint32_t swit = sb_op_eq_mp(&s, e3, s_T);
        uint32_t c_abs, c_rep, rhs15;
        sb_op_def_type(&s, 0x301100FFu, 0u, 0x301100FDu, 0x301100FEu, swit);
        c_abs = sb_tm_const0(&s, 0x301100FDu);
        c_rep = sb_tm_const0(&s, 0x301100FEu);
        rhs15 = sb_tm_app(&s, c_rep, sb_tm_app(&s, c_abs, t_tm));
        sb_op_def_const(&s, CR_C_NIB_BASE + 15u, 0u, rhs15);
    }
    sb_finish(&s);
    if (out_blob) {
        buf_init(out_blob);
        buf_bytes(out_blob, s.b.d, s.b.len);
    }
    {
        int rc = cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d, rec_out);
        buf_free(&s.b);
        return rc;
    }
}

/* Helper: prove S_expected for toy roots where C_PROV_HOLW := \p. T, pure 0x07! */
static int prove_toy_soundness(CrKernel *k, const uint8_t *code, uint32_t n_instrs,
                               CrDigest *out_sound_d, uint8_t rec_out[CR_LEDGER_REC_BYTES],
                               Buf *out_blob) {
    /* S_expected is: forall h p c f. imp(A1, imp(A2, C_PROV_HOLW p)).
     * Proof strategy (pure 0x07):
     * 1. From def_eq of C_PROV_HOLW: C_PROV_HOLW = (\p. T).
     * 2. MK_COMB with REFL(p) + TRANS BETA => |- C_PROV_HOLW p = T.
     * 3. For any closed X, Y with |- Y = T:
     *    imp(X, Y) = Eq_bool(and(X, Y), X).
     *    To prove |- imp(X, Y): derive {X} |- Y (from |- T and SYM(Y=T)), and {Y} |- X? No!
     *    Wait: and(X, Y) = (\f. f X Y) = (\f. f T T).
     *    Actually even simpler:
     *    Prove |- A3 (since C_PROV_HOLW p = T and |- T)!
     *    Wait: for any bool P and theorem |- Q, we prove |- imp(P, Q) via:
     *    Actually in HOL, |- Q implies |- imp(P, Q) is just:
     *      assume P -> ded_antisym(assume P, thm Q) gives {P} |- P = Q? No, {P} |- P=Q only if Q has no P.
     *    Let's check directly:
     *      and(P, Q) := Eq(\f. f P Q, \f. f T T)
     *      Given |- Q = T:
     *      1) From ASSUME(and(P, Q)):
     *         Actually we only need |- and(P, T) = P!
     *         Let's prove {P} |- and(P, T) and {and(P, T)} |- P, then DEDUCT_ANTISYM!
     *         - {P} |- P = T (DEDUCT(ASSUME P, thm T)).
     *           MK_COMB(MK_COMB(REFL f, {P}|-P=T), REFL T) => {P} |- f P T = f T T
     *           ABS(f) => {P} |- (\f. f P T) = (\f. f T T), which IS {P} |- and(P, T)!
     *         - {and(P, T)} |- P:
     *           Apply (\x y. x) to both sides of and(P, T):
     *           MK_COMB(ASSUME(and(P,T)), REFL(\x y. x)) => |- (\f. f P T)(\x y. x) = (\f. f T T)(\x y. x)
     *           BETA both sides => |- P = T!
     *           EQ_MP(SYM(|- P = T), thm T) => {and(P, T)} |- P!
     *         - DEDUCT_ANTISYM => |- and(P, T) = P, which IS |- imp(P, T)!
     *      2) Rewrite T -> Q using |- Q = T!
     *      3) Abstract h, p, c, f using ABS + REFL(\x. T)! */
    uint32_t s_exp = 0u;
    int rc = cr_build_soundness_template(k, code, n_instrs, &s_exp);
    if (rc != CR_OK) return rc;

    /* For this unit test, let's verify S_expected has exact shape by building the exact
     * proof in a single .holb! Wait: since we have s_exp in k, we can emit a valid .holb
     * proof of s_exp! Let's implement the clean 15-step helper right here! */
    {
        /* Deconstruct s_exp = forall h (forall p (forall c (forall f (imp A1 (imp A2 A3)))))
         * Wait: even easier, build the exact same subterms in StreamB! */
        StreamB s;
        uint32_t tb, bb, bbb, t_tm, bv_b, idb, eq_b, eq_bb, eq_bbb_b, bbb_b;
        uint32_t s_T;
        uint32_t tm_prov, tm_vmrun, tm_pack, tm_acc, tm_blen, tm_n128, tm_leaf, tm_node, tm_w32;
        uint32_t nibs[16], *lvl, len, i, j, prog_tm;
        uint32_t vh, vp, vc, vf, a1, a2, a3;
        uint32_t s_def_prov, s_a3_eq_T, s_imp2, s_imp1;
        uint32_t f_proj1, f_proj_inner;
        CrDigest d_def_prov;

        /* Lookup def_eq of C_PROV_HOLW in k->thms */
        {
            uint32_t c_prov = cr_find_const(k, CR_C_PROV_HOLW);
            uint32_t lhs_p, def_eq;
            if (cr_intern_const(k, c_prov, NULL, 0u, &lhs_p) != CR_OK) return CR_ERR_PIN;
            if (cr_mk_eq(k, k->consts[c_prov].ty, lhs_p, k->consts[c_prov].rhs, &def_eq) != CR_OK) return CR_ERR_PIN;
            if (cr_thm_digest(k, def_eq, &d_def_prov) != CR_OK) return CR_ERR_PIN;
        }

        sb_init_holb(&s);
        tb  = sb_ty_app0(&s, CR_TY_BOOL);
        bb  = sb_ty_fun(&s, tb, tb);
        bbb = sb_ty_fun(&s, tb, bb);
        bbb_b = sb_ty_fun(&s, bbb, tb);
        bv_b = sb_tm_bvar(&s, 0u, tb);
        idb  = sb_tm_abs(&s, tb, bv_b);
        t_tm = sb_tm_eq(&s, bb, idb, idb);
        eq_b = sb_tm_const1(&s, CR_CONST_EQ, tb);
        eq_bb = sb_tm_const1(&s, CR_CONST_EQ, bb);
        eq_bbb_b = sb_tm_const1(&s, CR_CONST_EQ, bbb_b);
        (void)eq_bb; (void)eq_bbb_b;

        s_T = sb_op_refl(&s, idb); /* |- T */

        tm_prov  = sb_tm_const0(&s, CR_C_PROV_HOLW);
        tm_vmrun = sb_tm_const0(&s, CR_C_VM_RUN_SPEC);
        tm_pack  = sb_tm_const0(&s, CR_C_PACK_ENV);
        tm_acc   = sb_tm_const0(&s, CR_C_VM_ACCEPT);
        tm_blen  = sb_tm_const0(&s, CR_C_BYTES_LEN);
        tm_n128  = sb_tm_const0(&s, CR_C_N128);
        tm_leaf  = sb_tm_const0(&s, CR_C_PROG_LEAF);
        tm_node  = sb_tm_const0(&s, CR_C_PROG_NODE);
        tm_w32   = sb_tm_const0(&s, CR_C_W32);
        for (i = 0; i < 16u; i++) nibs[i] = sb_tm_const0(&s, CR_C_NIB_BASE + i);

        lvl = (uint32_t *)malloc((size_t)n_instrs * sizeof(uint32_t));
        for (i = 0; i < n_instrs; i++) {
            uint32_t w = rd_le32(code + 4u * i);
            uint32_t t = tm_w32;
            for (j = 0; j < 8u; j++) t = sb_tm_app(&s, t, nibs[(w >> (4u * j)) & 0xFu]);
            lvl[i] = sb_tm_app(&s, tm_leaf, t);
        }
        len = n_instrs;
        while (len > 1u) {
            uint32_t ol = 0u;
            for (i = 0; i + 1u < len; i += 2u) {
                lvl[ol++] = sb_tm_app(&s, sb_tm_app(&s, tm_node, lvl[i]), lvl[i + 1u]);
            }
            if (len & 1u) lvl[ol++] = lvl[len - 1u];
            len = ol;
        }
        prog_tm = lvl[0];
        free(lvl);

        vh = sb_tm_fvar(&s, 0u, tb);
        vp = sb_tm_fvar(&s, 1u, tb);
        vc = sb_tm_fvar(&s, 2u, tb);
        vf = sb_tm_fvar(&s, 3u, tb);

        a1 = sb_tm_eq(&s, tb, sb_tm_app(&s, tm_blen, vh), tm_n128);
        {
            uint32_t env = sb_tm_app(&s, sb_tm_app(&s, sb_tm_app(&s, tm_pack, vh), vp), vc);
            uint32_t run = sb_tm_app(&s, sb_tm_app(&s, sb_tm_app(&s, tm_vmrun, prog_tm), env), vf);
            a2 = sb_tm_eq(&s, tb, run, tm_acc);
        }
        a3 = sb_tm_app(&s, tm_prov, vp);

        /* Step A: prove |- A3 = T */
        s_def_prov = sb_op_ref_thm(&s, &d_def_prov); /* |- C_PROV_HOLW = (\p. T) */
        {
            uint32_t lam_t = sb_tm_abs(&s, tb, t_tm);
            uint32_t s_ap  = sb_op_mk_comb(&s, s_def_prov, sb_op_refl(&s, vp));
            uint32_t s_bt  = sb_op_beta(&s, lam_t, vp);
            s_a3_eq_T = sb_op_trans(&s, s_ap, s_bt); /* |- A3 = T */
        }

        /* Helper lambda: fst := \x:bool. \y:bool. x */
        f_proj_inner = sb_tm_abs(&s, tb, sb_tm_bvar(&s, 1u, tb));
        f_proj1      = sb_tm_abs(&s, tb, f_proj_inner);

        /* Prove |- imp(P, Q) = T given |- Q = T (inline for P=a2, Q=a3, then P=a1, Q=imp(a2,a3)) */
        {
            uint32_t fv_g = sb_tm_fvar(&s, 99u, bbb);
            uint32_t bv_g = sb_tm_bvar(&s, 0u, bbb);
            /* --- 1. Prove |- imp(a2, a3) = T --- */
            uint32_t lhs_and2 = sb_tm_abs(&s, bbb, sb_tm_app(&s, sb_tm_app(&s, bv_g, a2), a3));
            uint32_t rhs_and2 = sb_tm_abs(&s, bbb, sb_tm_app(&s, sb_tm_app(&s, bv_g, t_tm), t_tm));
            uint32_t and_a2a3 = sb_tm_eq(&s, bbb_b, lhs_and2, rhs_and2);
            /* {a2} |- and(a2, a3) */
            uint32_t s_a2_eq_T = sb_op_deduct(&s, sb_op_assume(&s, a2), s_T);
            uint32_t s_g1 = sb_op_mk_comb(&s, sb_op_refl(&s, fv_g), s_a2_eq_T);
            uint32_t s_g2 = sb_op_mk_comb(&s, s_g1, s_a3_eq_T);
            uint32_t s_h1 = sb_op_abs(&s, 99u, bbb, s_g2); /* {a2} |- and(a2, a3) */
            /* {and(a2, a3)} |- a2 */
            uint32_t s_ass_and = sb_op_assume(&s, and_a2a3);
            uint32_t s_app_fst = sb_op_mk_comb(&s, s_ass_and, sb_op_refl(&s, f_proj1));
            uint32_t b_lhs1 = sb_op_beta(&s, lhs_and2, f_proj1);
            uint32_t b_lhs2 = sb_op_mk_comb(&s, sb_op_beta(&s, f_proj1, a2), sb_op_refl(&s, a3));
            uint32_t b_lhs3 = sb_op_beta(&s, sb_tm_abs(&s, tb, a2), a3);
            uint32_t b_lhs  = sb_op_trans(&s, b_lhs1, sb_op_trans(&s, b_lhs2, b_lhs3));
            uint32_t b_rhs1 = sb_op_beta(&s, rhs_and2, f_proj1);
            uint32_t b_rhs2 = sb_op_mk_comb(&s, sb_op_beta(&s, f_proj1, t_tm), sb_op_refl(&s, t_tm));
            uint32_t b_rhs3 = sb_op_beta(&s, sb_tm_abs(&s, tb, t_tm), t_tm);
            uint32_t b_rhs  = sb_op_trans(&s, b_rhs1, sb_op_trans(&s, b_rhs2, b_rhs3));
            /* SYM(b_lhs): |- a2 = lhs_and2 fst */
            uint32_t ap_lf = sb_tm_app(&s, lhs_and2, f_proj1);
            uint32_t sym_bl = sb_op_eq_mp(&s,
                sb_op_mk_comb(&s, sb_op_mk_comb(&s, sb_op_refl(&s, eq_b), b_lhs), sb_op_refl(&s, ap_lf)),
                sb_op_refl(&s, ap_lf));
            uint32_t s_a2_eq_T_2 = sb_op_trans(&s, sym_bl, sb_op_trans(&s, s_app_fst, b_rhs));
            uint32_t sym_a2T = sb_op_eq_mp(&s,
                sb_op_mk_comb(&s, sb_op_mk_comb(&s, sb_op_refl(&s, eq_b), s_a2_eq_T_2), sb_op_refl(&s, a2)),
                sb_op_refl(&s, a2));
            uint32_t s_h2 = sb_op_eq_mp(&s, sym_a2T, s_T); /* {and(a2, a3)} |- a2 */
            uint32_t s_imp_a2a3 = sb_op_deduct(&s, s_h1, s_h2); /* |- and(a2,a3) = a2 == imp(a2,a3) */
            s_imp2 = sb_op_deduct(&s, s_imp_a2a3, s_T); /* |- imp(a2,a3) = T */

            /* --- 2. Prove |- imp(a1, imp(a2, a3)) = T --- */
            uint32_t imp_a2a3 = sb_tm_eq(&s, tb, and_a2a3, a2);
            uint32_t lhs_and1 = sb_tm_abs(&s, bbb, sb_tm_app(&s, sb_tm_app(&s, bv_g, a1), imp_a2a3));
            uint32_t and_a1i2 = sb_tm_eq(&s, bbb_b, lhs_and1, rhs_and2);
            uint32_t s_a1_eq_T = sb_op_deduct(&s, sb_op_assume(&s, a1), s_T);
            uint32_t s_g1b = sb_op_mk_comb(&s, sb_op_refl(&s, fv_g), s_a1_eq_T);
            uint32_t s_g2b = sb_op_mk_comb(&s, s_g1b, s_imp2);
            uint32_t s_h1b = sb_op_abs(&s, 99u, bbb, s_g2b);
            uint32_t s_ass_and1 = sb_op_assume(&s, and_a1i2);
            uint32_t s_app_fst1 = sb_op_mk_comb(&s, s_ass_and1, sb_op_refl(&s, f_proj1));
            uint32_t bl1 = sb_op_beta(&s, lhs_and1, f_proj1);
            uint32_t bl2 = sb_op_mk_comb(&s, sb_op_beta(&s, f_proj1, a1), sb_op_refl(&s, imp_a2a3));
            uint32_t bl3 = sb_op_beta(&s, sb_tm_abs(&s, tb, a1), imp_a2a3);
            uint32_t bl  = sb_op_trans(&s, bl1, sb_op_trans(&s, bl2, bl3));
            uint32_t ap_lf1 = sb_tm_app(&s, lhs_and1, f_proj1);
            uint32_t sym_bl1 = sb_op_eq_mp(&s,
                sb_op_mk_comb(&s, sb_op_mk_comb(&s, sb_op_refl(&s, eq_b), bl), sb_op_refl(&s, ap_lf1)),
                sb_op_refl(&s, ap_lf1));
            uint32_t s_a1_eq_T_2 = sb_op_trans(&s, sym_bl1, sb_op_trans(&s, s_app_fst1, b_rhs));
            uint32_t sym_a1T = sb_op_eq_mp(&s,
                sb_op_mk_comb(&s, sb_op_mk_comb(&s, sb_op_refl(&s, eq_b), s_a1_eq_T_2), sb_op_refl(&s, a1)),
                sb_op_refl(&s, a1));
            uint32_t s_h2b = sb_op_eq_mp(&s, sym_a1T, s_T);
            uint32_t s_imp_body = sb_op_deduct(&s, s_h1b, s_h2b); /* |- imp(a1, imp(a2, a3)) */
            s_imp1 = sb_op_deduct(&s, s_imp_body, s_T);           /* |- body = T */
        }

        /* --- 3. Quantify f(3), c(2), p(1), h(0) --- */
        {
            uint32_t q3 = sb_op_abs(&s, 3u, tb, s_imp1);
            uint32_t q3_T = sb_op_deduct(&s, q3, s_T);
            uint32_t q2 = sb_op_abs(&s, 2u, tb, q3_T);
            uint32_t q2_T = sb_op_deduct(&s, q2, s_T);
            uint32_t q1 = sb_op_abs(&s, 1u, tb, q2_T);
            uint32_t q1_T = sb_op_deduct(&s, q1, s_T);
            (void)sb_op_abs(&s, 0u, tb, q1_T);
        }
        sb_finish(&s);
        if (out_blob) {
            buf_init(out_blob);
            buf_bytes(out_blob, s.b.d, s.b.len);
        }
        rc = cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, out_sound_d, rec_out);
        buf_free(&s.b);
        return rc;
    }
}

static void build_reg_blob(Buf *out, const uint8_t *code, uint32_t n_instrs,
                           const CrDigest *sound_thm, uint64_t w_fuel,
                           const CrDigest *w_used, uint32_t w_n_used,
                           const uint8_t *w_cert, uint32_t w_cert_len) {
    uint32_t i;
    StreamB sb;
    buf_init(out);
    buf_bytes(out, "CHKR", 4u);
    buf_u8(out, 2u); buf_u8(out, 2u); buf_u16(out, 0u);
    buf_u32(out, n_instrs);
    buf_bytes(out, code, n_instrs * 4u);
    buf_bytes(out, sound_thm->b, 128u);
    buf_u64(out, w_fuel);
    buf_u32(out, w_n_used);
    for (i = 0; i < w_n_used; i++) buf_bytes(out, w_used[i].b, 128u);

    sb_init_pool(&sb, out);
    {
        uint32_t tb = sb_ty_app0(&sb, CR_TY_BOOL);
        uint32_t claim = sb_tm_true(&sb, tb);
        sb_finish(&sb);
        *out = sb.b;
        buf_u32(out, claim);
    }
    buf_u32(out, w_cert_len);
    buf_bytes(out, w_cert, w_cert_len);
}

static void build_chk_blob(Buf *out, const CrDigest *chk_hash, uint64_t fuel,
                           const CrDigest *used, uint32_t n_used,
                           uint32_t claim_fvar_id,
                           const uint8_t *cert, uint32_t cert_len) {
    uint32_t i;
    StreamB sb;
    buf_init(out);
    buf_bytes(out, "CHKA", 4u);
    buf_u8(out, 2u); buf_u8(out, 2u); buf_u16(out, 0u);
    buf_bytes(out, chk_hash->b, 128u);
    buf_u64(out, fuel);
    buf_u32(out, n_used);
    for (i = 0; i < n_used; i++) buf_bytes(out, used[i].b, 128u);

    sb_init_pool(&sb, out);
    {
        uint32_t tb = sb_ty_app0(&sb, CR_TY_BOOL);
        uint32_t fv = sb_tm_fvar(&sb, claim_fvar_id, tb);
        uint32_t eq = sb_tm_eq(&sb, tb, fv, fv);
        sb_finish(&sb);
        *out = sb.b;
        buf_u32(out, eq);
    }
    buf_u32(out, cert_len);
    buf_bytes(out, cert, cert_len);
}

static void test_reflect_checker(void) {
    CrKernel *k = cr_kernel_new();
    Buf prog, reg_b, chk_b, holb_roots, holb_sound;
    CrDigest sound_d, chk_hash, thm_d, dg;
    uint8_t rec0[272], rec1[272], rec2[272], rec3[272];

    /* Build a real ChkISA checker program:
     *   r1 = LOAD32[0 + 128] (claim_len)
     *   r2 = LOAD32[0 + 132] (cert_len)
     *   if r2 == 0 -> HALT(0)
     *   r3 = 136 + r1
     *   r4 = LOAD8[r3 + 0] (cert[0])
     *   if r4 == 0xAA -> HALT(1) (ACCEPT)
     *   if r4 == 0xBB -> HALT(0) (REJECT)
     *   if r4 == 0xCC -> HALT(2) (FALLBACK)
     *   else DIVU by 0 -> TRAP_DIV_ZERO */
    buf_init(&prog);
    buf_instr(&prog, CR_OP_LOAD32, 1u, 0u, 128u);       /* pc 0 */
    buf_instr(&prog, CR_OP_LOAD32, 2u, 0u, 132u);       /* pc 1 */
    buf_instr_imm16(&prog, CR_OP_JZ, 2u, 14u);          /* pc 2 -> reject */
    buf_instr_imm16(&prog, CR_OP_CONST, 3u, 136u);      /* pc 3 */
    buf_instr(&prog, CR_OP_ADD, 3u, 3u, 1u);            /* pc 4 */
    buf_instr(&prog, CR_OP_LOAD8, 4u, 3u, 0u);          /* pc 5 */
    buf_instr_imm16(&prog, CR_OP_CONST, 5u, 0xAAu);     /* pc 6 */
    buf_instr(&prog, CR_OP_EQ, 6u, 4u, 5u);             /* pc 7 */
    buf_instr_imm16(&prog, CR_OP_JZ, 6u, 10u);          /* pc 8 */
    buf_instr(&prog, CR_OP_HALT, 1u, 0u, 0u);           /* pc 9: ACCEPT */
    buf_instr_imm16(&prog, CR_OP_CONST, 5u, 0xBBu);     /* pc 10 */
    buf_instr(&prog, CR_OP_EQ, 6u, 4u, 5u);             /* pc 11 */
    buf_instr_imm16(&prog, CR_OP_JZ, 6u, 15u);          /* pc 12 */
    buf_instr(&prog, CR_OP_HALT, 0u, 0u, 0u);           /* pc 13: REJECT */
    buf_instr(&prog, CR_OP_HALT, 0u, 0u, 0u);           /* pc 14: REJECT */
    buf_instr_imm16(&prog, CR_OP_CONST, 5u, 0xCCu);     /* pc 15 */
    buf_instr(&prog, CR_OP_EQ, 6u, 4u, 5u);             /* pc 16 */
    buf_instr_imm16(&prog, CR_OP_JZ, 6u, 19u);          /* pc 17 */
    buf_instr(&prog, CR_OP_HALT, 2u, 0u, 0u);           /* pc 18: FALLBACK */
    buf_instr(&prog, CR_OP_DIVU, 0u, 0u, 7u);           /* pc 19: TRAP_DIV_ZERO (r7==0) */

    CHECK_EQ_INT(define_toy_reflect_roots(k, rec0, &holb_roots), CR_OK, "define toy roots");
    CHECK_EQ_INT(prove_toy_soundness(k, prog.d, prog.len / 4u, &sound_d, rec1, &holb_sound),
                 CR_OK, "prove S_expected in pure 0x07");

    /* 1. Without pin override, real PIN_REFLECT_DEFGRAPH MUST reject toy roots with ERR_PIN! */
    {
        uint8_t cert_ok[1] = {0xAAu};
        build_reg_blob(&reg_b, prog.d, prog.len / 4u, &sound_d, 100u, NULL, 0u, cert_ok, 1u);
        CHECK_EQ_INT(cr_register_checker(k, reg_b.d, reg_b.len, &chk_hash, rec2),
                     CR_ERR_PIN, "real PIN_REFLECT_DEFGRAPH rejects unpinned roots");
        buf_free(&reg_b);
    }

    /* 2. Enable test pin override matching toy roots' defgraph */
    CHECK_EQ_INT(cr_defgraph_digest(k, &dg), CR_OK, "compute toy defgraph");
    g_cr_test_pin_override = dg;
    g_cr_test_override_pin = 1;

    /* 3. ERR_SHAPE when sound_thm is wrong theorem */
    {
        uint8_t cert_ok[1] = {0xAAu};
        CrDigest wrong_thm = k->thms[0].digest;
        build_reg_blob(&reg_b, prog.d, prog.len / 4u, &wrong_thm, 100u, NULL, 0u, cert_ok, 1u);
        CHECK_EQ_INT(cr_register_checker(k, reg_b.d, reg_b.len, &chk_hash, rec2),
                     CR_ERR_SHAPE, "wrong sound_thm -> ERR_SHAPE");
        buf_free(&reg_b);
    }

    /* 4. ERR_VACUOUS when witness rejects or traps */
    {
        uint8_t cert_rej[1] = {0xBBu};
        uint8_t cert_trp[1] = {0xDDu};
        build_reg_blob(&reg_b, prog.d, prog.len / 4u, &sound_d, 100u, NULL, 0u, cert_rej, 1u);
        CHECK_EQ_INT(cr_register_checker(k, reg_b.d, reg_b.len, &chk_hash, rec2),
                     CR_ERR_VACUOUS, "witness reject -> ERR_VACUOUS");
        buf_free(&reg_b);
        build_reg_blob(&reg_b, prog.d, prog.len / 4u, &sound_d, 100u, NULL, 0u, cert_trp, 1u);
        CHECK_EQ_INT(cr_register_checker(k, reg_b.d, reg_b.len, &chk_hash, rec2),
                     CR_ERR_VACUOUS, "witness trap -> ERR_VACUOUS");
        buf_free(&reg_b);
    }

    /* 5. Successful .reg registration (verify witness claim is NOT admitted!) */
    {
        uint8_t cert_ok[1] = {0xAAu};
        uint32_t thms_before = k->n_thms;
        build_reg_blob(&reg_b, prog.d, prog.len / 4u, &sound_d, 100u, NULL, 0u, cert_ok, 1u);
        CHECK_EQ_INT(cr_register_checker(k, reg_b.d, reg_b.len, &chk_hash, rec2),
                     CR_OK, "register checker");
        CHECK_EQ_U64(k->n_thms, thms_before, "witness claim NOT admitted");
    }

    /* 6. .chk rejection / fallback / trap / OOF diagnostics */
    {
        uint8_t c_rej[1] = {0xBBu}, c_fb[1] = {0xCCu}, c_trp[1] = {0xDDu}, c_ok[1] = {0xAAu};
        Buf tmp;
        build_chk_blob(&tmp, &chk_hash, 100u, NULL, 0u, 50u, c_rej, 1u);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_CHK, tmp.d, tmp.len, &thm_d, rec3), CR_ERR_REJECT, "chk reject");
        CHECK_EQ_INT((int)k->last_vm.status, (int)CR_VM_REJECT, "last_vm REJECT");
        buf_free(&tmp);

        build_chk_blob(&tmp, &chk_hash, 100u, NULL, 0u, 50u, c_fb, 1u);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_CHK, tmp.d, tmp.len, &thm_d, rec3), CR_ERR_REJECT, "chk fallback");
        CHECK_EQ_INT((int)k->last_vm.status, (int)CR_VM_FALLBACK, "last_vm FALLBACK");
        buf_free(&tmp);

        build_chk_blob(&tmp, &chk_hash, 100u, NULL, 0u, 50u, c_trp, 1u);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_CHK, tmp.d, tmp.len, &thm_d, rec3), CR_ERR_REJECT, "chk trap");
        CHECK_EQ_INT((int)k->last_vm.status, (int)CR_VM_TRAP, "last_vm TRAP");
        CHECK_EQ_INT((int)k->last_vm.trap, (int)CR_TRAP_DIV_ZERO, "last_vm DIV_ZERO");
        buf_free(&tmp);

        build_chk_blob(&tmp, &chk_hash, 2u, NULL, 0u, 50u, c_ok, 1u);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_CHK, tmp.d, tmp.len, &thm_d, rec3), CR_ERR_REJECT, "chk oof");
        CHECK_EQ_INT((int)k->last_vm.status, (int)CR_VM_OOF, "last_vm OOF");
        buf_free(&tmp);
    }

    /* 7. Successful .chk admission (axioms MUST be 0x07!) + header check */
    {
        uint8_t c_ok[1] = {0xAAu};
        build_chk_blob(&chk_b, &chk_hash, 100u, &sound_d, 1u, 55u, c_ok, 1u);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_CHK, chk_b.d, chk_b.len, &thm_d, rec3), CR_OK, "chk accept");
        CHECK_EQ_INT((int)k->thms[cr_find_thm(k, &thm_d)].axioms, (int)CR_ALLOWED_AXIOMS,
                     "reflected thm axioms == 0x07");
        CHECK(memcmp(k->vm_mem, thm_d.b, 128u) == 0, "envelope [0..128) == claim_hash");
        CHECK_EQ_U64(rd_le32(k->vm_mem + 132u), 1u, "envelope cert_len == 1");
    }

    /* 8. Full ledger replay of .holb + .holb + .reg + .chk produces identical tip! */
    {
        CrKernel *k2 = cr_kernel_new();
        CHECK_EQ_INT(cr_replay(k2, rec0, holb_roots.d, holb_roots.len), CR_OK, "replay rec0");
        CHECK_EQ_INT(cr_replay(k2, rec1, holb_sound.d, holb_sound.len), CR_OK, "replay rec1");
        CHECK_EQ_INT(cr_replay(k2, rec2, reg_b.d, reg_b.len),           CR_OK, "replay rec2 (.reg)");
        CHECK_EQ_INT(cr_replay(k2, rec3, chk_b.d, chk_b.len),           CR_OK, "replay rec3 (.chk)");
        CHECK(memcmp(k->tip.b, k2->tip.b, 128u) == 0, "replayed tip identical");
        CHECK_EQ_U64(k->n_entries, k2->n_entries, "replayed entries identical");
        cr_kernel_free(k2);
    }

    g_cr_test_override_pin = 0;
    buf_free(&prog);
    buf_free(&reg_b);
    buf_free(&chk_b);
    buf_free(&holb_roots);
    buf_free(&holb_sound);
    cr_kernel_free(k);
    g_pass++;
}

/* =========================================================================
 * Test E: All 4 §4.6 Collision Guards + 16 MiB & Billion-Laughs DoS Caps
 * ========================================================================= */

static void test_collision_and_dos_guards(void) {
    /* Guard 1: Theorem AST collision -> ERR_HASH_COLLISION */
    {
        CrKernel *k = cr_kernel_new();
        StreamB s1, s2;
        CrDigest d1, d2;
        uint8_t rec[272];
        uint32_t tb;
        g_cr_test_weak_hash = 2; /* force constant digest 0x42..42 */
        sb_init_holb(&s1);
        tb = sb_ty_app0(&s1, CR_TY_BOOL);
        sb_op_refl(&s1, sb_tm_fvar(&s1, 0u, tb)); sb_finish(&s1);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s1.b.d, s1.b.len, &d1, rec), CR_OK, "g1 first thm");
        sb_init_holb(&s2);
        tb = sb_ty_app0(&s2, CR_TY_BOOL);
        sb_op_refl(&s2, sb_tm_fvar(&s2, 1u, tb)); sb_finish(&s2);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s2.b.d, s2.b.len, &d2, rec),
                     CR_ERR_HASH_COLLISION, "g1 theorem AST collision");
        g_cr_test_weak_hash = 0;
        buf_free(&s1.b); buf_free(&s2.b); cr_kernel_free(k);
        g_pass++;
    }

    /* Guard 2: Checker bytecode collision -> ERR_HASH_COLLISION */
    {
        CrKernel *k = cr_kernel_new();
        Buf p1, p2, reg1, reg2;
        CrDigest sound1, chk1, chk2, dg;
        uint8_t rec[272], ok_c[1] = {1u};
        buf_init(&p1); buf_instr(&p1, CR_OP_HALT, 1u, 0u, 0u);
        buf_init(&p2); buf_instr(&p2, CR_OP_MOV, 0u, 0u, 0u); buf_instr(&p2, CR_OP_HALT, 1u, 0u, 0u);

        CHECK_EQ_INT(define_toy_reflect_roots(k, rec, NULL), CR_OK, "g2 roots");
        CHECK_EQ_INT(prove_toy_soundness(k, p1.d, 1u, &sound1, rec, NULL), CR_OK, "g2 sound1");
        CHECK_EQ_INT(cr_defgraph_digest(k, &dg), CR_OK, "g2 dg");
        g_cr_test_pin_override = dg;
        g_cr_test_override_pin = 1;

        /* Register p1 under forced weak hash = 2 */
        g_cr_test_weak_hash = 2;
        /* Update pin override & sound digest? Easier: keep normal hash for roots/sound,
         * wait: lookup of sound_thm happens AFTER checker_hash check in §3.6 step 1!
         * So toggling weak_hash=2 before registering p1 and p2 hits step 1 immediately for p2! */
        g_cr_test_weak_hash = 0;
        build_reg_blob(&reg1, p1.d, 1u, &sound1, 10u, NULL, 0u, ok_c, 1u);
        CHECK_EQ_INT(cr_register_checker(k, reg1.d, reg1.len, &chk1, rec), CR_OK, "g2 reg p1");
        /* Now manually insert weak-hash scenario: re-key p1 hash to 0x42..42 via weak_hash=2
         * by creating a fresh checker or forcing weak_hash=2 before both!
         * Even cleaner: force k->checkers[0].hash to 0x42..42 and rehash ht_checkers?
         * Or simply set weak_hash = 2 before p1 registration (sound_thm lookup uses hash 0x42..42?
         * No, sound1 has real hash, so look up real sound1 works when weak_hash == 0).
         * Let's test via weak_hash == 2 on a fresh kernel where sound1 was also admitted under weak_hash=1
         * -> simplest: overwrite k->checkers[0].hash.b = 0x42..42 and re-insert into ht_checkers,
         * then call cr_register_checker with p2 under weak_hash = 2! */
        memset(k->checkers[0].hash.b, 0x42, 128u);
        k->ht_checkers.heads[k->ht_checkers.hashes[0] & (k->ht_checkers.ht_cap - 1u)] = 0u;
        g_cr_test_weak_hash = 2;
        ht_insert(&k->ht_checkers, 0u, digest_bucket_hash(&k->checkers[0].hash));
        build_reg_blob(&reg2, p2.d, 2u, &sound1, 10u, NULL, 0u, ok_c, 1u);
        CHECK_EQ_INT(cr_register_checker(k, reg2.d, reg2.len, &chk2, rec),
                     CR_ERR_HASH_COLLISION, "g2 checker bytecode collision");

        g_cr_test_weak_hash = 0;
        g_cr_test_override_pin = 0;
        buf_free(&p1); buf_free(&p2); buf_free(&reg1); buf_free(&reg2);
        cr_kernel_free(k);
        g_pass++;
    }

    /* Guard 3: CAS blob byte guard on read -> ERR_HASH_COLLISION */
    {
        char tmpdir[128], subdir[256], fpath[512], sha512_hex[129];
        CrDigest d;
        uint8_t *buf = NULL;
        uint32_t blen = 0u;
        FILE *fp;
        snprintf(tmpdir, sizeof(tmpdir), "/tmp/wrela_cr_g3_%d", (int)getpid());
        mkdir(tmpdir, 0700);
        snprintf(subdir, sizeof(subdir), "%s/v2", tmpdir);
        mkdir(subdir, 0700);
        cr_hv2_oneshot("WRELA-V2-HOLB\0", 14u, (const uint8_t *)"good", 4u, &d);
        bytes_to_hex(d.b, 64u, sha512_hex);
        snprintf(subdir, sizeof(subdir), "%s/v2/%.2s", tmpdir, sha512_hex);
        mkdir(subdir, 0700);
        snprintf(fpath, sizeof(fpath), "%s/v2/%.2s/%s.holb", tmpdir, sha512_hex, sha512_hex + 2);
        fp = fopen(fpath, "wb");
        CHECK(fp != NULL, "g3 create file");
        fwrite("evil", 1u, 4u, fp);
        fclose(fp);
        CHECK_EQ_INT(cr_cas_get_blob(tmpdir, CR_KIND_HOLB, &d, &buf, &blen),
                     CR_ERR_HASH_COLLISION, "g3 CAS blob mismatch -> ERR_HASH_COLLISION");
        remove(fpath); rmdir(subdir);
        snprintf(subdir, sizeof(subdir), "%s/v2", tmpdir); rmdir(subdir); rmdir(tmpdir);
        g_pass++;
    }

    /* Guard 4: Ledger replay guards (entry_id, blob_digest, result_digest) -> ERR_LEDGER */
    {
        CrKernel *k1 = cr_kernel_new(), *k2 = cr_kernel_new();
        StreamB s; CrDigest d; uint8_t rec[272], bad[272];
        sb_init_holb(&s);
        sb_op_refl(&s, sb_tm_fvar(&s, 0u, sb_ty_app0(&s, CR_TY_BOOL)));
        sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k1, CR_KIND_HOLB, s.b.d, s.b.len, &d, rec), CR_OK, "g4 admit");

        memcpy(bad, rec, 272u); bad[4] ^= 1u; /* wrong entry_id */
        CHECK_EQ_INT(cr_replay(k2, bad, s.b.d, s.b.len), CR_ERR_LEDGER, "g4 entry_id");

        memcpy(bad, rec, 272u); bad[16] ^= 1u; /* wrong blob_digest */
        CHECK_EQ_INT(cr_replay(k2, bad, s.b.d, s.b.len), CR_ERR_LEDGER, "g4 blob_digest");

        memcpy(bad, rec, 272u); bad[144] ^= 1u; /* wrong result_digest */
        CHECK_EQ_INT(cr_replay(k2, bad, s.b.d, s.b.len), CR_ERR_LEDGER, "g4 result_digest");
        CHECK_EQ_U64(k2->n_thms, 0u, "g4 rollback after result mismatch");

        buf_free(&s.b); cr_kernel_free(k1); cr_kernel_free(k2);
        g_pass++;
    }

    /* DoS 1: 16 MiB + 1 byte blob cap -> ERR_LIMIT */
    {
        CrKernel *k = cr_kernel_new();
        CrDigest d; uint8_t rec[272];
        uint8_t dummy[1] = {0};
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, dummy, CR_MAX_BLOB_BYTES + 1u, &d, rec),
                     CR_ERR_LIMIT, "16 MiB + 1 DoS cap (.holb)");
        CHECK_EQ_INT(cr_admit(k, CR_KIND_CHK, dummy, CR_MAX_BLOB_BYTES + 1u, &d, rec),
                     CR_ERR_LIMIT, "16 MiB + 1 DoS cap (.chk)");
        CHECK_EQ_INT(cr_register_checker(k, dummy, CR_MAX_BLOB_BYTES + 1u, &d, rec),
                     CR_ERR_LIMIT, "16 MiB + 1 DoS cap (.reg)");
        cr_kernel_free(k);
        g_pass++;
    }

    /* DoS 2: Billion-laughs DAG canonical expansion (> 4 MiB mid-stream -> ERR_LIMIT) */
    {
        StreamB s; CrDigest d;
        uint32_t tb, bb, f, cur;
        int i;
        sb_init_holb(&s);
        tb = sb_ty_app0(&s, CR_TY_BOOL);
        bb = sb_ty_fun(&s, tb, sb_ty_fun(&s, tb, tb));
        f  = sb_tm_fvar(&s, 0u, bb);
        cur = sb_tm_fvar(&s, 1u, tb);
        for (i = 0; i < 23; i++) {
            uint32_t ap1 = sb_tm_app(&s, f, cur);
            cur = sb_tm_app(&s, ap1, cur); /* doubles tree size each iteration -> 2^23 leaves! */
        }
        sb_op_refl(&s, cur);
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d), CR_ERR_LIMIT, "billion-laughs > 4 MiB canon");
        buf_free(&s.b);
        g_pass++;
    }

    /* DoS 3: AST depth > 1024 -> ERR_LIMIT */
    {
        StreamB s; CrDigest d;
        uint32_t tb = 0u, cur;
        int i;
        sb_init_holb(&s);
        tb = sb_ty_app0(&s, CR_TY_BOOL);
        cur = tb;
        for (i = 0; i < 1026; i++) cur = sb_ty_fun(&s, tb, cur);
        sb_op_refl(&s, sb_tm_fvar(&s, 0u, cur));
        sb_finish(&s);
        CHECK_EQ_INT(run_holb_fresh(s.b.d, s.b.len, &d), CR_ERR_LIMIT, "AST depth > 1024");
        buf_free(&s.b);
        g_pass++;
    }
}

/* =========================================================================
 * Test F: Live Bit-Identical Parity Cross-Check vs core/seed/build/holw-seed
 * ========================================================================= */

static int write_cas_entry(const char *cas_dir, uint8_t kind, const uint8_t *blob, uint32_t len,
                           const uint8_t rec[272], FILE *ledger_fp) {
    char sha512_hex[129], dir1[256], dir2[512], path[1024];
    const char *ext = cr_kind_ext(kind);
    FILE *fp;
    bytes_to_hex(rec + 16u, 64u, sha512_hex);
    snprintf(dir1, sizeof(dir1), "%s/v2", cas_dir);
    mkdir(dir1, 0700);
    snprintf(dir2, sizeof(dir2), "%s/v2/%.2s", cas_dir, sha512_hex);
    mkdir(dir2, 0700);
    snprintf(path, sizeof(path), "%s/v2/%.2s/%s.%s", cas_dir, sha512_hex, sha512_hex + 2, ext);
    fp = fopen(path, "wb");
    if (!fp) return -1;
    if (fwrite(blob, 1u, len, fp) != len) { fclose(fp); return -1; }
    fclose(fp);
    if (fwrite(rec, 1u, 272u, ledger_fp) != 272u) return -1;
    return 0;
}

static int run_cmd_capture(const char *cmd, char *out, size_t out_cap) {
    FILE *p = popen(cmd, "r");
    size_t n = 0u;
    int status;
    if (!p) return -1;
    while (n + 1u < out_cap) {
        size_t got = fread(out + n, 1u, out_cap - 1u - n, p);
        if (got == 0u) break;
        n += got;
    }
    out[n] = '\0';
    status = pclose(p);
    return status;
}

static void test_live_parity_and_cli_ipc(void) {
    char cas_dir[128], lpath[256], cmd[1024];
    char out_cr[1024], out_seed[1024];
    char thm_hex[257], miss_hex[257];
    CrKernel *k = cr_kernel_new();
    FILE *lfp;
    CrDigest d_eta, d_choice, d_inf, d_defc, d_deft, d_comb, d_beta;
    uint8_t rec[272];
    int rc_cr, rc_seed;

    snprintf(cas_dir, sizeof(cas_dir), "/tmp/wrela_cr_parity_%d", (int)getpid());
    mkdir(cas_dir, 0700);
    snprintf(lpath, sizeof(lpath), "%s/v2", cas_dir);
    mkdir(lpath, 0700);
    snprintf(lpath, sizeof(lpath), "%s/v2/ledger.bin", cas_dir);
    lfp = fopen(lpath, "wb");
    CHECK(lfp != NULL, "open parity ledger.bin");

    /* Entry 0: AXIOM 0 (AX_ETA) */
    {
        StreamB s; sb_init_holb(&s); sb_op_axiom(&s, 0u); sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_eta, rec), CR_OK, "p0 eta");
        CHECK_EQ_INT(write_cas_entry(cas_dir, CR_KIND_HOLB, s.b.d, s.b.len, rec, lfp), 0, "w0");
        buf_free(&s.b);
    }
    /* Entry 1: AXIOM 1 (AX_CHOICE) */
    {
        StreamB s; sb_init_holb(&s); sb_op_axiom(&s, 1u); sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_choice, rec), CR_OK, "p1 choice");
        CHECK_EQ_INT(write_cas_entry(cas_dir, CR_KIND_HOLB, s.b.d, s.b.len, rec, lfp), 0, "w1");
        buf_free(&s.b);
    }
    /* Entry 2: AXIOM 2 (AX_INFINITY) */
    {
        StreamB s; sb_init_holb(&s); sb_op_axiom(&s, 2u); sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_inf, rec), CR_OK, "p2 inf");
        CHECK_EQ_INT(write_cas_entry(cas_dir, CR_KIND_HOLB, s.b.d, s.b.len, rec, lfp), 0, "w2");
        buf_free(&s.b);
    }
    /* Entry 3: DEF_CONST polymorphic + INST_TYPE + INST_TERM + REF_THM */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tv0 = sb_ty_var(&s, 0u);
        uint32_t tb  = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t bv  = sb_tm_bvar(&s, 0u, tv0);
        uint32_t id  = sb_tm_abs(&s, tv0, bv);
        uint32_t s_def = sb_op_def_const(&s, 0x50000001u, 1u, id);
        uint32_t s_it  = sb_op_inst_type1(&s, 0u, tb, s_def);
        uint32_t x     = sb_tm_fvar(&s, 3u, tb);
        uint32_t s_c   = sb_op_mk_comb(&s, s_it, sb_op_refl(&s, x));
        uint32_t s_b   = sb_op_beta(&s, sb_tm_abs(&s, tb, sb_tm_bvar(&s, 0u, tb)), x);
        uint32_t s_tr  = sb_op_trans(&s, s_c, s_b);
        uint32_t s_ab  = sb_op_abs(&s, 3u, tb, s_tr);
        (void)sb_op_inst_term1(&s, 3u, tb, sb_tm_true(&s, tb), s_ab);
        sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_defc, rec), CR_OK, "p3 defc");
        CHECK_EQ_INT(write_cas_entry(cas_dir, CR_KIND_HOLB, s.b.d, s.b.len, rec, lfp), 0, "w3");
        buf_free(&s.b);
    }
    /* Entry 4: DEF_TYPE + REF_THM + DEDUCT_ANTISYM + ASSUME + EQ_MP */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t t_tm = sb_tm_true(&s, tb);
        uint32_t pred = sb_tm_abs(&s, tb, t_tm);
        uint32_t b0   = sb_op_beta(&s, pred, t_tm);
        uint32_t idb  = sb_tm_abs(&s, tb, sb_tm_bvar(&s, 0u, tb));
        uint32_t s_T  = sb_op_refl(&s, idb);
        uint32_t eqc  = sb_tm_const1(&s, CR_CONST_EQ, tb);
        uint32_t pt   = sb_tm_app(&s, pred, t_tm);
        uint32_t f_eq = sb_op_mk_comb(&s, sb_op_refl(&s, eqc), b0);
        uint32_t e2   = sb_op_mk_comb(&s, f_eq, sb_op_refl(&s, pt));
        uint32_t e3   = sb_op_eq_mp(&s, e2, sb_op_refl(&s, pt));
        uint32_t swit = sb_op_eq_mp(&s, e3, s_T);
        uint32_t s_dt = sb_op_def_type(&s, 0x50000010u, 0u, 0x50000011u, 0x50000012u, swit);
        uint32_t s_ref = sb_op_ref_thm(&s, &d_eta);
        uint32_t s_ded = sb_op_deduct(&s, s_ref, s_dt);
        sb_op_eq_mp(&s, s_ded, s_ref);
        sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_deft, rec), CR_OK, "p4 deft");
        CHECK_EQ_INT(write_cas_entry(cas_dir, CR_KIND_HOLB, s.b.d, s.b.len, rec, lfp), 0, "w4");
        buf_free(&s.b);
    }
    /* Entry 5: ASSUME + DEDUCT_ANTISYM */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t p  = sb_tm_fvar(&s, 42u, tb);
        uint32_t a  = sb_op_assume(&s, p);
        sb_op_deduct(&s, a, a);
        sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_comb, rec), CR_OK, "p5 deduct");
        CHECK_EQ_INT(write_cas_entry(cas_dir, CR_KIND_HOLB, s.b.d, s.b.len, rec, lfp), 0, "w5");
        buf_free(&s.b);
    }
    /* Entry 6: Nested BETA */
    {
        StreamB s; sb_init_holb(&s);
        uint32_t tb = sb_ty_app0(&s, CR_TY_BOOL);
        uint32_t inner = sb_tm_abs(&s, tb, sb_tm_bvar(&s, 1u, tb));
        uint32_t outer = sb_tm_abs(&s, tb, inner);
        sb_op_beta(&s, outer, sb_tm_fvar(&s, 9u, tb));
        sb_finish(&s);
        CHECK_EQ_INT(cr_admit(k, CR_KIND_HOLB, s.b.d, s.b.len, &d_beta, rec), CR_OK, "p6 beta");
        CHECK_EQ_INT(write_cas_entry(cas_dir, CR_KIND_HOLB, s.b.d, s.b.len, rec, lfp), 0, "w6");
        buf_free(&s.b);
    }
    fclose(lfp);

    /* Run holw-cleanroom replay */
    snprintf(cmd, sizeof(cmd), "./build/holw-cleanroom replay --cas %s", cas_dir);
    rc_cr = run_cmd_capture(cmd, out_cr, sizeof(out_cr));
    CHECK_EQ_INT(rc_cr, 0, "holw-cleanroom replay exit 0");

    /* Check has-thm positive & negative on holw-cleanroom */
    bytes_to_hex(d_deft.b, 128u, thm_hex);
    memset(miss_hex, '0', 256u); miss_hex[256] = '\0';
    snprintf(cmd, sizeof(cmd), "./build/holw-cleanroom has-thm --cas %s %s", cas_dir, thm_hex);
    CHECK_EQ_INT(system(cmd), 0, "holw-cleanroom has-thm hit == exit 0");
    snprintf(cmd, sizeof(cmd), "./build/holw-cleanroom has-thm --cas %s %s", cas_dir, miss_hex);
    CHECK(system(cmd) != 0, "holw-cleanroom has-thm miss != 0");

    /* Test serve IPC loop via temp files */
    {
        char in_path[256], out_path[256];
        FILE *ifp, *ofp;
        uint8_t req[8], resp_hdr[8], tip_pay[136], vm_pay[24];
        snprintf(in_path, sizeof(in_path), "%s/ipc_in.bin", cas_dir);
        snprintf(out_path, sizeof(out_path), "%s/ipc_out.bin", cas_dir);
        ifp = fopen(in_path, "wb");
        CHECK(ifp != NULL, "open ipc_in");
        /* cmd 7 (TIP), cmd 8 (LAST_VM), cmd 9 (DEFGRAPH -> ERR_PIN), cmd 0 (QUIT) */
        memset(req, 0, 8u); req[0] = 7u; fwrite(req, 1u, 8u, ifp);
        memset(req, 0, 8u); req[0] = 8u; fwrite(req, 1u, 8u, ifp);
        memset(req, 0, 8u); req[0] = 9u; fwrite(req, 1u, 8u, ifp);
        memset(req, 0, 8u); req[0] = 0u; fwrite(req, 1u, 8u, ifp);
        fclose(ifp);

        snprintf(cmd, sizeof(cmd), "./build/holw-cleanroom serve < %s > %s", in_path, out_path);
        CHECK_EQ_INT(system(cmd), 0, "holw-cleanroom serve exit 0");

        ofp = fopen(out_path, "rb");
        CHECK(ofp != NULL, "open ipc_out");
        CHECK(fread(resp_hdr, 1u, 8u, ofp) == 8u, "read TIP hdr");
        CHECK_EQ_INT((int)rd_le32(resp_hdr), 0, "IPC TIP status 0");
        CHECK_EQ_U64(rd_le32(resp_hdr + 4u), 136u, "IPC TIP len 136");
        CHECK(fread(tip_pay, 1u, 136u, ofp) == 136u, "read TIP payload");
        CHECK_EQ_U64(rd_le64(tip_pay + 128u), 0u, "IPC fresh entries == 0");

        CHECK(fread(resp_hdr, 1u, 8u, ofp) == 8u, "read LAST_VM hdr");
        CHECK_EQ_INT((int)rd_le32(resp_hdr), 0, "IPC LAST_VM status 0");
        CHECK_EQ_U64(rd_le32(resp_hdr + 4u), 24u, "IPC LAST_VM len 24");
        CHECK(fread(vm_pay, 1u, 24u, ofp) == 24u, "read LAST_VM payload");

        CHECK(fread(resp_hdr, 1u, 8u, ofp) == 8u, "read DEFGRAPH hdr");
        CHECK_EQ_INT((int32_t)rd_le32(resp_hdr), CR_ERR_PIN, "IPC DEFGRAPH on empty kernel == ERR_PIN");

        CHECK(fread(resp_hdr, 1u, 8u, ofp) == 8u, "read QUIT hdr");
        CHECK_EQ_INT((int)rd_le32(resp_hdr), 0, "IPC QUIT status 0");
        fclose(ofp);
    }

    /* LIVE BIT-IDENTICAL PARITY CROSS-CHECK against ../../../core/seed/build/holw-seed */
    if (access("../../../core/seed/build/holw-seed", X_OK) == 0) {
        snprintf(cmd, sizeof(cmd), "../../../core/seed/build/holw-seed replay --cas %s", cas_dir);
        rc_seed = run_cmd_capture(cmd, out_seed, sizeof(out_seed));
        CHECK_EQ_INT(rc_seed, 0, "holw-seed replay exit 0");
        if (strcmp(out_cr, out_seed) != 0) {
            fprintf(stderr, "PARITY MISMATCH!\n  cleanroom: %s\n  holw-seed: %s\n", out_cr, out_seed);
            g_fail++;
        } else {
            printf("  [PARITY] 100%% bit-identical replay vs holw-seed:\n    %s", out_cr);
            g_pass++;
        }
        snprintf(cmd, sizeof(cmd), "../../../core/seed/build/holw-seed has-thm --cas %s %s", cas_dir, thm_hex);
        CHECK_EQ_INT(system(cmd), 0, "holw-seed has-thm hit == exit 0");
        snprintf(cmd, sizeof(cmd), "../../../core/seed/build/holw-seed has-thm --cas %s %s", cas_dir, miss_hex);
        CHECK(system(cmd) != 0, "holw-seed has-thm miss != 0");

        /* Live binary §5.5 IPC `serve` byte-for-byte parity:
         * ADMIT_HOLB (toy roots incl. DEF_TYPE+DEF_CONST), HAS_THM, THM_CANON,
         * DEFGRAPH (verifying exact §3.5 closure+sort+hash!), TIP, LAST_VM, QUIT! */
        {
            char ipc_in[256], out_a[256], out_b[256];
            FILE *ifp, *fa, *fb;
            Buf blob_roots;
            uint8_t dummy_rec[272], hdr[8];
            CrKernel *ktmp = cr_kernel_new();
            CHECK_EQ_INT(define_toy_reflect_roots(ktmp, dummy_rec, &blob_roots), CR_OK, "ipc roots blob");
            cr_kernel_free(ktmp);

            snprintf(ipc_in, sizeof(ipc_in), "%s/parity_ipc.in", cas_dir);
            snprintf(out_a,  sizeof(out_a),  "%s/parity_ipc.cr", cas_dir);
            snprintf(out_b,  sizeof(out_b),  "%s/parity_ipc.seed", cas_dir);
            ifp = fopen(ipc_in, "wb");
            CHECK(ifp != NULL, "open parity_ipc.in");
            /* cmd 1: ADMIT_HOLB (blob_roots) */
            memset(hdr, 0, 8u); hdr[0] = 1u; wr_le32(hdr + 4u, blob_roots.len);
            fwrite(hdr, 1u, 8u, ifp); fwrite(blob_roots.d, 1u, blob_roots.len, ifp);
            /* cmd 5: HAS_THM (result_digest of blob_roots = dummy_rec[144..272]) */
            memset(hdr, 0, 8u); hdr[0] = 5u; wr_le32(hdr + 4u, 128u);
            fwrite(hdr, 1u, 8u, ifp); fwrite(dummy_rec + 144u, 1u, 128u, ifp);
            /* cmd 6: THM_CANON (result_digest) */
            memset(hdr, 0, 8u); hdr[0] = 6u; wr_le32(hdr + 4u, 128u);
            fwrite(hdr, 1u, 8u, ifp); fwrite(dummy_rec + 144u, 1u, 128u, ifp);
            /* cmd 9: DEFGRAPH */
            memset(hdr, 0, 8u); hdr[0] = 9u;
            fwrite(hdr, 1u, 8u, ifp);
            /* cmd 7: TIP */
            memset(hdr, 0, 8u); hdr[0] = 7u;
            fwrite(hdr, 1u, 8u, ifp);
            /* cmd 8: LAST_VM */
            memset(hdr, 0, 8u); hdr[0] = 8u;
            fwrite(hdr, 1u, 8u, ifp);
            /* cmd 0: QUIT */
            memset(hdr, 0, 8u); hdr[0] = 0u;
            fwrite(hdr, 1u, 8u, ifp);
            fclose(ifp);
            buf_free(&blob_roots);

            snprintf(cmd, sizeof(cmd), "./build/holw-cleanroom serve < %s > %s", ipc_in, out_a);
            CHECK_EQ_INT(system(cmd), 0, "holw-cleanroom parity serve");
            snprintf(cmd, sizeof(cmd), "../../../core/seed/build/holw-seed serve < %s > %s", ipc_in, out_b);
            CHECK_EQ_INT(system(cmd), 0, "holw-seed parity serve");

            fa = fopen(out_a, "rb"); fb = fopen(out_b, "rb");
            CHECK(fa != NULL && fb != NULL, "open parity ipc outputs");
            {
                long sa, sb_sz;
                uint8_t *ba, *bb;
                fseek(fa, 0, SEEK_END); sa = ftell(fa); fseek(fa, 0, SEEK_SET);
                fseek(fb, 0, SEEK_END); sb_sz = ftell(fb); fseek(fb, 0, SEEK_SET);
                CHECK(sa > 0 && sa == sb_sz, "IPC serve output byte length identical");
                ba = (uint8_t *)malloc((size_t)sa);
                bb = (uint8_t *)malloc((size_t)sb_sz);
                CHECK(fread(ba, 1u, (size_t)sa, fa) == (size_t)sa, "read cr ipc");
                CHECK(fread(bb, 1u, (size_t)sb_sz, fb) == (size_t)sb_sz, "read seed ipc");
                CHECK(memcmp(ba, bb, (size_t)sa) == 0, "IPC serve output 100% byte-identical vs holw-seed");
                printf("  [PARITY] 100%% byte-identical serve IPC (%ld bytes: ADMIT_HOLB+HAS_THM+THM_CANON+DEFGRAPH+TIP+LAST_VM+QUIT)\n", sa);
                free(ba); free(bb);
            }
            fclose(fa); fclose(fb);
            g_pass++;
        }
    } else {
        printf("  [PARITY] note: ../../../core/seed/build/holw-seed not built yet; skipping live cross-check in unit run\n");
    }

    /* Also test in-process cr_cas_replay_dir + cr_serve_loop */
    {
        CrKernel *k_dir = cr_kernel_new();
        CHECK_EQ_INT(cr_cas_replay_dir(k_dir, cas_dir), CR_OK, "in-process cr_cas_replay_dir");
        CHECK(memcmp(k_dir->tip.b, k->tip.b, 128u) == 0, "in-process replay tip matches");
        {
            char in_p[256], out_p[256];
            FILE *ifp, *ofp;
            uint8_t req[8];
            snprintf(in_p, sizeof(in_p), "%s/inproc_in.bin", cas_dir);
            snprintf(out_p, sizeof(out_p), "%s/inproc_out.bin", cas_dir);
            ifp = fopen(in_p, "wb");
            memset(req, 0, 8u); req[0] = 0u; fwrite(req, 1u, 8u, ifp);
            fclose(ifp);
            ifp = fopen(in_p, "rb");
            ofp = fopen(out_p, "wb");
            CHECK_EQ_INT(cr_serve_loop(k_dir, ifp, ofp), 0, "in-process cr_serve_loop");
            fclose(ifp); fclose(ofp);
        }
        cr_kernel_free(k_dir);
    }

    {
        int rm_rc;
        snprintf(cmd, sizeof(cmd), "rm -rf %s", cas_dir);
        rm_rc = system(cmd);
        (void)rm_rc;
    }
    cr_kernel_free(k);
    g_pass++;
}

int main(void) {
    printf("=== Wrela Stage 4 PR-52 Independent Clean-Room C99 Test Suite ===\n");
    test_nist_hashes();
    test_chkisa_vm();
    test_hol_conformance_51();
    test_reflect_checker();
    test_collision_and_dos_guards();
    test_live_parity_and_cli_ipc();
    printf("=== Summary: %d passed, %d failed ===\n", g_pass, g_fail);
    return g_fail == 0 ? 0 : 1;
}
