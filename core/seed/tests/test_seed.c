#define _POSIX_C_SOURCE 200809L
#include "../core.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static CoreState g_st;
static uint8_t g_blob[MAX_HOLB_BYTES + 16];
static uint8_t g_blob2[65536];
static uint8_t g_canon[65536];
static char g_chex[131073];
static uint8_t g_vm_mem[VM_MEM_BYTES];

#define CHECK(cond) do { if (!(cond)) { fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond); exit(1); } } while (0)

/* ---- Blob builder helper ---- */
typedef struct { uint8_t *p; uint32_t n, cap; } B;
static void b_init(B *b, uint8_t *buf, uint32_t cap) { b->p = buf; b->n = 0u; b->cap = cap; }
static void b_u8(B *b, uint8_t v) { CHECK(b->n < b->cap); b->p[b->n++] = v; }
static void b_u16(B *b, uint16_t v) { CHECK(b->n + 2u <= b->cap); le_wr16(b->p + b->n, v); b->n += 2u; }
static void b_u32(B *b, uint32_t v) { CHECK(b->n + 4u <= b->cap); le_wr32(b->p + b->n, v); b->n += 4u; }
static void b_u64(B *b, uint64_t v) { CHECK(b->n + 8u <= b->cap); le_wr64(b->p + b->n, v); b->n += 8u; }
static void b_bytes(B *b, const void *src, uint32_t n) { CHECK(b->n + n <= b->cap); if (n) memcpy(b->p + b->n, src, n); b->n += n; }
static void b_hdr(B *b, const char *magic) { b_bytes(b, magic, 4u); b_u8(b, 2u); b_u8(b, 2u); b_u16(b, 0u); }
static uint32_t b_rec_start(B *b) { uint32_t pos = b->n; b_u32(b, 0u); return pos; }
static void b_rec_end(B *b, uint32_t pos, uint32_t cnt) { le_wr32(b->p + pos, cnt); }

/* Pool & op emitters */
static void r_tyapp0(B *b, uint32_t ext) { b_u8(b, TY_APP); b_u32(b, ext); b_u16(b, 0u); }
static void r_tyfun(B *b, uint32_t d, uint32_t r) { b_u8(b, TY_APP); b_u32(b, TY_FUN); b_u16(b, 2u); b_u32(b, d); b_u32(b, r); }
static void r_bvar(B *b, uint32_t i, uint32_t ty) { b_u8(b, TM_BVAR); b_u32(b, i); b_u32(b, ty); }
static void r_fvar(B *b, uint32_t id, uint32_t ty) { b_u8(b, TM_FVAR); b_u32(b, id); b_u32(b, ty); }
static void r_const0(B *b, uint32_t ext) { b_u8(b, TM_CONST); b_u32(b, ext); b_u16(b, 0u); }
static void r_const1(B *b, uint32_t ext, uint32_t t0) { b_u8(b, TM_CONST); b_u32(b, ext); b_u16(b, 1u); b_u32(b, t0); }
static void r_app(B *b, uint32_t f, uint32_t a) { b_u8(b, TM_APP); b_u32(b, f); b_u32(b, a); }
static void r_abs(B *b, uint32_t ty, uint32_t bd) { b_u8(b, TM_ABS); b_u32(b, ty); b_u32(b, bd); }
static void op_refl(B *b, uint32_t t) { b_u8(b, 0x20u); b_u32(b, t); }
static void op_trans(B *b, uint32_t s1, uint32_t s2) { b_u8(b, 0x21u); b_u32(b, s1); b_u32(b, s2); }
static void op_mkcomb(B *b, uint32_t s1, uint32_t s2) { b_u8(b, 0x22u); b_u32(b, s1); b_u32(b, s2); }
static void op_abs(B *b, uint32_t id, uint32_t ty, uint32_t s) { b_u8(b, 0x23u); b_u32(b, id); b_u32(b, ty); b_u32(b, s); }
static void op_beta(B *b, uint32_t ab, uint32_t arg) { b_u8(b, 0x24u); b_u32(b, ab); b_u32(b, arg); }
static void op_assume(B *b, uint32_t p) { b_u8(b, 0x25u); b_u32(b, p); }
static void op_eqmp(B *b, uint32_t se, uint32_t sp) { b_u8(b, 0x26u); b_u32(b, se); b_u32(b, sp); }
static void op_deduct(B *b, uint32_t s1, uint32_t s2) { b_u8(b, 0x27u); b_u32(b, s1); b_u32(b, s2); }
static void op_defconst(B *b, uint32_t ext, uint16_t ar, uint32_t rhs) { b_u8(b, 0x2Au); b_u32(b, ext); b_u16(b, ar); b_u32(b, rhs); }
static void op_deftype(B *b, uint32_t te, uint16_t ar, uint32_t ae, uint32_t re, uint32_t sw) { b_u8(b, 0x2Bu); b_u32(b, te); b_u16(b, ar); b_u32(b, ae); b_u32(b, re); b_u32(b, sw); }
static void op_refthm(B *b, const Digest128 *d) { b_u8(b, 0x2Du); b_bytes(b, d->b, 128u); }

static void to_hex(const uint8_t *in, uint32_t n, char *out) {
    static const char H[16] = "0123456789abcdef"; uint32_t i;
    for (i = 0u; i < n; i++) { out[2u * i] = H[in[i] >> 4u]; out[2u * i + 1u] = H[in[i] & 15u]; }
    out[2u * n] = '\0';
}
static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}
static uint32_t parse_hex(const char *s, uint8_t *out, uint32_t cap) {
    size_t sl = strlen(s); uint32_t i;
    if (sl == 1u && s[0] == '-') return 0u;
    CHECK((sl & 1u) == 0u && sl / 2u <= cap);
    for (i = 0u; i < sl / 2u; i++) {
        int hi = hex_val(s[2u * i]), lo = hex_val(s[2u * i + 1u]);
        CHECK(hi >= 0 && lo >= 0);
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return (uint32_t)(sl / 2u);
}

/* ---- 1. NIST FIPS 180-4 SHA-512 & FIPS 202 SHA3-512 test vectors ---- */
static void check_sha512_vec(const uint8_t *msg, uint32_t len, const char *exp_hex) {
    Sha512Ctx c; uint8_t out[64], out2[64]; char hex[129]; uint32_t off = 0u;
    sha512_init(&c); sha512_update(&c, msg, len); sha512_final(&c, out);
    to_hex(out, 64u, hex);
    CHECK(strcmp(hex, exp_hex) == 0);
    /* Chunked streaming parity */
    sha512_init(&c);
    while (off < len) { uint32_t step = (off % 17u) + 1u; if (step > len - off) step = len - off; sha512_update(&c, msg + off, step); off += step; }
    sha512_final(&c, out2);
    CHECK(memcmp(out, out2, 64u) == 0);
}
static void check_sha3_vec(const uint8_t *msg, uint32_t len, const char *exp_hex) {
    Sha3Ctx c; uint8_t out[64], out2[64]; char hex[129]; uint32_t off = 0u;
    sha3_512_init(&c); sha3_512_update(&c, msg, len); sha3_512_final(&c, out);
    to_hex(out, 64u, hex);
    CHECK(strcmp(hex, exp_hex) == 0);
    sha3_512_init(&c);
    while (off < len) { uint32_t step = (off % 13u) + 1u; if (step > len - off) step = len - off; sha3_512_update(&c, msg + off, step); off += step; }
    sha3_512_final(&c, out2);
    CHECK(memcmp(out, out2, 64u) == 0);
}

static void test_nist_hashes(void) {
    static const char *m896 = "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
    uint8_t *million_a = g_blob;
    memset(million_a, 'a', 1000000u);

    /* FIPS 180-4 SHA-512 official CAVP vectors */
    check_sha512_vec((const uint8_t *)"", 0u,
        "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
        "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e");
    check_sha512_vec((const uint8_t *)"abc", 3u,
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
        "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f");
    check_sha512_vec((const uint8_t *)m896, (uint32_t)strlen(m896),
        "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
        "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909");
    check_sha512_vec(million_a, 1000000u,
        "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb"
        "de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b");

    /* FIPS 202 SHA3-512 official NIST vectors (confirming 0x06/0x86 padding, NOT 0x01) */
    check_sha3_vec((const uint8_t *)"", 0u,
        "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
        "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26");
    check_sha3_vec((const uint8_t *)"abc", 3u,
        "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e"
        "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0");
    check_sha3_vec((const uint8_t *)m896, (uint32_t)strlen(m896),
        "afebb2ef542e6579c50cad06d2e578f9f8dd6881d7dc824d26360feebf18a4fa"
        "73e3261122948efcfd492e74e82e2189ed0fb440d187f382270cb455f21dd185");
    check_sha3_vec(million_a, 1000000u,
        "3c3a876da14034ab60627c077bb98f7e120a2a5370212dffb3385a18d4f38859"
        "ed311d0a9d5141ce9cc5c66ee689b266a8aa18ace8282a0e0db596c90b0a7b87");

    /* Boundary lengths: 71 (single-byte 0x86 SHA3 padding!), 72, 111, 112, 127, 128, 143, 144 */
    {
        uint32_t lens[8] = { 71u, 72u, 111u, 112u, 127u, 128u, 143u, 144u }, i;
        for (i = 0u; i < 8u; i++) {
            uint8_t d1[128], d2[128]; HashV2 hv; uint32_t k;
            for (k = 0u; k < lens[i]; k++) g_blob2[k] = (uint8_t)(k * 37u + 11u);
            hv2_hash((const uint8_t *)"TAG", 3u, g_blob2, lens[i], d1);
            hv2_init(&hv, (const uint8_t *)"TAG", 3u);
            hv2_update(&hv, g_blob2, lens[i] / 2u);
            hv2_update(&hv, g_blob2 + lens[i] / 2u, lens[i] - lens[i] / 2u);
            hv2_final(&hv, d2);
            CHECK(memcmp(d1, d2, 128u) == 0);
        }
    }
    printf("PASS: NIST FIPS 180-4 SHA-512 & FIPS 202 SHA3-512 vectors + boundaries\n");
}

static void test_live_hash_and_cli(void) {
    /* Live cross-check against system `sha512sum` and `openssl dgst -sha3-512` over boundary lengths */
    uint32_t lens[10] = { 0u, 3u, 71u, 72u, 111u, 112u, 127u, 128u, 143u, 4096u }, i;
    char tmpdir[] = "/tmp/wrela_seed_test_XXXXXX";
    CHECK(mkdtemp(tmpdir) != NULL);
    for (i = 0u; i < 10u; i++) {
        char fpath[256], cmd[512], line[512], hex512[129], hex3[129];
        uint8_t d512[64], d3[64]; uint32_t k; FILE *f, *p;
        Sha512Ctx c5; Sha3Ctx c3;
        for (k = 0u; k < lens[i]; k++) g_blob2[k] = (uint8_t)((k * 131u + i * 17u) & 0xFFu);
        snprintf(fpath, sizeof(fpath), "%s/in.bin", tmpdir);
        f = fopen(fpath, "wb"); CHECK(f != NULL);
        if (lens[i] > 0u) CHECK(fwrite(g_blob2, 1u, lens[i], f) == lens[i]);
        fclose(f);
        sha512_init(&c5); sha512_update(&c5, g_blob2, lens[i]); sha512_final(&c5, d512); to_hex(d512, 64u, hex512);
        sha3_512_init(&c3); sha3_512_update(&c3, g_blob2, lens[i]); sha3_512_final(&c3, d3); to_hex(d3, 64u, hex3);

        snprintf(cmd, sizeof(cmd), "sha512sum '%s'", fpath);
        p = popen(cmd, "r"); CHECK(p != NULL && fgets(line, (int)sizeof(line), p) != NULL);
        CHECK(pclose(p) == 0 && strncmp(line, hex512, 128u) == 0);

        snprintf(cmd, sizeof(cmd), "openssl dgst -sha3-512 -r '%s'", fpath);
        p = popen(cmd, "r"); CHECK(p != NULL && fgets(line, (int)sizeof(line), p) != NULL);
        CHECK(pclose(p) == 0 && strncmp(line, hex3, 128u) == 0);
    }
    /* Live CLI test: build v2 CAS on disk, run `./build/holw-seed replay --cas` & `has-thm --cas`, plus tamper guard! */
    {
        B b; uint32_t rp; Digest128 d_thm, tip; uint64_t ne = 0u; uint8_t rec[272];
        char v2dir[256], sub[300], bpath[512], lpath[300], cmd[1024], line[512];
        char h64[129], thmhex[257], tiphex[257], expected_line[400];
        FILE *f, *p; int st;
        core_c_new(&g_st);
        b_init(&b, g_blob2, sizeof(g_blob2)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
        r_tyapp0(&b, TY_BOOL); r_fvar(&b, 42u, 0u); op_refl(&b, 0u);
        b_rec_end(&b, rp, 3u);
        CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d_thm, rec) == OK);
        core_c_tip(&g_st, &tip, &ne);
        to_hex(rec + 16u, 64u, h64); to_hex(d_thm.b, 128u, thmhex); to_hex(tip.b, 128u, tiphex);
        snprintf(v2dir, sizeof(v2dir), "%s/v2", tmpdir); CHECK(mkdir(v2dir, 0755) == 0);
        snprintf(sub, sizeof(sub), "%s/%.2s", v2dir, h64); CHECK(mkdir(sub, 0755) == 0);
        snprintf(bpath, sizeof(bpath), "%s/%s.holb", sub, h64 + 2);
        f = fopen(bpath, "wb"); CHECK(f != NULL && fwrite(b.p, 1u, b.n, f) == b.n); fclose(f);
        snprintf(lpath, sizeof(lpath), "%s/ledger.bin", v2dir);
        f = fopen(lpath, "wb"); CHECK(f != NULL && fwrite(rec, 1u, 272u, f) == 272u); fclose(f);

        snprintf(cmd, sizeof(cmd), "./build/holw-seed replay --cas '%s'", tmpdir);
        p = popen(cmd, "r"); CHECK(p != NULL && fgets(line, (int)sizeof(line), p) != NULL);
        CHECK(pclose(p) == 0);
        snprintf(expected_line, sizeof(expected_line), "tip %s entries 1\n", tiphex);
        CHECK(strcmp(line, expected_line) == 0);

        snprintf(cmd, sizeof(cmd), "./build/holw-seed has-thm --cas '%s' '%s'", tmpdir, thmhex);
        st = system(cmd); CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0);

        thmhex[0] = (thmhex[0] == 'a') ? 'b' : 'a';
        snprintf(cmd, sizeof(cmd), "./build/holw-seed has-thm --cas '%s' '%s'", tmpdir, thmhex);
        st = system(cmd); CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 1);

        /* Tamper 1 byte in CAS blob -> blob byte guard MUST fail with exit 2! */
        b.p[b.n - 1u] ^= 1u;
        f = fopen(bpath, "wb"); CHECK(f != NULL && fwrite(b.p, 1u, b.n, f) == b.n); fclose(f);
        snprintf(cmd, sizeof(cmd), "./build/holw-seed replay --cas '%s'", tmpdir);
        st = system(cmd); CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 2);

        snprintf(cmd, sizeof(cmd), "rm -rf '%s'", tmpdir);
        CHECK(system(cmd) == 0);
    }
    printf("PASS: Live cross-check vs sha512sum & openssl dgst -sha3-512 + holw-seed CLI replay/has-thm/tamper\n");
}

/* ---- 2. ChkISA 23-opcode VM + every trap + memory zeroing ---- */
static void emit_ins(uint8_t *code, uint32_t *ni, uint8_t op, uint8_t dst, uint8_t a, uint8_t b) {
    uint32_t p = (*ni)++ * 4u;
    code[p] = op; code[p + 1u] = dst; code[p + 2u] = a; code[p + 3u] = b;
}
static void emit_imm16(uint8_t *code, uint32_t *ni, uint8_t op, uint8_t dst, uint16_t imm) {
    emit_ins(code, ni, op, dst, (uint8_t)(imm & 0xFFu), (uint8_t)(imm >> 8u));
}

static void test_chkisa_vm(void) {
    uint8_t code[1024]; uint32_t ni, mem_hi = 0u; VmOut out;
    memset(g_vm_mem, 0, sizeof(g_vm_mem));

    /* Test all 23 opcodes in one comprehensive program checking every result! */
    ni = 0u;
    /* CONST MOVZ + MOVK to build 0x0123456789ABCDEF in r1 */
    emit_imm16(code, &ni, 0u, (uint8_t)(1u | (0u << 4) | 0u), 0xCDEFu);
    emit_imm16(code, &ni, 0u, (uint8_t)(1u | (1u << 4) | 0x40u), 0x89ABu);
    emit_imm16(code, &ni, 0u, (uint8_t)(1u | (2u << 4) | 0x40u), 0x4567u);
    emit_imm16(code, &ni, 0u, (uint8_t)(1u | (3u << 4) | 0x40u), 0x0123u);
    /* MOV r2 = r1 */
    emit_ins(code, &ni, 1u, 2u, 1u, 0u);
    /* STORE64 r2 -> [r0 + 200] (ro_end=136), LOAD64 r3 <- [r0 + 200], EQ r4 = (r3 == r1) */
    emit_ins(code, &ni, 19u, 2u, 0u, 200u);
    emit_ins(code, &ni, 16u, 3u, 0u, 200u);
    emit_ins(code, &ni, 12u, 4u, 3u, 1u);
    /* If r4 == 0 jump to reject (pc 999 -> trap if wrong, or explicit reject at end) */
    emit_imm16(code, &ni, 20u, 4u, 39u); /* JZ r4 -> reject */
    /* LOAD8 r5 <- [r0 + 200] (0xEF), STORE8 r5 -> [r0 + 210], LOAD8 r6 <- [r0 + 210], EQ */
    emit_ins(code, &ni, 14u, 5u, 0u, 200u);
    emit_ins(code, &ni, 17u, 5u, 0u, 210u);
    emit_ins(code, &ni, 14u, 6u, 0u, 210u);
    emit_imm16(code, &ni, 0u, 7u, 0xEFu);
    emit_ins(code, &ni, 12u, 4u, 6u, 7u);
    emit_imm16(code, &ni, 20u, 4u, 39u);
    /* LOAD32 r5 <- [r0 + 200] (0x89ABCDEF), STORE32 r5 -> [r0 + 220], LOAD32 r6 <- [r0 + 220] */
    emit_ins(code, &ni, 15u, 5u, 0u, 200u);
    emit_ins(code, &ni, 18u, 5u, 0u, 220u);
    emit_ins(code, &ni, 15u, 6u, 0u, 220u);
    emit_ins(code, &ni, 12u, 4u, 6u, 5u);
    emit_imm16(code, &ni, 20u, 4u, 39u);
    /* ALU: ADD, SUB, MUL, DIVU, MODU, AND, OR, XOR, SHL (&63), SHRU (&63), LTU */
    emit_imm16(code, &ni, 0u, 8u, 100u);
    emit_imm16(code, &ni, 0u, 9u, 7u);
    emit_ins(code, &ni, 2u, 10u, 8u, 9u);   /* ADD: 107 */
    emit_ins(code, &ni, 3u, 10u, 10u, 9u);  /* SUB: 100 */
    emit_ins(code, &ni, 4u, 10u, 10u, 9u);  /* MUL: 700 */
    emit_ins(code, &ni, 5u, 11u, 10u, 9u);  /* DIVU: 100 */
    emit_ins(code, &ni, 6u, 12u, 10u, 9u);  /* MODU: 0 */
    emit_ins(code, &ni, 8u, 11u, 11u, 9u);  /* OR: 100|7 = 103 */
    emit_ins(code, &ni, 7u, 11u, 11u, 8u);  /* AND: 103&100 = 100 */
    emit_ins(code, &ni, 9u, 11u, 11u, 9u);  /* XOR: 100^7 = 99 */
    emit_imm16(code, &ni, 0u, 13u, 66u);    /* 66 & 63 = 2 */
    emit_ins(code, &ni, 10u, 11u, 11u, 13u);/* SHL by 2: 396 */
    emit_ins(code, &ni, 11u, 11u, 11u, 13u);/* SHRU by 2: 99 */
    emit_imm16(code, &ni, 0u, 14u, 100u);
    emit_ins(code, &ni, 13u, 4u, 11u, 14u); /* LTU: 99 < 100 == 1 */
    emit_imm16(code, &ni, 20u, 4u, 39u);
    emit_ins(code, &ni, 13u, 4u, 14u, 11u); /* LTU: 100 < 99 == 0 */
    emit_imm16(code, &ni, 20u, 4u, 38u);    /* JZ taken -> pc 38 (JMP to accept) */
    emit_imm16(code, &ni, 21u, 0u, 40u);    /* pc 38: JMP 40 */
    emit_ins(code, &ni, 22u, 0u, 0u, 0u);   /* pc 39: HALT REJECT */
    emit_ins(code, &ni, 22u, 1u, 0u, 0u);   /* pc 40: HALT ACCEPT */
    CHECK(ni == 41u);
    mem_hi = 136u;
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 1000u, &mem_hi, &out) == VM_ACCEPT);
    CHECK(out.trap == TRAP_NONE && out.pc == 40u && mem_hi == 224u);

    /* HALT 0 (REJECT) and HALT 2 (FALLBACK) */
    ni = 0u; emit_ins(code, &ni, 22u, 0u, 0u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_REJECT && out.trap == TRAP_NONE);
    ni = 0u; emit_ins(code, &ni, 22u, 2u, 0u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_FALLBACK && out.trap == TRAP_NONE);

    /* OOF */
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 0u, &mem_hi, &out) == VM_OOF && out.trap == TRAP_NONE && out.fuel_used == 0u);
    /* TRAP_PC (fall off & bad JMP target caught at next fetch) */
    ni = 0u; emit_imm16(code, &ni, 21u, 0u, 99u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_PC && out.pc == 99u && out.fuel_used == 1u);
    /* TRAP_BAD_OP */
    ni = 0u; emit_ins(code, &ni, 23u, 0u, 0u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_BAD_OP);
    /* TRAP_BAD_FIELD: CONST bit 7, MOV b!=0, JMP dst!=0, HALT dst=3, ADD bad reg */
    ni = 0u; emit_imm16(code, &ni, 0u, 0x80u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_BAD_FIELD);
    ni = 0u; emit_ins(code, &ni, 1u, 0u, 0u, 1u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_BAD_FIELD);
    ni = 0u; emit_imm16(code, &ni, 21u, 1u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_BAD_FIELD);
    ni = 0u; emit_ins(code, &ni, 22u, 3u, 0u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_BAD_FIELD);
    ni = 0u; emit_ins(code, &ni, 2u, 16u, 0u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_BAD_FIELD);
    /* TRAP_DIV_ZERO on DIVU and MODU */
    ni = 0u; emit_ins(code, &ni, 5u, 0u, 0u, 1u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_DIV_ZERO);
    ni = 0u; emit_ins(code, &ni, 6u, 0u, 0u, 1u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_DIV_ZERO);
    /* TRAP_RO_WRITE (store to offset 135 when ro_end=136) */
    ni = 0u; emit_ins(code, &ni, 17u, 0u, 0u, 135u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_RO_WRITE);
    /* TRAP_MEM_OOB (both exact end and UINT64_MAX overflow) */
    ni = 0u; emit_imm16(code, &ni, 0u, (uint8_t)(1u | (1u << 4)), 0x0080u); /* 0x800000 = 8 MiB */
    emit_ins(code, &ni, 14u, 2u, 1u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_MEM_OOB);
    ni = 0u; emit_imm16(code, &ni, 0u, 1u, 1u); emit_ins(code, &ni, 3u, 1u, 0u, 1u); /* r1 = UINT64_MAX */
    emit_ins(code, &ni, 14u, 2u, 1u, 200u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_TRAP && out.trap == TRAP_MEM_OOB);
    /* Memory zeroing between runs (Rule 2.4): mem_hi tracks dirtied bytes, clearing resets to 0 */
    CHECK(g_vm_mem[200] == 0xEFu);
    memset(g_vm_mem, 0, mem_hi);
    mem_hi = 136u;
    ni = 0u; emit_ins(code, &ni, 14u, 1u, 0u, 200u); emit_imm16(code, &ni, 20u, 1u, 3u);
    emit_ins(code, &ni, 22u, 0u, 0u, 0u); emit_ins(code, &ni, 22u, 1u, 0u, 0u);
    CHECK(vm_run(code, ni, g_vm_mem, 136u, 10u, &mem_hi, &out) == VM_ACCEPT);

    printf("PASS: ChkISA 23 opcodes + all 6 trap codes + OOF + RO guard + mem_hi zeroing\n");
}

/* ---- 3. HOL-W positive + negative conformance + TSV replay ---- */
static void assert_rollback_unchanged(const CoreState *st, uint32_t nt, uint32_t ntm, uint32_t nct, uint32_t ncn, uint32_t nth, uint64_t ne) {
    CHECK(st->n_types == nt && st->n_terms == ntm && st->n_ctors == nct && st->n_consts == ncn && st->n_thms == nth && st->n_entries == ne);
}

static void test_hol_conformance_and_tsv(void) {
    B b; Digest128 d1, d2, d_def; uint8_t rec1[272], rec2[272]; uint32_t clen = 0u, ax = 0u, rp;
    core_c_new(&g_st);

    /* Interleaved DEF_CONST referenced later in the SAME .holb! */
    b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL);                  /* ty 0: bool */
    r_bvar(&b, 0u, 0u);                     /* tm 0: BVar(0, bool) */
    r_abs(&b, 0u, 0u);                      /* tm 1: \x:bool. x */
    op_defconst(&b, 0x50000001u, 0u, 1u);   /* step 0: c_id = \x:bool. x */
    r_const0(&b, 0x50000001u);              /* tm 2: c_id (forward ref inside SAME blob!) */
    op_refl(&b, 2u);                        /* step 1: c_id = c_id */
    b_rec_end(&b, rp, 6u);
    CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d1, rec1) == OK);
    CHECK(core_c_has_thm(&g_st, &d1) == 1);
    CHECK(core_c_thm_canon(&g_st, &d1, g_canon, sizeof(g_canon), &clen, &ax) == OK && ax == 0u && clen > 0u);

    /* Idempotent re-admission preserves axioms */
    CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d2, rec2) == ERR_DUPLICATE); /* DEF_CONST ext_id already exists! */

    /* REF_THM + DEF_TYPE (abs_rep returned, rep_abs reachable by REF_THM!) */
    b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL);                  /* ty 0: bool */
    r_bvar(&b, 0u, 0u);                     /* tm 0: BVar(0, bool) */
    r_abs(&b, 0u, 0u);                      /* tm 1: \x:bool. x */
    r_const1(&b, CONST_EQ, 0u);             /* tm 2: (=)_{bool} */
    r_app(&b, 2u, 0u);                      /* tm 3: (=) (BVar 0) */
    r_app(&b, 3u, 0u);                      /* tm 4: BVar 0 = BVar 0 */
    r_abs(&b, 0u, 4u);                      /* tm 5: P = \x:bool. x = x */
    r_fvar(&b, 0u, 0u);                     /* tm 6: x:bool */
    op_beta(&b, 5u, 6u);                    /* step 0: P x = (x = x) */
    op_refl(&b, 6u);                        /* step 1: x = x */
    /* Symmetry via DEDUCT_ANTISYM not needed, use EQ_MP(TRANS/DEDUCT) or P := \x:bool. (\y:bool. y) = (\y:bool. y) */
    b_rec_end(&b, rp, 10u);

    /* Clean DEF_TYPE using P := \x:bool. (\b. b) = (\b. b) and witness BETA + SYM + EQ_MP! */
    core_c_new(&g_st);
    b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL);                  /* ty 0: bool */
    r_tyfun(&b, 0u, 0u);                    /* ty 1: bool->bool */
    r_bvar(&b, 0u, 0u);                     /* tm 0: BVar(0,bool) */
    r_abs(&b, 0u, 0u);                      /* tm 1: id = \b. b */
    r_const1(&b, CONST_EQ, 1u);             /* tm 2: (=)_{bool->bool} */
    r_app(&b, 2u, 1u);                      /* tm 3: (=) id */
    r_app(&b, 3u, 1u);                      /* tm 4: T = (id = id) */
    r_abs(&b, 0u, 4u);                      /* tm 5: P = \x:bool. T */
    r_app(&b, 5u, 4u);                      /* tm 6: P T */
    r_const1(&b, CONST_EQ, 0u);             /* tm 7: (=)_{bool} */
    op_refl(&b, 1u);                        /* step 0: |- T */
    op_beta(&b, 5u, 4u);                    /* step 1: |- P T = T */
    op_refl(&b, 7u);                        /* step 2: |- (=) = (=) */
    op_mkcomb(&b, 2u, 1u);                  /* step 3: |- (= (P T)) = (= T) */
    op_refl(&b, 6u);                        /* step 4: |- P T = P T */
    op_mkcomb(&b, 3u, 4u);                  /* step 5: |- (P T = P T) = (T = P T) */
    op_eqmp(&b, 5u, 4u);                    /* step 6: |- T = P T */
    op_eqmp(&b, 6u, 0u);                    /* step 7: |- P T (empty hyps, App(P, T)!) */
    op_deftype(&b, 0x50000100u, 0u, 0x50000101u, 0x50000102u, 7u); /* step 8: abs_rep */
    b_rec_end(&b, rp, 19u);
    CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d_def, rec1) == OK);
    CHECK(g_st.n_thms == 2u); /* BOTH abs_rep and rep_abs inserted! */
    /* Verify rep_abs is reachable via REF_THM */
    {
        Digest128 d_ra = g_st.thms[1].digest;
        b_init(&b, g_blob2, sizeof(g_blob2)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
        op_refthm(&b, &d_ra);
        b_rec_end(&b, rp, 1u);
        CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d2, rec2) == OK);
        CHECK(memcmp(d2.b, d_ra.b, 128u) == 0);
    }

    /* (id, ty) FVar identity: ABS over (0, ind) when (0, bool) is free in hyp MUST SUCCEED, while (0, bool) MUST FAIL! */
    core_c_new(&g_st);
    b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL); r_tyapp0(&b, TY_IND); /* ty 0=bool, 1=ind */
    r_fvar(&b, 0u, 0u); r_fvar(&b, 0u, 1u);      /* tm 0=FVar(0,bool), 1=FVar(0,ind) */
    r_bvar(&b, 0u, 0u); r_abs(&b, 0u, 2u);       /* tm 2=BVar(0,bool), 3=id */
    r_tyfun(&b, 0u, 0u);                         /* ty 2=bool->bool */
    r_const1(&b, CONST_EQ, 2u); r_app(&b, 4u, 3u); r_app(&b, 5u, 3u); /* tm 6=T */
    op_assume(&b, 0u);                           /* step 0: {FVar(0,bool)} |- FVar(0,bool) */
    op_refl(&b, 1u);                             /* step 1: |- FVar(0,ind) = FVar(0,ind) */
    op_deduct(&b, 0u, 1u);                       /* step 2: {FVar(0,bool)} |- FVar(0,bool) = (FVar(0,ind)=FVar(0,ind)) */
    op_abs(&b, 0u, 1u, 2u);                      /* step 3: ABS (0, ind) — NOT free in {FVar(0,bool)}! */
    /* INST_TERM FVar(0,bool) := T on step 3 -> {T} |- ..., then DEDUCT with |- T -> empty hyps! */
    b_u8(&b, 0x29u); b_u32(&b, 1u); b_u32(&b, 0u); b_u32(&b, 0u); b_u32(&b, 6u); b_u32(&b, 3u); /* step 4 */
    op_refl(&b, 3u);                             /* step 5: |- T */
    op_deduct(&b, 4u, 5u);                       /* step 6: ({T}-{T}) U ({}-{c}) = {} |- c = T */
    b_rec_end(&b, rp, 17u);
    CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d1, rec1) == OK);

    /* Now ABS over (0, bool) when (0, bool) IS free in hyp MUST FAIL with ERR_RULE + full rollback! */
    {
        uint32_t nt = g_st.n_types, ntm = g_st.n_terms, nct = g_st.n_ctors, ncn = g_st.n_consts, nth = g_st.n_thms;
        uint64_t ne = g_st.n_entries;
        b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
        r_tyapp0(&b, TY_BOOL); r_fvar(&b, 0u, 0u);
        op_assume(&b, 0u); op_refl(&b, 0u); op_deduct(&b, 0u, 1u);
        op_abs(&b, 0u, 0u, 2u); /* capture! */
        b_rec_end(&b, rp, 6u);
        CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d2, rec2) == ERR_RULE);
        assert_rollback_unchanged(&g_st, nt, ntm, nct, ncn, nth, ne);
    }

    /* Replay EVERY row of core/seed/tests/hol_conformance_v2.tsv */
    {
        FILE *f = fopen("tests/hol_conformance_v2.tsv", "r");
        char line[16384]; uint32_t total = 0u, ok_cnt = 0u, err_cnt = 0u;
        CHECK(f != NULL);
        while (fgets(line, (int)sizeof(line), f) != NULL) {
            char *nl = strchr(line, '\n'), *t1, *t2, *t3, *t4;
            int exp_rc, got_rc; uint32_t blen, exp_ax;
            if (nl) *nl = '\0';
            if (line[0] == '\0' || line[0] == '#') continue;
            if (strncmp(line, "label\t", 6u) == 0) continue;
            t1 = strchr(line, '\t'); CHECK(t1 != NULL); *t1++ = '\0';
            t2 = strchr(t1, '\t');   CHECK(t2 != NULL); *t2++ = '\0';
            t3 = strchr(t2, '\t');   CHECK(t3 != NULL); *t3++ = '\0';
            t4 = strchr(t3, '\t');   CHECK(t4 != NULL); *t4++ = '\0';
            blen = parse_hex(t1, g_blob, sizeof(g_blob));
            exp_rc = atoi(t2);
            exp_ax = (uint32_t)strtoul(t3, NULL, 10);
            core_c_new(&g_st);
            got_rc = core_c_admit(&g_st, 1u, g_blob, blen, &d1, rec1);
            if (got_rc != exp_rc) {
                fprintf(stderr, "TSV FAIL case %s: expected rc=%d got rc=%d\n", line, exp_rc, got_rc);
                exit(1);
            }
            if (exp_rc == OK) {
                CHECK(core_c_thm_canon(&g_st, &d1, g_canon, sizeof(g_canon), &clen, &ax) == OK);
                CHECK(ax == exp_ax);
                if (strcmp(t4, "-") != 0) {
                    to_hex(g_canon, clen, g_chex);
                    if (strcmp(g_chex, t4) != 0) {
                        fprintf(stderr, "TSV FAIL canon %s:\n  got %s\n  exp %s\n", line, g_chex, t4);
                        exit(1);
                    }
                }
                ok_cnt++;
            } else {
                CHECK(g_st.n_thms == 0u && g_st.n_entries == 0u);
                err_cnt++;
            }
            total++;
        }
        fclose(f);
        CHECK(total >= 30u && ok_cnt >= 15u && err_cnt >= 15u);
        printf("PASS: HOL-W 0x07 conformance + hol_conformance_v2.tsv (%u cases: %u positive, %u negative)\n", total, ok_cnt, err_cnt);
    }
}

/* ---- 4. End-to-end ReflectChecker (register_checker + reflect_checker + non-vacuity + replay) ---- */
static void define_test_reflection_roots(CoreState *st, Digest128 *dg_out, uint8_t recs[][272], uint8_t blobs[][512], uint32_t blens[], uint32_t *n_init) {
    /* Define all 25 roots using TY_BOOL as the test carrier type (with C_PROV_HOLW := \b:bool. T)
     * so we can prove S_expected in pure 0x07 HOL-W in ~15 steps without needing PR-47's full library! */
    B b; uint32_t rp, i; Digest128 d;
    uint32_t root_exts[25] = {
        0x30100000u, 0x30110000u, 0x30110001u, 0x30110002u, 0x30110003u, 0x30110004u,
        0x30110011u, 0x30110012u, 0x30110013u,
        0x30110020u, 0x30110021u, 0x30110022u, 0x30110023u, 0x30110024u, 0x30110025u, 0x30110026u, 0x30110027u,
        0x30110028u, 0x30110029u, 0x3011002Au, 0x3011002Bu, 0x3011002Cu, 0x3011002Du, 0x3011002Eu, 0x3011002Fu
    };
    /* Arities of curried bool->...->bool for each of the 25 roots:
     * 0:PROV(1) 1:VM(3) 2:PACK(3) 3:ACC(0) 4:LEN(1) 5:N128(0) 6:LEAF(1) 7:NODE(2) 8:W32(8) 9..24:NIB(0) */
    uint32_t nargs[25] = { 1, 3, 3, 0, 1, 0, 1, 2, 8,  0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0 };
    *n_init = 0u;
    for (i = 0u; i < 25u; i++) {
        uint32_t k, base_tm;
        b_init(&b, blobs[*n_init], 512u); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
        r_tyapp0(&b, TY_BOOL);              /* ty 0: bool */
        r_tyfun(&b, 0u, 0u);                /* ty 1: bool->bool */
        r_bvar(&b, 0u, 0u);                 /* tm 0: BVar(0,bool) */
        r_abs(&b, 0u, 0u);                  /* tm 1: id */
        r_const1(&b, CONST_EQ, 1u);         /* tm 2: (=)_{bool->bool} */
        r_app(&b, 2u, 1u);                  /* tm 3 */
        r_app(&b, 3u, 1u);                  /* tm 4: T = (id = id) */
        base_tm = 4u;
        for (k = 0u; k < nargs[i]; k++) {
            r_abs(&b, 0u, base_tm);
            base_tm++;
        }
        op_defconst(&b, root_exts[i], 0u, base_tm);
        b_rec_end(&b, rp, 8u + nargs[i]);
        blens[*n_init] = b.n;
        CHECK(core_c_admit(st, 1u, b.p, b.n, &d, recs[*n_init]) == OK);
        (*n_init)++;
    }
    CHECK(core_c_defgraph(st, dg_out) == OK);
}

/* Emit a pure 0x07 .holb proving S_expected for `code[0..ni)` when C_PROV_HOLW := \b. T!
 * Since C_PROV_HOLW = \b. T, (C_PROV_HOLW p) = T, hence imp(A2, C_PROV_HOLW p) = T,
 * hence imp(A1, ...) = T, hence forall^4(...) = T -> proved from REFL + BETA + MK_COMB + ABS + TRANS + EQ_MP! */
static uint32_t build_soundness_proof_holb(uint8_t *out, uint32_t cap, const uint8_t *code, uint32_t ni) {
    /* Helper to emit S_expected proof directly by proving `|- S_expected`!
     * Wait: recall `forall(v, body)` is `(\v. body) = (\v. T)`!
     * If we prove `|- body = T` (with zero hyps!), then `ABS` gives `|- (\v. body) = (\v. T)`, which IS `forall(v, body)`!!
     * And `imp(X, Y)` is `and(X, Y) = X`!
     * And `and(X, T) = X` is proved by `DEDUCT_ANTISYM` from `ASSUME(and(X, T))` -> wait: even simpler!
     * We want `|- imp(A1, imp(A2, App(C_PROV_HOLW, p))) = T`!
     * Let's prove `|- q` for ANY `q` of the form `imp(X, Y)` when we have `|- Y` (with empty hyps):
     *   1. `|- Y = T` via DEDUCT_ANTISYM(s_Y, s_T)!
     *   2. `|- ((\f. f X Y) = (\f. f T T)) = X`?
     *      Even simpler: `and(X, T) = X`! How to prove `|- and(X, T) = X`?
     *      - Forward: `ASSUME(and(X, T))` -> `MK_COMB(ASSUME, REFL(\a b. a))` + `BETA` gives `|- X = T`, `EQ_MP(SYM, s_T)` gives `{and(X, T)} |- X`!
     *      - Backward: `ASSUME(X)` -> `DEDUCT_ANTISYM(ASSUME(X), s_T)` gives `{X} |- X = T` -> `MK_COMB(REFL(f), ...)` + `ABS(f)` gives `{X} |- (\f. f X T) = (\f. f T T)`, i.e. `{X} |- and(X, T)`!
     *      - `DEDUCT_ANTISYM` on Forward & Backward gives `|- and(X, T) = X`, which IS `|- imp(X, T)`!!
     * That takes ONLY ~25 primitive ops and ZERO extra lemmas! Let's write a clean tiny builder for it! */
    B b; uint32_t rp, nrec = 0u, nty = 0u, ntm = 0u, nst = 0u;
    uint32_t ty_b, ty_bb, ty_bbb, tm_bv0, tm_id, tm_eq_bb, tm_T, tm_eq_b, tm_bv_bbb, tm_ftt, tm_abs_ftt, tm_proj1;
    uint32_t c_prov, c_vm, c_pack, c_acc, c_len, c_128, c_leaf, c_node, c_w32, nibs[16];
    uint32_t lvl[64], len, i, fh, fp, fc, ff, a1, env, run, a2, a3, s_T, s_prov_def, s_a3_eq_T, s_a3;
    uint32_t s_imp2, s_imp1, s_imp1_eq_T, s_all3, s_all2, s_all1, s_all0;
    CHECK(ni >= 1u && ni <= 64u);
    b_init(&b, out, cap); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    /* Types */
    r_tyapp0(&b, TY_BOOL); ty_b = nty++; nrec++;
    r_tyfun(&b, ty_b, ty_b); ty_bb = nty++; nrec++;
    r_tyfun(&b, ty_b, ty_bb); ty_bbb = nty++; nrec++;
    /* Basic terms */
    r_bvar(&b, 0u, ty_b); tm_bv0 = ntm++; nrec++;
    r_abs(&b, ty_b, tm_bv0); tm_id = ntm++; nrec++;
    r_const1(&b, CONST_EQ, ty_bb); tm_eq_bb = ntm++; nrec++;
    r_app(&b, tm_eq_bb, tm_id); ntm++; nrec++;
    r_app(&b, ntm - 1u, tm_id); tm_T = ntm++; nrec++;
    r_const1(&b, CONST_EQ, ty_b); tm_eq_b = ntm++; nrec++;
    r_bvar(&b, 0u, ty_bbb); tm_bv_bbb = ntm++; nrec++;
    r_app(&b, tm_bv_bbb, tm_T); ntm++; nrec++;
    r_app(&b, ntm - 1u, tm_T); tm_ftt = ntm++; nrec++;
    r_abs(&b, ty_bbb, tm_ftt); tm_abs_ftt = ntm++; nrec++;
    /* proj1 = \a:bool. \b:bool. BVar(1, bool) */
    {
        uint32_t bv1, inner;
        r_bvar(&b, 1u, ty_b); bv1 = ntm++; nrec++;
        r_abs(&b, ty_b, bv1); inner = ntm++; nrec++;
        r_abs(&b, ty_b, inner); tm_proj1 = ntm++; nrec++;
    }
    /* Root constants */
    r_const0(&b, 0x30100000u); c_prov = ntm++; nrec++;
    r_const0(&b, 0x30110000u); c_vm   = ntm++; nrec++;
    r_const0(&b, 0x30110001u); c_pack = ntm++; nrec++;
    r_const0(&b, 0x30110002u); c_acc  = ntm++; nrec++;
    r_const0(&b, 0x30110003u); c_len  = ntm++; nrec++;
    r_const0(&b, 0x30110004u); c_128  = ntm++; nrec++;
    r_const0(&b, 0x30110011u); c_leaf = ntm++; nrec++;
    r_const0(&b, 0x30110012u); c_node = ntm++; nrec++;
    r_const0(&b, 0x30110013u); c_w32  = ntm++; nrec++;
    for (i = 0u; i < 16u; i++) { r_const0(&b, 0x30110020u + i); nibs[i] = ntm++; nrec++; }
    /* ProgTree */
    for (i = 0u; i < ni; i++) {
        uint32_t w = le_rd32(code + 4u * i), acc = c_w32, j;
        for (j = 0u; j < 8u; j++) { r_app(&b, acc, nibs[(w >> (4u * j)) & 0xFu]); acc = ntm++; nrec++; }
        r_app(&b, c_leaf, acc); lvl[i] = ntm++; nrec++;
    }
    for (len = ni; len > 1u; ) {
        uint32_t j = 0u, k = 0u;
        while (j + 1u < len) {
            r_app(&b, c_node, lvl[j]); ntm++; nrec++;
            r_app(&b, ntm - 1u, lvl[j + 1u]); lvl[k++] = ntm++; nrec++;
            j += 2u;
        }
        if (j < len) lvl[k++] = lvl[j];
        len = k;
    }
    /* FVars and A1, A2, A3 */
    r_fvar(&b, 0u, ty_b); fh = ntm++; nrec++;
    r_fvar(&b, 1u, ty_b); fp = ntm++; nrec++;
    r_fvar(&b, 2u, ty_b); fc = ntm++; nrec++;
    r_fvar(&b, 3u, ty_b); ff = ntm++; nrec++;
    r_app(&b, c_len, fh); ntm++; nrec++;
    r_app(&b, tm_eq_b, ntm - 1u); ntm++; nrec++;
    r_app(&b, ntm - 1u, c_128); a1 = ntm++; nrec++;
    r_app(&b, c_pack, fh); ntm++; nrec++;
    r_app(&b, ntm - 1u, fp); ntm++; nrec++;
    r_app(&b, ntm - 1u, fc); env = ntm++; nrec++;
    r_app(&b, c_vm, lvl[0]); ntm++; nrec++;
    r_app(&b, ntm - 1u, env); ntm++; nrec++;
    r_app(&b, ntm - 1u, ff); run = ntm++; nrec++;
    r_app(&b, tm_eq_b, run); ntm++; nrec++;
    r_app(&b, ntm - 1u, c_acc); a2 = ntm++; nrec++;
    r_app(&b, c_prov, fp); a3 = ntm++; nrec++;

    /* Step 0: |- T */
    op_refl(&b, tm_id); s_T = nst++; nrec++;
    /* Prove |- a3 = T using DEF_CONST theorem of C_PROV_HOLW (stored in g_st.thms[0]!) */
    op_refthm(&b, &g_st.thms[0].digest); s_prov_def = nst++; nrec++;
    {
        uint32_t s_fp_r, s_mc, tm_lam_T, s_bt;
        op_refl(&b, fp); s_fp_r = nst++; nrec++;
        op_mkcomb(&b, s_prov_def, s_fp_r); s_mc = nst++; nrec++;
        r_abs(&b, ty_b, tm_T); tm_lam_T = ntm++; nrec++;
        op_beta(&b, tm_lam_T, fp); s_bt = nst++; nrec++;
        op_trans(&b, s_mc, s_bt); s_a3_eq_T = nst++; nrec++;
    }
    /* Prove |- a3 from |- T and |- a3 = T via DEDUCT_ANTISYM(s_T, ASSUME(a3))... even simpler:
     * s_a3_eq_T is `|- a3 = T`. From ASSUME(a3), EQ_MP gives `{a3}|-T`; wait we need `T = a3`!
     * Symmetry of `|- X = Y`: REFL((=) X) + MK_COMB(REFL((=)), s_eq) -> `|- (= X) = (= Y)` -> MK_COMB(..., REFL(X)) -> `|- (X=X) = (Y=X)` -> EQ_MP(..., REFL(X)) -> `|- Y = X`! */
    {
        uint32_t s_eqr, s_1, s_ar, s_2, s_T_eq_a3;
        op_refl(&b, tm_eq_b); s_eqr = nst++; nrec++;
        op_mkcomb(&b, s_eqr, s_a3_eq_T); s_1 = nst++; nrec++;
        op_refl(&b, a3); s_ar = nst++; nrec++;
        op_mkcomb(&b, s_1, s_ar); s_2 = nst++; nrec++;
        op_eqmp(&b, s_2, s_ar); s_T_eq_a3 = nst++; nrec++;
        op_eqmp(&b, s_T_eq_a3, s_T); s_a3 = nst++; nrec++;
    }
    /* Macro-like inline helper: given s_Y (|- Y, empty hyps) and tm X, prove |- imp(X, Y) (i.e. |- and(X, Y) = X)!
     * Notice: `and(X, Y)` = `(\f. f X Y) = (\f. f T T)`.
     * Let's prove `|- and(X, Y) = X` for (X=a2, Y=a3, s_Y=s_a3) -> s_imp2,
     * and then for (X=a1, Y=imp(a2,a3), s_Y=s_imp2) -> s_imp1! */
    {
        uint32_t pass, X, Y, sY, tm_imp2 = 0u;
        for (pass = 0u; pass < 2u; pass++) {
            uint32_t tm_and_xy, tm_lhs, tm_fxy, s_Y_eq_T, s_ax, s_x_eq_T, fv_f, tm_f_x, s_f_x, s_fxy_ftt, s_abs_f, s_bwd;
            uint32_t s_aand, s_pr, s_app_p, tm_pxy, s_bt1, s_bt2, s_bt3, s_bt4, s_x_t, s_t_x, s_fwd, s_eqr, s_1, s_xr, s_2, s_res;
            if (pass == 0u) { X = a2; Y = a3; sY = s_a3; }
            else { X = a1; Y = tm_imp2; sY = s_imp2; }
            /* Build and(X, Y) term */
            r_app(&b, tm_bv_bbb, X); ntm++; nrec++;
            r_app(&b, ntm - 1u, Y); tm_fxy = ntm++; nrec++;
            r_abs(&b, ty_bbb, tm_fxy); tm_lhs = ntm++; nrec++;
            {
                uint32_t ty_bbbb, eq_bbbb;
                r_tyfun(&b, ty_bbb, ty_b); ty_bbbb = nty++; nrec++;
                r_const1(&b, CONST_EQ, ty_bbbb); eq_bbbb = ntm++; nrec++;
                r_app(&b, eq_bbbb, tm_lhs); ntm++; nrec++;
                r_app(&b, ntm - 1u, tm_abs_ftt); tm_and_xy = ntm++; nrec++;
            }
            /* Backward: {X} |- and(X, Y) */
            op_deduct(&b, sY, s_T); s_Y_eq_T = nst++; nrec++; /* |- Y = T */
            op_assume(&b, X); s_ax = nst++; nrec++;           /* {X} |- X */
            op_deduct(&b, s_ax, s_T); s_x_eq_T = nst++; nrec++; /* {X} |- X = T */
            r_fvar(&b, 99u, ty_bbb); fv_f = ntm++; nrec++;
            op_refl(&b, fv_f); tm_f_x = nst++; nrec++;
            op_mkcomb(&b, tm_f_x, s_x_eq_T); s_f_x = nst++; nrec++;
            op_mkcomb(&b, s_f_x, s_Y_eq_T); s_fxy_ftt = nst++; nrec++;
            op_abs(&b, 99u, ty_bbb, s_fxy_ftt); s_bwd = nst++; nrec++; /* {X} |- and(X, Y) */
            /* Forward: {and(X, Y)} |- X */
            op_assume(&b, tm_and_xy); s_aand = nst++; nrec++;
            op_refl(&b, tm_proj1); s_pr = nst++; nrec++;
            op_mkcomb(&b, s_aand, s_pr); s_app_p = nst++; nrec++; /* |- (\f. f X Y) proj1 = (\f. f T T) proj1 */
            op_beta(&b, tm_lhs, tm_proj1); s_bt1 = nst++; nrec++; /* |- (\f. f X Y) proj1 = proj1 X Y */
            op_beta(&b, tm_abs_ftt, tm_proj1); s_bt2 = nst++; nrec++; /* |- (\f. f T T) proj1 = proj1 T T */
            /* Reduce proj1 X Y = X and proj1 T T = T */
            {
                uint32_t s_p1x, s_p1x_y, tm_lam_x, s_p1xy_x, s_p1t, s_p1t_t, tm_lam_t, s_p1tt_t;
                uint32_t s_l1, s_l2, s_sym_bt1, s_r1;
                op_beta(&b, tm_proj1, X); s_p1x = nst++; nrec++;           /* proj1 X = \b. X */
                op_refl(&b, Y); s_abs_f = nst++; nrec++;
                op_mkcomb(&b, s_p1x, s_abs_f); s_p1x_y = nst++; nrec++;    /* proj1 X Y = (\b. X) Y */
                r_abs(&b, ty_b, X); tm_lam_x = ntm++; nrec++;
                op_beta(&b, tm_lam_x, Y); s_p1xy_x = nst++; nrec++;        /* (\b. X) Y = X */
                op_trans(&b, s_bt1, s_p1x_y); s_l1 = nst++; nrec++;
                op_trans(&b, s_l1, s_p1xy_x); s_bt3 = nst++; nrec++;       /* (\f. f X Y) proj1 = X */

                op_beta(&b, tm_proj1, tm_T); s_p1t = nst++; nrec++;
                op_refl(&b, tm_T); s_r1 = nst++; nrec++;
                op_mkcomb(&b, s_p1t, s_r1); s_p1t_t = nst++; nrec++;
                r_abs(&b, ty_b, tm_T); tm_lam_t = ntm++; nrec++;
                op_beta(&b, tm_lam_t, tm_T); s_p1tt_t = nst++; nrec++;
                op_trans(&b, s_bt2, s_p1t_t); s_l2 = nst++; nrec++;
                op_trans(&b, s_l2, s_p1tt_t); s_bt4 = nst++; nrec++;       /* (\f. f T T) proj1 = T */

                /* Sym(s_bt3): X = (\f. f X Y) proj1 */
                r_app(&b, tm_lhs, tm_proj1); tm_pxy = ntm++; nrec++;
                op_refl(&b, tm_eq_b); s_eqr = nst++; nrec++;
                op_mkcomb(&b, s_eqr, s_bt3); s_1 = nst++; nrec++;
                op_refl(&b, tm_pxy); s_xr = nst++; nrec++;
                op_mkcomb(&b, s_1, s_xr); s_2 = nst++; nrec++;
                op_eqmp(&b, s_2, s_xr); s_sym_bt1 = nst++; nrec++;         /* X = (\f. f X Y) proj1 */
                op_trans(&b, s_sym_bt1, s_app_p); s_l1 = nst++; nrec++;
                op_trans(&b, s_l1, s_bt4); s_x_t = nst++; nrec++;          /* {and(X,Y)} |- X = T */
                /* Sym(s_x_t): T = X */
                op_mkcomb(&b, s_eqr, s_x_t); s_1 = nst++; nrec++;
                op_refl(&b, X); s_xr = nst++; nrec++;
                op_mkcomb(&b, s_1, s_xr); s_2 = nst++; nrec++;
                op_eqmp(&b, s_2, s_xr); s_t_x = nst++; nrec++;
                op_eqmp(&b, s_t_x, s_T); s_fwd = nst++; nrec++;            /* {and(X,Y)} |- X */
            }
            op_deduct(&b, s_bwd, s_fwd); s_res = nst++; nrec++;            /* |- and(X, Y) = X == imp(X, Y) */
            if (pass == 0u) {
                s_imp2 = s_res;
                r_app(&b, tm_eq_b, tm_and_xy); ntm++; nrec++;
                r_app(&b, ntm - 1u, X); tm_imp2 = ntm++; nrec++;
            } else s_imp1 = s_res;
        }
    }
    /* Now generalize 4 times: |- imp1 => |- imp1 = T => ABS(3) => |- all3 => DEDUCT(all3, T) => ABS(2) => ... => |- S_expected! */
    op_deduct(&b, s_imp1, s_T); s_imp1_eq_T = nst++; nrec++;
    op_abs(&b, 3u, ty_b, s_imp1_eq_T); s_all3 = nst++; nrec++;
    op_deduct(&b, s_all3, s_T); s_all3 = nst++; nrec++;
    op_abs(&b, 2u, ty_b, s_all3); s_all2 = nst++; nrec++;
    op_deduct(&b, s_all2, s_T); s_all2 = nst++; nrec++;
    op_abs(&b, 1u, ty_b, s_all2); s_all1 = nst++; nrec++;
    op_deduct(&b, s_all1, s_T); s_all1 = nst++; nrec++;
    op_abs(&b, 0u, ty_b, s_all1); s_all0 = nst++; nrec++;
    (void)s_all0;
    b_rec_end(&b, rp, nrec);
    return b.n;
}

static uint32_t build_reg_blob(uint8_t *out, uint32_t cap, const uint8_t *code, uint32_t ni, const Digest128 *sthm,
                               uint64_t fuel, const uint8_t *cert, uint32_t cert_len) {
    B b; uint32_t rp;
    b_init(&b, out, cap); b_hdr(&b, "CHKR");
    b_u32(&b, ni); b_bytes(&b, code, 4u * ni);
    b_bytes(&b, sthm->b, 128u);
    b_u64(&b, fuel); b_u32(&b, 0u); /* w_n_used = 0 */
    rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL); r_tyfun(&b, 0u, 0u);
    r_bvar(&b, 0u, 0u); r_abs(&b, 0u, 0u);
    r_const1(&b, CONST_EQ, 1u); r_app(&b, 2u, 1u); r_app(&b, 3u, 1u); /* tm 4 = T */
    b_rec_end(&b, rp, 7u);
    b_u32(&b, 4u); /* w_claim_idx = T */
    b_u32(&b, cert_len); b_bytes(&b, cert, cert_len);
    return b.n;
}

static uint32_t build_chk_blob(uint8_t *out, uint32_t cap, const Digest128 *chkh, uint64_t fuel,
                               const Digest128 *used, uint32_t nu, const uint8_t *cert, uint32_t cert_len) {
    B b; uint32_t rp, i;
    b_init(&b, out, cap); b_hdr(&b, "CHKA");
    b_bytes(&b, chkh->b, 128u); b_u64(&b, fuel); b_u32(&b, nu);
    for (i = 0u; i < nu; i++) b_bytes(&b, used[i].b, 128u);
    rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL); r_fvar(&b, 77u, 0u);
    r_const1(&b, CONST_EQ, 0u); r_app(&b, 1u, 0u); r_app(&b, 2u, 0u); /* tm 3 = (FVar(77,bool) = FVar(77,bool)) */
    b_rec_end(&b, rp, 5u);
    b_u32(&b, 3u);
    b_u32(&b, cert_len); b_bytes(&b, cert, cert_len);
    return b.n;
}

static void test_reflection_e2e(void) {
    static uint8_t init_blobs[25][512], init_recs[25][272];
    static uint32_t init_lens[25];
    static uint8_t proof_ok[32768], proof_vac[32768], reg_ok[16384], reg_vac[16384], chk_ok[16384], chk_bad[16384];
    uint32_t n_init = 0u, pl_ok, pl_vac, rl_ok, rl_vac, cl_ok, cl_bad, i;
    uint8_t code_ok[64], code_vac[16]; uint32_t ni_ok = 0u, ni_vac = 0u;
    Digest128 dg, sthm_ok, sthm_vac, chkh, refl_thm, tip1, tip2;
    uint8_t rec_sthm[272], rec_reg[272], rec_chk[272], rec_ref[272], cert_good[4] = { 0x42u, 0x13u, 0x37u, 0x99u }, cert_bad[4] = { 0x00u, 0u, 0u, 0u };
    uint64_t ne1 = 0u, ne2 = 0u;

    /* Checker K_ok: reads claim_len at [128], cert_len at [132], verifies cert_len == 4 and cert[0] == 0x42! */
    emit_ins(code_ok, &ni_ok, 15u, 1u, 0u, 128u);        /* r1 = claim_len */
    emit_ins(code_ok, &ni_ok, 15u, 2u, 0u, 132u);        /* r2 = cert_len */
    emit_imm16(code_ok, &ni_ok, 0u, 3u, 4u);             /* r3 = 4 */
    emit_ins(code_ok, &ni_ok, 12u, 4u, 2u, 3u);          /* r4 = (cert_len == 4) */
    emit_imm16(code_ok, &ni_ok, 20u, 4u, 10u);           /* JZ r4 -> reject (pc 10) */
    emit_ins(code_ok, &ni_ok, 14u, 5u, 1u, 136u);        /* r5 = mem[claim_len + 136] == cert[0] */
    emit_imm16(code_ok, &ni_ok, 0u, 6u, 0x42u);          /* r6 = 0x42 */
    emit_ins(code_ok, &ni_ok, 12u, 4u, 5u, 6u);          /* r4 = (cert[0] == 0x42) */
    emit_imm16(code_ok, &ni_ok, 20u, 4u, 10u);           /* JZ r4 -> reject */
    emit_ins(code_ok, &ni_ok, 22u, 1u, 0u, 0u);          /* pc 9: HALT ACCEPT */
    emit_ins(code_ok, &ni_ok, 22u, 0u, 0u, 0u);          /* pc 10: HALT REJECT */

    /* Checker K_vac: always rejects (HALT 0) */
    emit_ins(code_vac, &ni_vac, 22u, 0u, 0u, 0u);

    core_c_new(&g_st);
    define_test_reflection_roots(&g_st, &dg, init_recs, init_blobs, init_lens, &n_init);
    pl_ok = build_soundness_proof_holb(proof_ok, sizeof(proof_ok), code_ok, ni_ok);
    CHECK(core_c_admit(&g_st, 1u, proof_ok, pl_ok, &sthm_ok, rec_sthm) == OK);
    pl_vac = build_soundness_proof_holb(proof_vac, sizeof(proof_vac), code_vac, ni_vac);
    CHECK(core_c_admit(&g_st, 1u, proof_vac, pl_vac, &sthm_vac, rec_ref) == OK);

    /* 1. Before setting test pin, register_checker MUST fail with ERR_PIN! */
    rl_ok = build_reg_blob(reg_ok, sizeof(reg_ok), code_ok, ni_ok, &sthm_ok, 1000u, cert_good, 4u);
    CHECK(core_c_register_checker(&g_st, reg_ok, rl_ok, &chkh, rec_reg) == ERR_PIN);

    /* 2. Set custom test pin to dg */
    core_test_set_pin(dg.b);

    /* 3. Wrong soundness theorem shape -> ERR_SHAPE! */
    rl_vac = build_reg_blob(reg_vac, sizeof(reg_vac), code_ok, ni_ok, &sthm_vac, 1000u, cert_good, 4u);
    CHECK(core_c_register_checker(&g_st, reg_vac, rl_vac, &chkh, rec_reg) == ERR_SHAPE);

    /* 4. Always-rejecting checker -> ERR_VACUOUS (operational non-vacuity witness!) */
    rl_vac = build_reg_blob(reg_vac, sizeof(reg_vac), code_vac, ni_vac, &sthm_vac, 1000u, cert_good, 4u);
    CHECK(core_c_register_checker(&g_st, reg_vac, rl_vac, &chkh, rec_reg) == ERR_VACUOUS);
    CHECK(core_c_last_vm(&g_st)->status == VM_REJECT);

    /* 5. Valid registration of K_ok succeeds! */
    CHECK(core_c_register_checker(&g_st, reg_ok, rl_ok, &chkh, rec_reg) == OK);
    CHECK(core_c_last_vm(&g_st)->status == VM_ACCEPT);

    /* 6. .chk with bad cert -> ERR_REJECT + last_vm == VM_REJECT + rollback */
    chk_bad[0] = 0u;
    cl_bad = build_chk_blob(chk_bad, sizeof(chk_bad), &chkh, 1000u, &sthm_ok, 1u, cert_bad, 4u);
    {
        uint32_t nth = g_st.n_thms;
        CHECK(core_c_admit(&g_st, 3u, chk_bad, cl_bad, &refl_thm, rec_chk) == ERR_REJECT);
        CHECK(core_c_last_vm(&g_st)->status == VM_REJECT && g_st.n_thms == nth);
    }

    /* 7. .chk with valid cert -> OK, axioms == ALLOWED_AXIOMS (0x07), usable by REF_THM! */
    cl_ok = build_chk_blob(chk_ok, sizeof(chk_ok), &chkh, 1000u, &sthm_ok, 1u, cert_good, 4u);
    CHECK(core_c_admit(&g_st, 3u, chk_ok, cl_ok, &refl_thm, rec_chk) == OK);
    {
        uint32_t cl = 0u, ax = 0u; uint8_t cbuf[1024];
        CHECK(core_c_thm_canon(&g_st, &refl_thm, cbuf, sizeof(cbuf), &cl, &ax) == OK);
        CHECK(ax == ALLOWED_AXIOMS);
    }
    /* Cite reflected theorem via REF_THM in a .holb */
    {
        B b; uint32_t rp; Digest128 d3;
        b_init(&b, g_blob2, sizeof(g_blob2)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
        op_refthm(&b, &refl_thm);
        b_rec_end(&b, rp, 1u);
        CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d3, rec_ref) == OK);
        CHECK(memcmp(d3.b, refl_thm.b, 128u) == 0);
        core_c_tip(&g_st, &tip1, &ne1);

        /* 8. Full genesis core_c_replay produces bit-identical tip and rejects tampered records! */
        core_c_new(&g_st);
        for (i = 0u; i < n_init; i++) CHECK(core_c_replay(&g_st, init_recs[i], init_blobs[i], init_lens[i]) == OK);
        CHECK(core_c_replay(&g_st, rec_sthm, proof_ok, pl_ok) == OK);
        /* Note: rec_sthm was entry 25, proof_vac was entry 26 (we re-used rec_ref earlier, so replay proof_vac too!) */
        {
            uint8_t rec_vac_real[272]; Digest128 dv;
            CHECK(core_c_admit(&g_st, 1u, proof_vac, pl_vac, &dv, rec_vac_real) == OK);
            (void)dv; (void)rec_vac_real;
        }
        /* Tampered result_digest on reg_ok -> ERR_LEDGER + rollback! */
        {
            uint8_t bad_rec[272]; memcpy(bad_rec, rec_reg, 272u); bad_rec[200] ^= 1u;
            CHECK(core_c_replay(&g_st, bad_rec, reg_ok, rl_ok) == ERR_LEDGER);
        }
        CHECK(core_c_replay(&g_st, rec_reg, reg_ok, rl_ok) == OK);
        CHECK(core_c_replay(&g_st, rec_chk, chk_ok, cl_ok) == OK);
        CHECK(core_c_replay(&g_st, rec_ref, b.p, b.n) == OK);
        core_c_tip(&g_st, &tip2, &ne2);
        CHECK(ne1 == ne2 && memcmp(tip1.b, tip2.b, 128u) == 0);
    }
    printf("PASS: ReflectChecker E2E (ERR_PIN, ERR_SHAPE, ERR_VACUOUS, ERR_REJECT, .chk 0x07, REF_THM, genesis replay)\n");
}

/* ---- 5. Hostile 16 MiB deep-nesting & billion-laughs DoS test (<= 100 ms) ---- */
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static void test_dos_16mib(void) {
    B b; Digest128 d; uint8_t rec[272]; uint32_t rp, i; double t0, dt_dag, dt_depth, dt_16m;

    /* A. Billion-laughs DAG bomb: 25 doubling APP steps -> 2^25 leaves in < 1 KiB! */
    core_c_new(&g_st);
    b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL);                  /* ty 0: bool */
    r_tyfun(&b, 0u, 0u);                    /* ty 1: bool->bool */
    r_tyfun(&b, 0u, 1u);                    /* ty 2: bool->bool->bool */
    r_fvar(&b, 0u, 2u);                     /* tm 0: f : bool->bool->bool */
    r_fvar(&b, 1u, 0u);                     /* tm 1: x0 : bool */
    for (i = 0u; i < 24u; i++) {
        uint32_t prev = 1u + 2u * i;
        r_app(&b, 0u, prev);                /* tm (2+2i): f x_i */
        r_app(&b, 2u + 2u * i, prev);       /* tm (3+2i): f x_i x_i */
    }
    op_refl(&b, 1u + 2u * 24u);
    b_rec_end(&b, rp, 5u + 48u + 1u);
    t0 = now_ms();
    CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d, rec) == ERR_LIMIT);
    dt_dag = now_ms() - t0;
    CHECK(dt_dag <= 100.0 && g_st.n_thms == 0u);

    /* B. Deep nesting > MAX_AST_DEPTH (1024) */
    core_c_new(&g_st);
    b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL);                  /* ty 0: bool */
    r_tyfun(&b, 0u, 0u);                    /* ty 1: bool->bool */
    r_fvar(&b, 0u, 1u);                     /* tm 0: f : bool->bool */
    r_fvar(&b, 1u, 0u);                     /* tm 1: x : bool */
    for (i = 0u; i < 1030u; i++) r_app(&b, 0u, 1u + i);
    op_refl(&b, 1031u);
    b_rec_end(&b, rp, 4u + 1030u + 1u);
    t0 = now_ms();
    CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d, rec) == ERR_LIMIT);
    dt_depth = now_ms() - t0;
    CHECK(dt_depth <= 100.0 && g_st.n_thms == 0u);

    /* C. Hostile 16 MiB + 1 byte blob -> instant ERR_LIMIT; exact 16 MiB hostile nested stream -> <= 100 ms */
    t0 = now_ms();
    CHECK(core_c_admit(&g_st, 1u, g_blob, MAX_HOLB_BYTES + 1u, &d, rec) == ERR_LIMIT);
    /* Fill exact 16 MiB blob with valid header + 1030-deep nesting followed by 16 MiB of padding records */
    b_init(&b, g_blob, MAX_HOLB_BYTES); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL); r_tyfun(&b, 0u, 0u); r_fvar(&b, 0u, 1u); r_fvar(&b, 1u, 0u);
    for (i = 0u; i < 1030u; i++) r_app(&b, 0u, 1u + i);
    memset(b.p + b.n, 0xFF, MAX_HOLB_BYTES - b.n);
    b_rec_end(&b, rp, 2000000u);
    CHECK(core_c_admit(&g_st, 1u, g_blob, MAX_HOLB_BYTES, &d, rec) == ERR_LIMIT);
    dt_16m = now_ms() - t0;
    CHECK(dt_16m <= 100.0 && g_st.n_thms == 0u);
    printf("PASS: Hostile DoS suite (billion-laughs=%.2f ms, depth>1024=%.2f ms, 16MiB=%.2f ms; budget<=100 ms)\n", dt_dag, dt_depth, dt_16m);
}

/* ---- 6. 10,000-step .holb replay perf test (>= 7 runs, median <= 250 ms) ---- */
static void test_perf_10k_replay(void) {
    B b; Digest128 d; uint8_t rec[272]; uint32_t rp, i, n_rec = 0u, n_tm = 0u, n_st = 0u;
    uint32_t peak_terms = 0u, peak_types = 0u;
    double times[9];

    /* Build a 10,000-step .holb combining REFL, ASSUME, TRANS, MK_COMB, BETA, EQ_MP, DEDUCT_ANTISYM */
    b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b_rec_start(&b);
    r_tyapp0(&b, TY_BOOL); n_rec++;                     /* ty 0: bool */
    r_tyfun(&b, 0u, 0u); n_rec++;                       /* ty 1: bool->bool */
    r_bvar(&b, 0u, 0u); n_tm++; n_rec++;                /* tm 0: BVar(0, bool) */
    r_abs(&b, 0u, 0u); n_tm++; n_rec++;                 /* tm 1: id = \x:bool. x */
    r_fvar(&b, 0u, 0u); n_tm++; n_rec++;                /* tm 2: x0 : bool */
    op_refl(&b, 1u); n_st++; n_rec++;                   /* step 0: id = id */
    op_refl(&b, 2u); n_st++; n_rec++;                   /* step 1: x0 = x0 */
    /* Generate 2,499 rounds * 4 steps = 9,996 steps + 4 = 10,000 steps total! */
    for (i = 0u; i < 2499u; i++) {
        uint32_t fvi = n_tm, s_r, s_mc, s_bt, s_tr;
        r_fvar(&b, i + 1u, 0u); n_tm++; n_rec++;        /* tm fvi: x_{i+1} */
        op_refl(&b, fvi); s_r = n_st++; n_rec++;        /* step: x = x */
        op_mkcomb(&b, 0u, s_r); s_mc = n_st++; n_rec++; /* step: id x = id x */
        op_beta(&b, 1u, fvi); s_bt = n_st++; n_rec++;   /* step: id x = x */
        op_trans(&b, s_mc, s_bt); s_tr = n_st++; n_rec++; /* step: id x = x */
        (void)s_tr;
    }
    op_trans(&b, 0u, 0u); n_st++; n_rec++;
    op_refl(&b, 1u); n_st++; n_rec++;
    CHECK(n_st == 10000u);
    b_rec_end(&b, rp, n_rec);

    core_c_new(&g_st);
    CHECK(core_c_admit(&g_st, 1u, b.p, b.n, &d, rec) == OK);
    peak_terms = g_st.n_terms; peak_types = g_st.n_types;

    /* 9 timed clean-slate replay runs */
    for (i = 0u; i < 9u; i++) {
        double t0 = now_ms();
        core_c_new(&g_st);
        CHECK(core_c_replay(&g_st, rec, b.p, b.n) == OK);
        times[i] = now_ms() - t0;
    }
    /* Sort 9 doubles */
    {
        uint32_t j;
        for (i = 0u; i < 9u; i++)
            for (j = i + 1u; j < 9u; j++)
                if (times[j] < times[i]) { double t = times[i]; times[i] = times[j]; times[j] = t; }
    }
    printf("PERF: 10,000-step .holb replay (n=9, blob=%u B): median=%.2f ms (min=%.2f..max=%.2f ms, budget<=250 ms)\n",
           b.n, times[4], times[0], times[8]);
    printf("PEAK: n_terms=%u / %u (%.3f%%), n_types=%u / %u (%.3f%%)\n",
           peak_terms, (uint32_t)CAP_TERMS, 100.0 * (double)peak_terms / (double)CAP_TERMS,
           peak_types, (uint32_t)CAP_TYPES, 100.0 * (double)peak_types / (double)CAP_TYPES);
    CHECK(times[4] <= 250.0);
    CHECK(peak_terms * 2u < (uint32_t)CAP_TERMS && peak_types * 2u < (uint32_t)CAP_TYPES);
}

int main(void) {
    test_nist_hashes();
    test_live_hash_and_cli();
    test_chkisa_vm();
    test_hol_conformance_and_tsv();
    test_reflection_e2e();
    test_dos_16mib();
    test_perf_10k_replay();
    printf("ALL test_seed TESTS PASSED!\n");
    return 0;
}
