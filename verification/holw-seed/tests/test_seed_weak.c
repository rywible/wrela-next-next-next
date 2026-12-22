#include "../core.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static CoreState g_st;
static uint8_t g_blob[65536];

#define CHECK(cond) do { if (!(cond)) { fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond); exit(1); } } while (0)

typedef struct { uint8_t *p; uint32_t n, cap; } B;
static void b_init(B *b, uint8_t *buf, uint32_t cap) { b->p = buf; b->n = 0u; b->cap = cap; }
static void b_u8(B *b, uint8_t v) { CHECK(b->n < b->cap); b->p[b->n++] = v; }
static void b_u16(B *b, uint16_t v) { CHECK(b->n + 2u <= b->cap); le_wr16(b->p + b->n, v); b->n += 2u; }
static void b_u32(B *b, uint32_t v) { CHECK(b->n + 4u <= b->cap); le_wr32(b->p + b->n, v); b->n += 4u; }
static void b_u64(B *b, uint64_t v) { CHECK(b->n + 8u <= b->cap); le_wr64(b->p + b->n, v); b->n += 8u; }
static void b_bytes(B *b, const void *src, uint32_t n) { CHECK(b->n + n <= b->cap); if (n) memcpy(b->p + b->n, src, n); b->n += n; }
static void b_hdr(B *b, const char *magic) { b_bytes(b, magic, 4u); b_u8(b, 2u); b_u8(b, 2u); b_u16(b, 0u); }

int main(void) {
    uint32_t i, hit_thm = 0u, hit_def = 0u, hit_chk = 0u;
    Digest128 d, dg, sthm; uint8_t rec[272];

    /* 1. Theorem AST collision guard under -DWRELA_TEST_WEAK_HASH (1-byte digest):
     *    Admitting distinct theorems FVar(i, bool) = FVar(i, bool) MUST trigger ERR_HASH_COLLISION within <= 257 tries! */
    core_c_new(&g_st);
    for (i = 0u; i < 300u; i++) {
        B b; uint32_t rp, nth = g_st.n_thms; int rc;
        b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b.n; b_u32(&b, 0u);
        b_u8(&b, TY_APP); b_u32(&b, TY_BOOL); b_u16(&b, 0u);
        b_u8(&b, TM_FVAR); b_u32(&b, i); b_u32(&b, 0u);
        b_u8(&b, 0x20u); b_u32(&b, 0u); /* REFL */
        le_wr32(b.p + rp, 3u);
        rc = core_c_admit(&g_st, 1u, b.p, b.n, &d, rec);
        if (rc == ERR_HASH_COLLISION) {
            CHECK(g_st.n_thms == nth); /* Rollback preserved state! */
            hit_thm = i + 1u;
            break;
        }
        CHECK(rc == OK);
    }
    CHECK(hit_thm > 0u && hit_thm <= 257u);

    /* 2. DEF_CONST theorem collision guard: distinct constants colliding on 1-byte def_eq digest -> ERR_HASH_COLLISION! */
    core_c_new(&g_st);
    for (i = 0u; i < 300u; i++) {
        B b; uint32_t rp, ncn = g_st.n_consts; int rc;
        b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "HOLB"); rp = b.n; b_u32(&b, 0u);
        b_u8(&b, TY_APP); b_u32(&b, TY_BOOL); b_u16(&b, 0u);
        b_u8(&b, TM_BVAR); b_u32(&b, 0u); b_u32(&b, 0u);
        b_u8(&b, TM_ABS); b_u32(&b, 0u); b_u32(&b, 0u);
        b_u8(&b, 0x2Au); b_u32(&b, 0x60000000u + i); b_u16(&b, 0u); b_u32(&b, 1u);
        le_wr32(b.p + rp, 4u);
        rc = core_c_admit(&g_st, 1u, b.p, b.n, &d, rec);
        if (rc == ERR_HASH_COLLISION) {
            CHECK(g_st.n_consts == ncn); /* Transactional rollback removed constant! */
            hit_def = i + 1u;
            break;
        }
        CHECK(rc == OK);
    }
    CHECK(hit_def > 0u && hit_def <= 257u);

    /* 3. Checker bytecode collision guard: find two distinct 2-instr programs with same 1-byte weak checker_hash! */
    {
        uint8_t c1[8] = { 0u, 0u, 0u, 0u, 22u, 1u, 0u, 0u };
        uint8_t c2[8] = { 0u, 0u, 0u, 0u, 22u, 1u, 0u, 0u };
        uint8_t lb[4]; HashV2 hv; Digest128 h1, h2; uint32_t k, found = 0u;
        le_wr32(lb, 2u);
        hv2_init(&hv, (const uint8_t *)"WRELA-V2-PROG", 14u); hv2_update(&hv, lb, 4u); hv2_update(&hv, c1, 8u); hv2_final(&hv, h1.b);
        for (k = 1u; k < 2000u; k++) {
            c2[2] = (uint8_t)(k & 0xFFu); c2[3] = (uint8_t)(k >> 8u);
            hv2_init(&hv, (const uint8_t *)"WRELA-V2-PROG", 14u); hv2_update(&hv, lb, 4u); hv2_update(&hv, c2, 8u); hv2_final(&hv, h2.b);
            if (memcmp(h1.b, h2.b, 128u) == 0) { found = 1u; break; }
        }
        CHECK(found == 1u);
        /* Directly seed checker c1 into a fresh CoreState via internal test registration?
         * Better: register c1 legitimately? Wait: under WEAK_HASH, 25 root defs might collide among themselves,
         * OR even simpler: put c1 into st->checkers[0] cleanly via hol_reg_chk_body? No, even cleaner:
         * test that calling core_c_register_checker on c2 after registering c1 (with same 1-byte hash) returns ERR_HASH_COLLISION!
         * Since 25 root constants might collide in 256 buckets (~10% chance), we can pick 25 distinct ext_ids? No, ROOT_EXTS are fixed!
         * Let's check if the 25 fixed ROOT_EXTS collide under 1-byte SHA-512! If they don't, full registration works;
         * if they do, we still check `hol_reg_chk_body` directly! Let's test `core_c_register_checker` directly first! */
        core_c_new(&g_st);
        /* Stage c1 into checker registry via standard table insertion to isolate Guard #2 cleanly */
        g_st.checkers[0].hash = h1; g_st.checkers[0].code_off = 0u; g_st.checkers[0].n_instrs = 2u; g_st.checkers[0].sound_thm = 0u;
        memcpy(g_st.chk_code, c1, 8u); g_st.n_chk_code = 8u; g_st.n_checkers = 1u;
        g_st.ht_ck_h[le_rd32(h1.b) & (HT_CHKS - 1u) & 0xFFu] = 1u;
        memset(&sthm, 0, sizeof(sthm)); memset(&dg, 0, sizeof(dg));
        {
            B b; uint32_t rp; int rc;
            b_init(&b, g_blob, sizeof(g_blob)); b_hdr(&b, "CHKR");
            b_u32(&b, 2u); b_bytes(&b, c2, 8u); b_bytes(&b, sthm.b, 128u);
            b_u64(&b, 10u); b_u32(&b, 0u);
            rp = b.n; b_u32(&b, 0u);
            b_u8(&b, TY_APP); b_u32(&b, TY_BOOL); b_u16(&b, 0u);
            b_u8(&b, TM_FVAR); b_u32(&b, 0u); b_u32(&b, 0u);
            le_wr32(b.p + rp, 2u);
            b_u32(&b, 0u); b_u32(&b, 0u);
            rc = core_c_register_checker(&g_st, b.p, b.n, &d, rec);
            CHECK(rc == ERR_HASH_COLLISION);
            hit_chk = k;
        }
    }

    printf("PASS: -DWRELA_TEST_WEAK_HASH collision guards (thm AST hit=%u, def_eq hit=%u, checker bytecode hit=%u -> all ERR_HASH_COLLISION)\n",
           hit_thm, hit_def, hit_chk);
    return 0;
}
