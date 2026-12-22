#include "core.h"
#include <stdio.h>
#include <string.h>

static CoreState g_st;
static uint8_t g_buf[MAX_HOLB_BYTES + 272], g_out[MAX_CANON_BYTES + 4];

static void to_hex(const uint8_t *in, uint32_t n, char *out) {
    static const char H[16] = "0123456789abcdef"; uint32_t i;
    for (i = 0u; i < n; i++) { out[2u * i] = H[in[i] >> 4u]; out[2u * i + 1u] = H[in[i] & 15u]; }
    out[2u * n] = '\0';
}
static int hex_n(char c) { return (c >= '0' && c <= '9') ? (c - '0') : ((c >= 'a' && c <= 'f') ? (c - 'a' + 10) : -1); }
static int from_hex128(const char *s, Digest128 *out) {
    uint32_t i; if (strlen(s) != 256u) return ERR_DECODE;
    for (i = 0u; i < 128u; i++) { int hi = hex_n(s[2u * i]), lo = hex_n(s[2u * i + 1u]); if (hi < 0 || lo < 0) return ERR_DECODE; out->b[i] = (uint8_t)((hi << 4) | lo); }
    return OK;
}
static int cas_read_checked(const char *dir, uint8_t kind, const uint8_t want[128], uint32_t *blen) {
    char h64[129], path[4096]; uint32_t tlen = (kind == 1u) ? 14u : 13u, tot = 0u; FILE *f; size_t got; Digest128 bh;
    const char *ext = (kind == 1u) ? "holb" : ((kind == 2u) ? "reg" : "chk");
    const uint8_t *tag = (kind == 1u) ? (const uint8_t *)"WRELA-V2-HOLB" : ((kind == 2u) ? (const uint8_t *)"WRELA-V2-REG" : (const uint8_t *)"WRELA-V2-CHK");
    to_hex(want, 64u, h64);
    if ((size_t)snprintf(path, sizeof(path), "%s/v2/%.2s/%s.%s", dir, h64, h64 + 2, ext) >= sizeof(path)) return ERR_LIMIT;
    f = fopen(path, "rb"); if (f == NULL) return ERR_LEDGER;
    while ((got = fread(g_buf + tot, 1u, (MAX_HOLB_BYTES + 1u) - tot, f)) != 0u) { tot += (uint32_t)got; if (tot > MAX_HOLB_BYTES) { fclose(f); return ERR_LIMIT; } }
    if (ferror(f)) { fclose(f); return ERR_LEDGER; }
    fclose(f); hv2_hash(tag, tlen, g_buf, tot, bh.b);
    if (memcmp(bh.b, want, 128u) != 0) return ERR_HASH_COLLISION;
    *blen = tot; return OK;
}
static int replay_cas_dir(const char *dir) {
    char path[4096]; uint8_t rec[272]; FILE *lf; size_t n; core_c_new(&g_st);
    if ((size_t)snprintf(path, sizeof(path), "%s/v2/ledger.bin", dir) >= sizeof(path)) return ERR_LIMIT;
    lf = fopen(path, "rb"); if (lf == NULL) return ERR_LEDGER;
    while ((n = fread(rec, 1u, 272u, lf)) != 0u) {
        uint32_t blen = 0u; int rc = ERR_LEDGER;
        if (n != 272u || rec[12] < 1u || rec[12] > 3u || (rc = cas_read_checked(dir, rec[12], rec + 16u, &blen)) != OK ||
            (rc = core_c_replay(&g_st, rec, g_buf, blen)) != OK) { fclose(lf); return rc; }
    }
    if (ferror(lf)) { fclose(lf); return ERR_LEDGER; } else { fclose(lf); return OK; }
}
static int send_resp(int32_t st, const uint8_t *p, uint32_t len) {
    uint8_t h[8]; le_wr32(h, (uint32_t)st); le_wr32(h + 4u, len);
    return (fwrite(h, 1u, 8u, stdout) == 8u && (len == 0u || fwrite(p, 1u, len, stdout) == len) && fflush(stdout) == 0) ? 0 : -1;
}
static int run_serve(void) {
    uint8_t h[8]; core_c_new(&g_st);
    while (fread(h, 1u, 8u, stdin) == 8u) {
        uint8_t cmd = h[0]; uint32_t len = le_rd32(h + 4u), ol = 0u; int rc = OK;
        if (h[1] || h[2] || h[3]) { (void)send_resp(ERR_DECODE, NULL, 0u); return 2; }
        else if (len > sizeof(g_buf)) { (void)send_resp(ERR_LIMIT, NULL, 0u); return 2; }
        else if (len > 0u && fread(g_buf, 1u, len, stdin) != len) return 2;
        if (cmd == 0u) { (void)send_resp(OK, NULL, 0u); return 0; }
        else if (cmd <= 3u) {
            Digest128 d; uint8_t rec[272];
            rc = (cmd == 2u) ? core_c_register_checker(&g_st, g_buf, len, &d, rec) : core_c_admit(&g_st, cmd, g_buf, len, &d, rec);
            if (rc == OK) { memcpy(g_out, d.b, 128u); memcpy(g_out + 128u, rec, 272u); ol = 400u; }
        } else if (cmd == 4u) rc = (len < 272u) ? ERR_DECODE : core_c_replay(&g_st, g_buf, g_buf + 272u, len - 272u);
        else if (cmd == 5u && len == 128u) { Digest128 d; memcpy(d.b, g_buf, 128u); g_out[0] = (uint8_t)core_c_has_thm(&g_st, &d); ol = 1u; }
        else if (cmd == 6u && len == 128u) { Digest128 d; uint32_t cl = 0u, ax = 0u; memcpy(d.b, g_buf, 128u); if ((rc = core_c_thm_canon(&g_st, &d, g_out + 4u, MAX_CANON_BYTES, &cl, &ax)) == OK) { le_wr32(g_out, ax); ol = 4u + cl; } }
        else if (cmd == 7u && len == 0u) { Digest128 t; uint64_t ne = 0u; core_c_tip(&g_st, &t, &ne); memcpy(g_out, t.b, 128u); le_wr64(g_out + 128u, ne); ol = 136u; }
        else if (cmd == 8u && len == 0u) { const VmOut *v = core_c_last_vm(&g_st); le_wr32(g_out, v->status); le_wr32(g_out + 4u, v->trap); le_wr32(g_out + 8u, v->pc); le_wr32(g_out + 12u, 0u); le_wr64(g_out + 16u, v->fuel_used); ol = 24u; }
        else if (cmd == 9u && len == 0u) { Digest128 d; if ((rc = core_c_defgraph(&g_st, &d)) == OK) { memcpy(g_out, d.b, 128u); ol = 128u; } }
        else if (cmd == 10u && len == 4u) { Digest128 d; uint32_t root = le_rd32(g_buf); if ((rc = core_c_root_digest(&g_st, &root, 1u, &d)) == OK) { memcpy(g_out, d.b, 128u); ol = 128u; } }
        else rc = ERR_DECODE;
        if (send_resp((int32_t)rc, g_out, ol) != 0) return 2;
    }
    return ferror(stdin) ? 2 : 0;
}
int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "serve") == 0) return run_serve();
    if (argc == 4 && strcmp(argv[1], "replay") == 0 && strcmp(argv[2], "--cas") == 0) {
        Digest128 t; uint64_t ne = 0u; char hex[257]; if (replay_cas_dir(argv[3]) != OK) return 2;
        core_c_tip(&g_st, &t, &ne); to_hex(t.b, 128u, hex); printf("tip %s entries %llu\n", hex, (unsigned long long)ne); return 0;
    }
    if ((argc == 5 || argc == 8) && strcmp(argv[1], "has-thm") == 0 && strcmp(argv[2], "--cas") == 0) {
        Digest128 d, want, got; uint32_t i, roots[32] = {0u}; size_t len;
        if (from_hex128(argv[4], &d) != OK || replay_cas_dir(argv[3]) != OK) return 2;
        if (argc == 8) {
            len = strlen(argv[6]);
            if (strcmp(argv[5], "--defgraph") || len == 0u || len > 256u || len % 8u || from_hex128(argv[7], &want) != OK) return 2;
            for (i = 0u; i < len; i++) {
                int h = hex_n(argv[6][i]); if (h < 0) return 2;
                roots[i / 8u] = (roots[i / 8u] << 4u) | (uint32_t)h;
            }
            if (core_c_root_digest(&g_st, roots, (uint32_t)len / 8u, &got) != OK || memcmp(got.b, want.b, 128u)) return 1;
        }
        return core_c_has_thm(&g_st, &d) ? 0 : 1;
    }
    if (argc == 5 && strcmp(argv[1], "defgraph") == 0 && strcmp(argv[2], "--cas") == 0) { Digest128 d; char hex[257]; uint32_t root = 0u; size_t i;
        if (strlen(argv[4]) != 8u || replay_cas_dir(argv[3]) != OK) return 2;
        for (i = 0u; i < 8u; i++) { int h = hex_n(argv[4][i]); if (h < 0) return 2; root = (root << 4u) | (uint32_t)h; }
        if (core_c_root_digest(&g_st, &root, 1u, &d) != OK) return 1;
        to_hex(d.b, 128u, hex); printf("%s\n", hex); return 0; }
    if (argc == 4 && strcmp(argv[1], "stats") == 0 && strcmp(argv[2], "--cas") == 0) {
        if (replay_cas_dir(argv[3]) != OK) return 2;
        printf("entries %llu terms %u types %u consts %u ctors %u thms %u checkers %u\n", (unsigned long long)g_st.n_entries, g_st.n_terms, g_st.n_types, g_st.n_consts, g_st.n_ctors, g_st.n_thms, g_st.n_checkers); return 0;
    }
    fprintf(stderr, "usage: holw-seed <replay --cas D | has-thm --cas D <256hex> [--defgraph <roots-hex> <256hex>] | defgraph --cas D <root8hex> | stats --cas D | serve>\n"); return 2;
}
