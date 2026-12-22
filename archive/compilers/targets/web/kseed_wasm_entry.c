#include "core.h"
#include <string.h>

#define WASM_EXP(n) __attribute__((export_name(n)))
static CoreState g_st;
static uint8_t g_buf[MAX_HOLB_BYTES + 272], g_out[MAX_CANON_BYTES + 4];
static uint32_t g_out_len;

void *memcpy(void *d, const void *s, size_t n) {
    uint8_t *dp = (uint8_t *)d; const uint8_t *sp = (const uint8_t *)s;
    for (size_t i = 0u; i < n; i++) dp[i] = sp[i];
    return d;
}
void *memset(void *d, int v, size_t n) {
    uint8_t *dp = (uint8_t *)d;
    for (size_t i = 0u; i < n; i++) dp[i] = (uint8_t)v;
    return d;
}
int memcmp(const void *a, const void *b, size_t n) {
    const uint8_t *ap = (const uint8_t *)a, *bp = (const uint8_t *)b;
    for (size_t i = 0u; i < n; i++) if (ap[i] != bp[i]) return (int)ap[i] - (int)bp[i];
    return 0;
}

WASM_EXP("kseed_init") void kseed_init(void) { core_c_new(&g_st); g_out_len = 0u; }
WASM_EXP("kseed_in_ptr") uint8_t *kseed_in_ptr(void) { return g_buf; }
WASM_EXP("kseed_out_ptr") uint8_t *kseed_out_ptr(void) { return g_out; }
WASM_EXP("kseed_out_len") uint32_t kseed_out_len(void) { return g_out_len; }
WASM_EXP("kseed_exec") int32_t kseed_exec(uint32_t cmd, uint32_t len) {
    uint32_t ol = 0u; int rc = OK; Digest128 d; uint8_t rec[272];
    g_out_len = 0u;
    if (len > (uint32_t)sizeof(g_buf)) return ERR_LIMIT;
    if (!g_st.initialized) core_c_new(&g_st);
    if (cmd == 0u) rc = OK;
    else if (cmd <= 3u) {
        rc = (cmd == 2u) ? core_c_register_checker(&g_st, g_buf, len, &d, rec) : core_c_admit(&g_st, cmd, g_buf, len, &d, rec);
        if (rc == OK) { memcpy(g_out, d.b, 128u); memcpy(g_out + 128u, rec, 272u); ol = 400u; }
    } else if (cmd == 4u) rc = (len < 272u) ? ERR_DECODE : core_c_replay(&g_st, g_buf, g_buf + 272u, len - 272u);
    else if (cmd == 5u && len == 128u) { memcpy(d.b, g_buf, 128u); g_out[0] = (uint8_t)core_c_has_thm(&g_st, &d); ol = 1u; }
    else if (cmd == 6u && len == 128u) { uint32_t cl = 0u, ax = 0u; memcpy(d.b, g_buf, 128u); if ((rc = core_c_thm_canon(&g_st, &d, g_out + 4u, MAX_CANON_BYTES, &cl, &ax)) == OK) { le_wr32(g_out, ax); ol = 4u + cl; } }
    else if (cmd == 7u && len == 0u) { uint64_t ne = 0u; core_c_tip(&g_st, &d, &ne); memcpy(g_out, d.b, 128u); le_wr64(g_out + 128u, ne); ol = 136u; }
    else if (cmd == 8u && len == 0u) { const VmOut *v = core_c_last_vm(&g_st); le_wr32(g_out, v->status); le_wr32(g_out + 4u, v->trap); le_wr32(g_out + 8u, v->pc); le_wr32(g_out + 12u, 0u); le_wr64(g_out + 16u, v->fuel_used); ol = 24u; }
    else if (cmd == 9u && len == 0u) { if ((rc = core_c_defgraph(&g_st, &d)) == OK) { memcpy(g_out, d.b, 128u); ol = 128u; } }
    else rc = ERR_DECODE;
    g_out_len = (rc == OK) ? ol : 0u;
    return (int32_t)rc;
}
