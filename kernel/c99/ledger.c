#include "core.h"
#include <string.h>

int rd_u8(const uint8_t *b, uint32_t l, uint32_t *p, uint8_t *o) { if (*p >= l) return ERR_DECODE; *o = b[(*p)++]; return OK; }
int rd_u16(const uint8_t *b, uint32_t l, uint32_t *p, uint16_t *o) { if (l - *p < 2u) return ERR_DECODE; *o = le_rd16(b + *p); *p += 2u; return OK; }
int rd_u32(const uint8_t *b, uint32_t l, uint32_t *p, uint32_t *o) { if (l - *p < 4u) return ERR_DECODE; *o = le_rd32(b + *p); *p += 4u; return OK; }
int rd_u64(const uint8_t *b, uint32_t l, uint32_t *p, uint64_t *o) { if (l - *p < 8u) return ERR_DECODE; *o = le_rd64(b + *p); *p += 8u; return OK; }
static int emit_b(const uint8_t *p, uint32_t n, uint32_t *em, HashV2 *hv, uint8_t *dst, uint32_t cap, uint32_t *pos) {
    if (n > MAX_CANON_BYTES - *em) return ERR_LIMIT;
    *em += n; if (hv != NULL) hv2_update(hv, p, n);
    if (dst != NULL) { if (n > cap - *pos) return ERR_LIMIT; memcpy(dst + *pos, p, n); *pos += n; }
    return OK;
}
int canon_emit(CoreState *st, uint32_t is_tm, uint32_t root, HashV2 *hv, uint8_t *dst, uint32_t cap, uint32_t *pos) {
    uint32_t sp = 1u, em = 0u; uint8_t b[8]; st->c_stk_k[0] = is_tm; st->c_stk_id[0] = root; st->c_stk_ch[0] = 0u;
    while (sp > 0u) {
        uint32_t top = sp - 1u, k = st->c_stk_k[top], id = st->c_stk_id[top], ch = st->c_stk_ch[top], off = 0u, cnt = 0u;
        if (k == 0u) {
            const TypeNode *nd = &st->types[id];
            if (nd->tag == TY_VAR) { b[0] = TY_VAR; le_wr16(b + 1u, (uint16_t)nd->a); TRY(emit_b(b, 3u, &em, hv, dst, cap, pos)); sp--; continue; }
            if (ch == 0u) { b[0] = TY_APP; le_wr32(b + 1u, st->ctors[nd->a].ext_id); le_wr16(b + 5u, (uint16_t)nd->n); TRY(emit_b(b, 7u, &em, hv, dst, cap, pos)); }
            off = nd->off; cnt = nd->n;
        } else {
            const TermNode *nd = &st->terms[id];
            if (nd->tag == TM_BVAR || nd->tag == TM_FVAR) {
                b[0] = nd->tag; le_wr32(b + 1u, nd->a); TRY(emit_b(b, 5u, &em, hv, dst, cap, pos));
                st->c_stk_k[top] = 0u; st->c_stk_id[top] = nd->b; st->c_stk_ch[top] = 0u; continue;
            } else if (nd->tag == TM_CONST) {
                if (ch == 0u) { b[0] = TM_CONST; le_wr32(b + 1u, st->consts[nd->a].ext_id); le_wr16(b + 5u, (uint16_t)nd->n); TRY(emit_b(b, 7u, &em, hv, dst, cap, pos)); }
                off = nd->b; cnt = nd->n;
            } else if (ch == 0u) {
                b[0] = nd->tag; TRY(emit_b(b, 1u, &em, hv, dst, cap, pos)); if (sp >= MAX_AST_DEPTH + 12u) return ERR_LIMIT;
                st->c_stk_ch[top] = 1u; st->c_stk_k[sp] = (nd->tag == TM_APP) ? 1u : 0u; st->c_stk_id[sp] = nd->a; st->c_stk_ch[sp++] = 0u; continue;
            } else { st->c_stk_k[top] = 1u; st->c_stk_id[top] = nd->b; st->c_stk_ch[top] = 0u; continue; }
        }
        if (ch < cnt) {
            uint32_t tgt = (ch + 1u == cnt) ? top : sp;
            if (tgt == sp) { if (sp >= MAX_AST_DEPTH + 12u) return ERR_LIMIT; st->c_stk_ch[top] = ch + 1u; sp++; }
            st->c_stk_k[tgt] = 0u; st->c_stk_id[tgt] = st->ty_args[off + ch]; st->c_stk_ch[tgt] = 0u;
        } else sp--;
    }
    return OK;
}
int canon_term_hash(CoreState *st, uint32_t tm, Digest128 *out) {
    HashV2 hv; TRY(canon_emit(st, 1u, tm, NULL, NULL, 0u, NULL));
    hv2_init(&hv, (const uint8_t *)"WRELA-V2-THM", 13u); TRY(canon_emit(st, 1u, tm, &hv, NULL, 0u, NULL)); hv2_final(&hv, out->b); return OK;
}
static int mem_wr(uint8_t *m, uint32_t *p, const uint8_t *s, uint32_t n) { if (n > MAX_CHK_ENV - *p) return ERR_LIMIT; memcpy(m + *p, s, n); *p += n; return OK; }
int encode_pkg_mem(CoreState *st, const uint32_t *ctx, uint32_t n_ctx, uint32_t claim, uint32_t *clen_out) {
    uint32_t n_ct = 0u, n_cn = 0u, pos = 136u, i; uint8_t b[8];
    TRY(hol_collect_sig(st, ctx, n_ctx, claim, &n_ct, &n_cn));
    le_wr32(b, n_ct); TRY(mem_wr(st->vm_mem, &pos, b, 4u));
    for (i = 0u; i < n_ct; i++) { le_wr32(b, st->ctors[st->sig_ct[i]].ext_id); le_wr16(b + 4u, st->ctors[st->sig_ct[i]].arity); TRY(mem_wr(st->vm_mem, &pos, b, 6u)); }
    le_wr32(b, n_cn); TRY(mem_wr(st->vm_mem, &pos, b, 4u));
    for (i = 0u; i < n_cn; i++) {
        const ConstEntry *ce = &st->consts[st->sig_cn[i]]; le_wr32(b, ce->ext_id); le_wr16(b + 4u, ce->arity);
        TRY(mem_wr(st->vm_mem, &pos, b, 6u)); TRY(canon_emit(st, 0u, ce->ty, NULL, st->vm_mem, MAX_CHK_ENV, &pos));
    }
    le_wr32(b, n_ctx); TRY(mem_wr(st->vm_mem, &pos, b, 4u));
    for (i = 0u; i < n_ctx; i++) TRY(canon_emit(st, 1u, ctx[i], NULL, st->vm_mem, MAX_CHK_ENV, &pos));
    TRY(canon_emit(st, 1u, claim, NULL, st->vm_mem, MAX_CHK_ENV, &pos)); *clen_out = pos - 136u; return OK;
}
static int check_hdr(const uint8_t *b, uint32_t l, uint32_t *p, const char *m) {
    if (l > MAX_HOLB_BYTES) return ERR_LIMIT; else if (l < 8u || memcmp(b, m, 4u) != 0 || b[4] != 2u || b[5] != 2u || b[6] || b[7]) return ERR_DECODE;
    *p = 8u; return OK;
}
static int decode_records(CoreState *st, const uint8_t *b, uint32_t l, uint32_t *p, int allow_ops) {
    uint32_t n_rec, i, a, c, out; uint16_t n; int last_op = 0; st->n_pool_ty = st->n_pool_tm = st->n_steps = st->n_hyps = 0u;
    TRY(rd_u32(b, l, p, &n_rec)); if (n_rec > MAX_RECORDS) return ERR_LIMIT;
    for (i = 0u; i < n_rec; i++) {
        uint8_t tag; TRY(rd_u8(b, l, p, &tag));
        if (tag == TY_VAR) {
            uint16_t v; TRY(rd_u16(b, l, p, &v)); TRY(hol_mk_ty(st, TY_VAR, v, NULL, 0u, &out));
            if (st->n_pool_ty >= CAP_POOL_TY) return ERR_LIMIT; else { st->pool_ty[st->n_pool_ty++] = out; last_op = 0; }
        } else if (tag == TY_APP || tag == TM_CONST) {
            uint32_t args[MAX_TY_ARITY], j, idx; TRY(rd_u32(b, l, p, &a)); TRY(rd_u16(b, l, p, &n)); if (n > MAX_TY_ARITY) return ERR_LIMIT;
            for (j = 0u; j < n; j++) { TRY(rd_u32(b, l, p, &c)); if (c >= st->n_pool_ty) return ERR_DECODE; args[j] = st->pool_ty[c]; }
            idx = (tag == TY_APP) ? hol_find_ctor(st, a) : hol_find_const(st, a); if (idx == NONE_IDX) return ERR_UNKNOWN;
            if (tag == TY_APP) { TRY(hol_mk_ty(st, TY_APP, idx, args, n, &out)); if (st->n_pool_ty >= CAP_POOL_TY) return ERR_LIMIT; st->pool_ty[st->n_pool_ty++] = out; }
            else { TRY(hol_mk_tm(st, TM_CONST, idx, 0u, args, n, &out)); if (st->n_pool_tm >= CAP_POOL_TM) return ERR_LIMIT; st->pool_tm[st->n_pool_tm++] = out; }
            last_op = 0;
        } else if (tag >= TM_BVAR && tag <= TM_ABS) {
            TRY(rd_u32(b, l, p, &a)); TRY(rd_u32(b, l, p, &c));
            if (tag == TM_BVAR || tag == TM_FVAR) { if (c >= st->n_pool_ty) return ERR_DECODE; c = st->pool_ty[c]; }
            else if (tag == TM_APP) { if (a >= st->n_pool_tm || c >= st->n_pool_tm) return ERR_DECODE; a = st->pool_tm[a]; c = st->pool_tm[c]; }
            else { if (a >= st->n_pool_ty || c >= st->n_pool_tm) return ERR_DECODE; a = st->pool_ty[a]; c = st->pool_tm[c]; }
            TRY(hol_mk_tm(st, tag, a, c, NULL, 0u, &out));
            if (st->n_pool_tm >= CAP_POOL_TM) return ERR_LIMIT; else { st->pool_tm[st->n_pool_tm++] = out; last_op = 0; }
        } else if (allow_ops && tag >= 0x20u && tag <= 0x2Du) {
            if (st->n_steps >= MAX_PROOF_OPS) return ERR_LIMIT; else TRY(hol_exec_op(st, (uint8_t)(tag - 0x20u), b, l, p));
            last_op = 1;
        } else return ERR_DECODE;
    }
    return (allow_ops && (st->n_steps == 0u || !last_op)) ? ERR_DECODE : OK;
}
static int decode_tail(CoreState *st, const uint8_t *b, uint32_t l, uint32_t *p, uint64_t *fuel, uint32_t *nu, uint32_t *cl, const uint8_t **cert, uint32_t *clen) {
    uint32_t cidx, i; TRY(rd_u64(b, l, p, fuel)); TRY(rd_u32(b, l, p, nu));
    if (*nu > MAX_CHK_REFS) return ERR_LIMIT; else if (l - *p < (*nu) * 128u) return ERR_DECODE;
    for (i = 0u; i < *nu; i++) { memcpy(st->used_scratch[i].b, b + *p, 128u); *p += 128u; }
    TRY(decode_records(st, b, l, p, 0)); TRY(rd_u32(b, l, p, &cidx)); TRY(rd_u32(b, l, p, clen));
    if (cidx >= st->n_pool_tm || l - *p != *clen) return ERR_DECODE; else { *cl = st->pool_tm[cidx]; *cert = b + *p; return OK; }
}
static int apply_kind(CoreState *st, uint32_t kind, const uint8_t *blob, uint32_t len, Digest128 *out) {
    uint32_t pos = 0u, nu = 0u, cl = 0u, clen = 0u; uint64_t fuel = 0u; const uint8_t *cert = NULL;
    if (kind == 1u) {
        const StepThm *last; TRY(check_hdr(blob, len, &pos, "HOLB")); TRY(decode_records(st, blob, len, &pos, 1));
        if (pos != len) return ERR_DECODE; else last = &st->steps[st->n_steps - 1u];
        if (last->hyp_len != 0u) return ERR_RULE; else if ((last->axioms & ~ALLOWED_AXIOMS) != 0u) return ERR_AXIOM;
        return hol_insert_thm(st, last->concl, last->axioms, out, NULL);
    } else if (kind == 2u) {
        uint32_t ni; const uint8_t *code; Digest128 sthm; TRY(check_hdr(blob, len, &pos, "CHKR")); TRY(rd_u32(blob, len, &pos, &ni));
        if (ni == 0u) return ERR_DECODE; else if (ni > MAX_CHK_INSTRS) return ERR_LIMIT; else if (len - pos < ni * 4u + 128u) return ERR_DECODE;
        code = blob + pos; pos += ni * 4u; memcpy(sthm.b, blob + pos, 128u); pos += 128u;
        TRY(decode_tail(st, blob, len, &pos, &fuel, &nu, &cl, &cert, &clen));
        return hol_reg_chk_body(st, code, ni, &sthm, fuel, st->used_scratch, nu, cl, cert, clen, out);
    } else if (kind == 3u) {
        Digest128 ch; TRY(check_hdr(blob, len, &pos, "CHKA")); if (len - pos < 128u) return ERR_DECODE;
        memcpy(ch.b, blob + pos, 128u); pos += 128u; TRY(decode_tail(st, blob, len, &pos, &fuel, &nu, &cl, &cert, &clen));
        return hol_admit_chk_body(st, &ch, fuel, st->used_scratch, nu, cl, cert, clen, out);
    }
    return ERR_DECODE;
}
static void blob_tag(uint32_t k, const uint8_t **t, uint32_t *tl) { *t = (const uint8_t *)((k == 1u) ? "WRELA-V2-HOLB" : ((k == 2u) ? "WRELA-V2-REG" : "WRELA-V2-CHK")); *tl = (k == 1u) ? 14u : 13u; }
static void advance_tip(CoreState *st, const uint8_t rec[272]) { HashV2 hv; hv2_init(&hv, (const uint8_t *)"WRELA-V2-LEDGER", 16u); hv2_update(&hv, st->tip.b, 128u); hv2_update(&hv, rec, 272u); hv2_final(&hv, st->tip.b); st->n_entries++; }
static int commit_tx(CoreState *st, uint32_t kind, const uint8_t *blob, uint32_t len, Digest128 *d_out, uint8_t rec_out[272]) {
    TxMark mk; Digest128 res; uint8_t rec[272]; const uint8_t *tag; uint32_t tlen; int rc;
    hol_mark(st, &mk); rc = apply_kind(st, kind, blob, len, &res);
    if (rc != OK) { hol_rollback(st, &mk); return rc; }
    memcpy(rec, "LDG2", 4u); le_wr64(rec + 4u, st->n_entries); rec[12] = (uint8_t)kind; rec[13] = rec[14] = rec[15] = 0u;
    blob_tag(kind, &tag, &tlen); hv2_hash(tag, tlen, blob, len, rec + 16u); memcpy(rec + 144u, res.b, 128u); advance_tip(st, rec);
    if (d_out != NULL) *d_out = res;
    if (rec_out != NULL) memcpy(rec_out, rec, 272u);
    return OK;
}
int core_c_admit(CoreState *st, uint32_t k, const uint8_t *b, uint32_t l, Digest128 *t, uint8_t r[272]) { return (k == 1u || k == 3u) ? commit_tx(st, k, b, l, t, r) : ERR_DECODE; }
int core_c_register_checker(CoreState *st, const uint8_t *b, uint32_t l, Digest128 *c, uint8_t r[272]) { return commit_tx(st, 2u, b, l, c, r); }
int core_c_replay(CoreState *st, const uint8_t rec[272], const uint8_t *blob, uint32_t len) {
    TxMark mk; const uint8_t *tag; uint32_t tlen, kind = (uint32_t)rec[12]; Digest128 bh, res; int rc;
    if (memcmp(rec, "LDG2", 4u) != 0 || rec[13] || rec[14] || rec[15] || kind < 1u || kind > 3u || le_rd64(rec + 4u) != st->n_entries) return ERR_LEDGER;
    else if (len > MAX_HOLB_BYTES) return ERR_LIMIT;
    blob_tag(kind, &tag, &tlen); hv2_hash(tag, tlen, blob, len, bh.b); if (memcmp(bh.b, rec + 16u, 128u) != 0) return ERR_LEDGER;
    hol_mark(st, &mk); rc = apply_kind(st, kind, blob, len, &res);
    if (rc != OK) { hol_rollback(st, &mk); return rc; }
    else if (memcmp(res.b, rec + 144u, 128u) != 0) { hol_rollback(st, &mk); return ERR_LEDGER; }
    advance_tip(st, rec); return OK;
}
int core_c_thm_canon(CoreState *st, const Digest128 *d, uint8_t *out, uint32_t cap, uint32_t *len, uint32_t *axioms) {
    uint32_t hit = hol_find_thm(st, d), pos = 0u; if (hit == NONE_IDX) return ERR_UNKNOWN;
    TRY(canon_emit(st, 1u, st->thms[hit].concl, NULL, out, cap, &pos));
    if (len != NULL) *len = pos;
    if (axioms != NULL) *axioms = st->thms[hit].axioms;
    return OK;
}
