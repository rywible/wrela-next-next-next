#include "core.h"
#include <string.h>

/* Pinned v2:sha512+sha3_512 defgraph digest over the 4 anchor roots
 * (C_PROV_HOLW, C_VM_RUN_SPEC, C_PACK_ENV, C_VM_ACCEPT). The remaining
 * 21 template-vocabulary constants (BYTES_LEN/N128 are already in the
 * VM_RUN_SPEC closure; PROG_LEAF/NODE, W32, NIB_5..15 are pure program
 * encodings) are fetched by build_template from VOCAB_EXTS and are bound
 * by the genesis CAS tip hash in docs/tcb.lock, not by this pin. */
static const uint8_t PIN_REFLECT_DEFGRAPH[128] = {
    0x7fu, 0xb0u, 0xb4u, 0x1cu, 0x96u, 0x70u, 0x7fu, 0x00u, 0x05u, 0x82u, 0x84u, 0xfau, 0x19u, 0x44u, 0x89u, 0xd2u, 0x95u, 0x7cu, 0xbeu, 0x1eu, 0x3du, 0x49u, 0xe6u, 0xfcu, 0x7cu, 0xecu, 0x7fu, 0xd1u, 0xe0u, 0x18u, 0x3fu, 0x35u, 0x15u, 0x39u, 0xa8u, 0xa9u, 0xdeu, 0x33u, 0xe6u, 0x0eu, 0x00u, 0xfcu, 0xc0u, 0x13u, 0x93u, 0xc2u, 0xd1u, 0x2au, 0xb1u, 0x98u, 0xceu, 0x6fu, 0x8du, 0xffu, 0xc9u, 0xd7u, 0xcfu, 0x32u, 0x88u, 0x59u, 0xc5u, 0xc6u, 0x22u, 0x07u, 0x98u, 0xafu, 0x81u, 0x83u, 0xfau, 0x43u, 0xe9u, 0xf4u, 0x83u, 0xddu, 0xd0u, 0x42u, 0xd9u, 0x04u, 0x3du, 0x12u, 0x9cu, 0xd3u, 0xb9u, 0x2fu, 0x5cu, 0x98u, 0xb2u, 0x6fu, 0xccu, 0x54u, 0x71u, 0x04u, 0xbcu, 0xdau, 0xb2u, 0x16u, 0xceu, 0xb9u, 0xe5u, 0x67u, 0x8cu, 0xd9u, 0x1eu, 0x53u, 0xe1u, 0x2eu, 0x56u, 0x1au, 0x48u, 0xc4u, 0x5eu, 0x27u, 0x4eu, 0xd1u, 0xfau, 0x2au, 0x9eu, 0xcau, 0x9cu, 0x2bu, 0xf6u, 0x3au, 0xeau, 0x94u, 0x16u, 0x86u, 0xa5u, 0x89u
};
#ifdef WRELA_TEST_CUSTOM_PIN
static uint8_t g_test_pin[128]; static int g_test_pin_set = 0;
void core_test_set_pin(const uint8_t pin[128]) { memcpy(g_test_pin, pin, 128u); g_test_pin_set = 1; }
#endif
static const uint32_t ANCHOR_EXTS[4] = { 0x30100000u, 0x30110000u, 0x30110001u, 0x30110002u };
static const uint32_t VOCAB_EXTS[25] = { 0x30100000u, 0x30110000u, 0x30110001u, 0x30110002u, 0x30110003u, 0x30110004u, 0x30110011u, 0x30110012u, 0x30110013u,
    0x30110020u, 0x30110021u, 0x30110022u, 0x30110023u, 0x30110024u, 0x30110025u, 0x30110026u, 0x30110027u, 0x30110028u, 0x30110029u, 0x3011002Au, 0x3011002Bu, 0x3011002Cu, 0x3011002Du, 0x3011002Eu, 0x3011002Fu };
#define MIX(h, v) (((h) ^ (v)) * 2654435761u)
#define MAX2(x, y) (((x) > (y)) ? (x) : (y))
#ifdef WRELA_TEST_WEAK_HASH
#define BKT(h, m) ((h) & (m) & 0xFFu)
#else
#define BKT(h, m) ((h) & (m))
#endif
#define HT_LINK(hd, nx, b, i) do { (nx)[i] = (hd)[b]; (hd)[b] = (i) + 1u; } while (0)
#define PACK_DG(k, e, i) (((uint64_t)(k) << 49u) | ((uint64_t)(e) << 17u) | (uint64_t)(i))
#define MK_TV(st, v, o) hol_mk_ty(st, TY_VAR, v, NULL, 0u, o)
#define MK_BV(st, i, t, o) hol_mk_tm(st, TM_BVAR, i, t, NULL, 0u, o)
#define MK_FV(st, i, t, o) hol_mk_tm(st, TM_FVAR, i, t, NULL, 0u, o)
#define MK_CN(st, c, a, n, o) hol_mk_tm(st, TM_CONST, c, 0u, a, n, o)
#define MK_AP(st, f, a, o) hol_mk_tm(st, TM_APP, f, a, NULL, 0u, o)
#define MK_AB(st, d, b, o) hol_mk_tm(st, TM_ABS, d, b, NULL, 0u, o)

static uint32_t h_ty(const TypeNode *n, const uint32_t *a) {
    uint32_t h = MIX(MIX(MIX(2166136261u, n->tag), n->a), n->n), i;
    for (i = 0u; i < n->n; i++) h = MIX(h, a[i]);
    return BKT(h, HT_TYPES - 1u);
}
static uint32_t h_tm(const TermNode *n, const uint32_t *a) {
    uint32_t h = MIX(MIX(MIX(2166136261u, n->tag), n->a), n->n), i;
    if (n->tag == TM_CONST) { for (i = 0u; i < n->n; i++) h = MIX(h, a[i]); } else h = MIX(h, n->b);
    return BKT(h, HT_TERMS - 1u);
}
void hol_mark(const CoreState *st, TxMark *m) {
    m->n_types = st->n_types; m->n_ty_args = st->n_ty_args; m->n_terms = st->n_terms; m->n_ctors = st->n_ctors;
    m->n_consts = st->n_consts; m->n_thms = st->n_thms; m->n_checkers = st->n_checkers; m->n_chk_code = st->n_chk_code;
}
void hol_rollback(CoreState *st, const TxMark *m) {
    uint32_t i;
    for (i = st->n_types; i > m->n_types; i--) st->ht_ty_h[h_ty(&st->types[i - 1u], st->ty_args + st->types[i - 1u].off)] = st->ht_ty_n[i - 1u];
    for (i = st->n_terms; i > m->n_terms; i--) st->ht_tm_h[h_tm(&st->terms[i - 1u], st->ty_args + st->terms[i - 1u].b)] = st->ht_tm_n[i - 1u];
    for (i = st->n_ctors; i > m->n_ctors; i--) st->ht_ct_h[BKT(st->ctors[i - 1u].ext_id * 2654435761u, HT_CTORS - 1u)] = st->ht_ct_n[i - 1u];
    for (i = st->n_consts; i > m->n_consts; i--) st->ht_cn_h[BKT(st->consts[i - 1u].ext_id * 2654435761u, HT_CONSTS - 1u)] = st->ht_cn_n[i - 1u];
    for (i = st->n_thms; i > m->n_thms; i--) st->ht_th_h[BKT(le_rd32(st->thms[i - 1u].digest.b), HT_THMS - 1u)] = st->ht_th_n[i - 1u];
    for (i = st->n_checkers; i > m->n_checkers; i--) st->ht_ck_h[BKT(le_rd32(st->checkers[i - 1u].hash.b), HT_CHKS - 1u)] = st->ht_ck_n[i - 1u];
    st->n_types = m->n_types; st->n_ty_args = m->n_ty_args; st->n_terms = m->n_terms; st->n_ctors = m->n_ctors;
    st->n_consts = m->n_consts; st->n_thms = m->n_thms; st->n_checkers = m->n_checkers; st->n_chk_code = m->n_chk_code;
}
uint32_t hol_find_ctor(const CoreState *st, uint32_t e) { uint32_t c; for (c = st->ht_ct_h[BKT(e * 2654435761u, HT_CTORS - 1u)]; c; c = st->ht_ct_n[c - 1u]) if (st->ctors[c - 1u].ext_id == e) return c - 1u; return NONE_IDX; }
uint32_t hol_find_const(const CoreState *st, uint32_t e) { uint32_t c; for (c = st->ht_cn_h[BKT(e * 2654435761u, HT_CONSTS - 1u)]; c; c = st->ht_cn_n[c - 1u]) if (st->consts[c - 1u].ext_id == e) return c - 1u; return NONE_IDX; }
uint32_t hol_find_thm(const CoreState *st, const Digest128 *d) { uint32_t c; for (c = st->ht_th_h[BKT(le_rd32(d->b), HT_THMS - 1u)]; c; c = st->ht_th_n[c - 1u]) if (memcmp(st->thms[c - 1u].digest.b, d->b, 128u) == 0) return c - 1u; return NONE_IDX; }
static uint32_t find_chk(const CoreState *st, const Digest128 *d) { uint32_t c; for (c = st->ht_ck_h[BKT(le_rd32(d->b), HT_CHKS - 1u)]; c; c = st->ht_ck_n[c - 1u]) if (memcmp(st->checkers[c - 1u].hash.b, d->b, 128u) == 0) return c - 1u; return NONE_IDX; }

static void memo_reset(MemoTab *m) { if (++m->ep == 0u) { memset(m->t, 0, sizeof(m->t)); m->ep = 1u; } }
static int memo_op(MemoTab *m, uint32_t ka, uint32_t kb, uint32_t *val, int put) {
    uint32_t i = ((ka * 2654435761u) ^ (kb * 2246822519u)) & (CAP_MEMO - 1u);
    while (m->t[i].ep == m->ep) {
        if (m->t[i].ka == ka && m->t[i].kb == kb) { if (put) m->t[i].val = *val; else *val = m->t[i].val; return 1; }
        i = (i + 1u) & (CAP_MEMO - 1u);
    }
    if (put) { m->t[i].ep = m->ep; m->t[i].ka = ka; m->t[i].kb = kb; m->t[i].val = *val; }
    return 0;
}
static void vis_reset(CoreState *st) { if (++st->vis_ep == 0u) { memset(st->vis_ty, 0, sizeof(st->vis_ty)); memset(st->vis_tm, 0, sizeof(st->vis_tm)); memset(st->vis_ct, 0, sizeof(st->vis_ct)); memset(st->vis_cn, 0, sizeof(st->vis_cn)); st->vis_ep = 1u; } }
static void sift64(uint64_t *a, uint32_t p, uint32_t n) {
    while (2u * p + 1u < n) {
        uint32_t c = 2u * p + 1u; uint64_t t; if (c + 1u < n && a[c + 1u] > a[c]) c++;
        if (a[p] >= a[c]) break; else { t = a[p]; a[p] = a[c]; a[c] = t; p = c; }
    }
}
static void sort_u64(uint64_t *a, uint32_t n) {
    uint32_t i; for (i = n / 2u; i > 0u; i--) sift64(a, i - 1u, n);
    for (i = n; i > 1u; i--) { uint64_t t = a[0]; a[0] = a[i - 1u]; a[i - 1u] = t; sift64(a, 0u, i - 1u); }
}
static int add_ctor(CoreState *st, uint32_t ext_id, uint16_t ar, uint8_t kind, uint32_t *out) {
    uint32_t idx; CtorEntry *e; if (st->n_ctors >= CAP_CTORS) return ERR_LIMIT;
    idx = st->n_ctors++; e = &st->ctors[idx]; e->ext_id = ext_id; e->arity = ar; e->kind = kind; e->pad = 0u;
    e->abs_idx = e->rep_idx = e->rep_abs_thm = e->abs_rep_thm = NONE_IDX;
    HT_LINK(st->ht_ct_h, st->ht_ct_n, BKT(ext_id * 2654435761u, HT_CTORS - 1u), idx); *out = idx; return OK;
}
static int add_const(CoreState *st, uint32_t ext_id, uint16_t ar, uint8_t kind, uint32_t ty, uint32_t rhs, uint32_t own, uint32_t *out) {
    uint32_t idx; ConstEntry *e; if (st->n_consts >= CAP_CONSTS) return ERR_LIMIT;
    idx = st->n_consts++; e = &st->consts[idx]; e->ext_id = ext_id; e->arity = ar; e->kind = kind; e->pad = 0u; e->ty = ty; e->rhs = rhs; e->owner = own;
    HT_LINK(st->ht_cn_h, st->ht_cn_n, BKT(ext_id * 2654435761u, HT_CONSTS - 1u), idx); *out = idx; return OK;
}
static int ty_args_stats(const CoreState *st, const uint32_t *a, uint16_t n, uint16_t *md, int32_t *mv) {
    uint32_t i; *md = 0u; *mv = -1;
    for (i = 0u; i < n; i++) { if (a[i] >= st->n_types) return ERR_DECODE; *md = MAX2(*md, st->types[a[i]].depth); *mv = MAX2(*mv, st->types[a[i]].max_tyvar); }
    return OK;
}
int hol_mk_ty(CoreState *st, uint8_t tag, uint32_t a, const uint32_t *args, uint16_t n, uint32_t *out) {
    TypeNode nd; uint32_t bkt, c, idx; uint16_t md = 0u; int32_t mv = -1;
    if (tag == TY_VAR) { mv = (int32_t)a; n = 0u; }
    else { if (a >= st->n_ctors) return ERR_UNKNOWN; else if (n != st->ctors[a].arity) return ERR_TYPE; TRY(ty_args_stats(st, args, n, &md, &mv)); }
    if ((uint32_t)md + 1u > MAX_AST_DEPTH) return ERR_LIMIT;
    nd.tag = tag; nd.pad = 0u; nd.depth = (uint16_t)(md + 1u); nd.a = a; nd.off = 0u; nd.n = n; nd.max_tyvar = mv; bkt = h_ty(&nd, args);
    for (c = st->ht_ty_h[bkt]; c; c = st->ht_ty_n[c - 1u]) {
        const TypeNode *e = &st->types[c - 1u];
        if (e->tag == nd.tag && e->a == nd.a && e->n == nd.n && (nd.n == 0u || memcmp(st->ty_args + e->off, args, (size_t)nd.n * 4u) == 0)) { *out = c - 1u; return OK; }
    }
    if (st->n_types >= CAP_TYPES || nd.n > CAP_TY_ARGS - st->n_ty_args) return ERR_LIMIT;
    nd.off = st->n_ty_args; if (nd.n > 0u) memcpy(st->ty_args + nd.off, args, (size_t)nd.n * 4u);
    st->n_ty_args += nd.n; idx = st->n_types++; st->types[idx] = nd; HT_LINK(st->ht_ty_h, st->ht_ty_n, bkt, idx); *out = idx; return OK;
}
static int mk_fun(CoreState *st, uint32_t d, uint32_t r, uint32_t *o) { uint32_t a[2]; a[0] = d; a[1] = r; return hol_mk_ty(st, TY_APP, TY_FUN, a, 2u, o); }
static int is_fun(const CoreState *st, uint32_t ty, uint32_t *d, uint32_t *r) {
    const TypeNode *n = &st->types[ty]; if (n->tag != TY_APP || n->a != TY_FUN || n->n != 2u) return 0;
    *d = st->ty_args[n->off]; *r = st->ty_args[n->off + 1u]; return 1;
}
static int subst_ty(CoreState *st, uint32_t ty, const uint32_t *pa, uint32_t np, uint32_t *out) {
    uint32_t sp = 1u, vp = 0u, steps = 0u; if (st->types[ty].max_tyvar < 0) { *out = ty; return OK; }
    memo_reset(&st->ty_memo); st->ty_stk[0].id = ty; st->ty_stk[0].entered = 0u;
    while (sp > 0u) {
        Frame *fr = &st->ty_stk[sp - 1u]; uint32_t id = fr->id, res = id; const TypeNode *nd = &st->types[id];
        if (!fr->entered) {
            if (nd->max_tyvar < 0 || memo_op(&st->ty_memo, id, 0u, &res, 0)) { st->ty_val_stk[vp++] = res; sp--; continue; }
            if (++steps > MAX_TC_STEPS) return ERR_LIMIT;
            if (nd->tag == TY_VAR) {
                if (pa != NULL) { if (nd->a < np) res = pa[nd->a]; } else if (st->tyvar_ep[nd->a] == st->tyvar_ep_cur) res = st->tyvar_val[nd->a];
                memo_op(&st->ty_memo, id, 0u, &res, 1); st->ty_val_stk[vp++] = res; sp--; continue;
            }
            fr->entered = 1u; fr->base = vp; fr->ch = 0u;
        }
        if (fr->ch < nd->n) {
            if (sp >= MAX_AST_DEPTH + 12u || vp >= MAX_TY_ARITY * MAX_AST_DEPTH + 60u) return ERR_LIMIT;
            st->ty_stk[sp].id = st->ty_args[nd->off + fr->ch++]; st->ty_stk[sp++].entered = 0u;
        } else {
            int chg = 0; uint32_t i; for (i = 0u; i < nd->n; i++) if (st->ty_val_stk[fr->base + i] != st->ty_args[nd->off + i]) chg = 1;
            if (chg) TRY(hol_mk_ty(st, TY_APP, nd->a, &st->ty_val_stk[fr->base], (uint16_t)nd->n, &res));
            vp = fr->base; memo_op(&st->ty_memo, id, 0u, &res, 1); st->ty_val_stk[vp++] = res; sp--;
        }
    }
    *out = st->ty_val_stk[0]; return OK;
}
static int tm_scan(CoreState *st, uint32_t root, int bw, uint32_t aa, uint32_t ab) {
    uint32_t sp = 1u, steps = 0u, dum = 1u; if (bw ? (st->terms[root].bvar_depth == 0u) : !st->terms[root].has_fvar) return 0;
    memo_reset(&st->bw_memo); st->bw_n[0] = root; st->bw_l[0] = 0u;
    while (sp > 0u) {
        uint32_t n = st->bw_n[--sp], lvl = st->bw_l[sp]; const TermNode *nd = &st->terms[n];
        if ((bw ? (nd->bvar_depth <= lvl) : !nd->has_fvar) || memo_op(&st->bw_memo, n, lvl, &dum, 0)) continue;
        if (++steps > MAX_TC_STEPS) return ERR_LIMIT; else memo_op(&st->bw_memo, n, lvl, &dum, 1);
        if (bw && nd->tag == TM_BVAR) { if (nd->a == lvl && nd->b != aa) return ERR_TYPE; }
        else if (!bw && nd->tag == TM_FVAR) { if (nd->a == aa && nd->b == ab) return 1; }
        else if (nd->tag == TM_APP) {
            if (sp + 2u > 2u * MAX_AST_DEPTH + 12u) return ERR_LIMIT;
            if (bw ? (st->terms[nd->b].bvar_depth > lvl) : st->terms[nd->b].has_fvar) { st->bw_n[sp] = nd->b; st->bw_l[sp++] = lvl; }
            if (bw ? (st->terms[nd->a].bvar_depth > lvl) : st->terms[nd->a].has_fvar) { st->bw_n[sp] = nd->a; st->bw_l[sp++] = lvl; }
        } else if (nd->tag == TM_ABS) {
            uint32_t nl = bw ? (lvl + 1u) : 0u;
            if (bw ? (st->terms[nd->b].bvar_depth > nl) : st->terms[nd->b].has_fvar) { if (sp + 1u > 2u * MAX_AST_DEPTH + 12u) return ERR_LIMIT; st->bw_n[sp] = nd->b; st->bw_l[sp++] = nl; }
        }
    }
    return 0;
}

int hol_mk_tm(CoreState *st, uint8_t tag, uint32_t a, uint32_t b, const uint32_t *args, uint16_t n, uint32_t *out) {
    TermNode nd; uint32_t bkt, c, idx, d, r; uint16_t md = 0u; int32_t mv = -1;
    nd.tag = tag; nd.has_fvar = 0u; nd.a = a; nd.b = b; nd.n = 0u; nd.ty = 0u; nd.bvar_depth = 0u; nd.max_tyvar = -1;
    if (tag == TM_BVAR || tag == TM_FVAR) {
        if (b >= st->n_types) return ERR_DECODE; else if (tag == TM_BVAR && a == 0xFFFFFFFFu) return ERR_LIMIT;
        md = st->types[b].depth; mv = st->types[b].max_tyvar; nd.has_fvar = (uint8_t)(tag == TM_FVAR); nd.ty = b; nd.bvar_depth = (tag == TM_BVAR) ? (a + 1u) : 0u;
    } else if (tag == TM_CONST) {
        if (a >= st->n_consts) return ERR_UNKNOWN; else if (n != st->consts[a].arity) return ERR_TYPE;
        TRY(ty_args_stats(st, args, n, &md, &mv)); nd.b = 0u; nd.n = n;
    } else if (tag == TM_APP) {
        const TermNode *nf, *na; if (a >= st->n_terms || b >= st->n_terms) return ERR_DECODE;
        nf = &st->terms[a]; na = &st->terms[b]; if (!is_fun(st, nf->ty, &d, &r) || na->ty != d) return ERR_TYPE;
        md = MAX2(nf->depth, na->depth); mv = MAX2(nf->max_tyvar, na->max_tyvar);
        nd.has_fvar = (uint8_t)(nf->has_fvar | na->has_fvar); nd.ty = r; nd.bvar_depth = MAX2(nf->bvar_depth, na->bvar_depth);
    } else {
        const TermNode *nb; if (a >= st->n_types || b >= st->n_terms) return ERR_DECODE; else nb = &st->terms[b];
        md = MAX2(st->types[a].depth, nb->depth); mv = MAX2(st->types[a].max_tyvar, nb->max_tyvar);
        nd.has_fvar = nb->has_fvar; nd.bvar_depth = (nb->bvar_depth > 0u) ? (nb->bvar_depth - 1u) : 0u;
    }
    if ((uint32_t)md + 1u > MAX_AST_DEPTH) return ERR_LIMIT;
    nd.depth = (uint16_t)(md + 1u); nd.max_tyvar = mv; bkt = h_tm(&nd, args);
    for (c = st->ht_tm_h[bkt]; c; c = st->ht_tm_n[c - 1u]) {
        const TermNode *e = &st->terms[c - 1u];
        if (e->tag == nd.tag && e->a == nd.a && e->n == nd.n && (nd.tag == TM_CONST ? (nd.n == 0u || memcmp(st->ty_args + e->b, args, (size_t)nd.n * 4u) == 0) : e->b == nd.b)) { *out = c - 1u; return OK; }
    }
    if (tag == TM_CONST) { if (n == 0u) nd.ty = st->consts[a].ty; else TRY(subst_ty(st, st->consts[a].ty, args, n, &nd.ty)); }
    else if (tag == TM_ABS) { TRY(tm_scan(st, b, 1, a, 0u)); TRY(mk_fun(st, a, st->terms[b].ty, &nd.ty)); }
    if (st->n_terms >= CAP_TERMS) return ERR_LIMIT;
    if (tag == TM_CONST) { if (n > CAP_TY_ARGS - st->n_ty_args) return ERR_LIMIT; nd.b = st->n_ty_args; if (n > 0u) memcpy(st->ty_args + nd.b, args, (size_t)n * 4u); st->n_ty_args += n; }
    idx = st->n_terms++; st->terms[idx] = nd; HT_LINK(st->ht_tm_h, st->ht_tm_n, bkt, idx); *out = idx; return OK;
}
static int mk_ap2(CoreState *st, uint32_t f, uint32_t a, uint32_t b, uint32_t *o) { uint32_t t; TRY(MK_AP(st, f, a, &t)); return MK_AP(st, t, b, o); }

/* Rewriter modes: 0=INST_TYPE, 1=INST_TERM, 2=ABSTRACT, 3=INST_BVAR */
static int term_rw(CoreState *st, uint32_t mode, uint32_t root, uint32_t aa, uint32_t ab, uint32_t *out) {
    uint32_t sp = 1u, vp = 0u, steps = 0u;
    memo_reset(&st->tm_memo); st->tm_stk[0].id = root; st->tm_stk[0].lvl = 0u; st->tm_stk[0].entered = 0u;
    while (sp > 0u) {
        Frame *fr = &st->tm_stk[sp - 1u]; uint32_t id = fr->id, lvl = fr->lvl, res = id; const TermNode *nd = &st->terms[id];
        if (!fr->entered) {
            if ((mode == 0u && nd->max_tyvar < 0) || ((mode == 1u || mode == 2u) && !nd->has_fvar) || (mode == 3u && nd->bvar_depth <= lvl) ||
                memo_op(&st->tm_memo, id, lvl, &res, 0)) { st->val_stk[vp++] = res; sp--; continue; }
            if (++steps > MAX_TC_STEPS) return ERR_LIMIT;
            if (nd->tag == TM_BVAR || nd->tag == TM_FVAR) {
                if (mode == 0u) { uint32_t nt; TRY(subst_ty(st, nd->b, NULL, 0u, &nt)); if (nt != nd->b) TRY(hol_mk_tm(st, nd->tag, nd->a, nt, NULL, 0u, &res)); }
                else if (mode == 3u && nd->tag == TM_BVAR) { if (nd->a == lvl) res = aa; else if (nd->a > lvl) TRY(MK_BV(st, nd->a - 1u, nd->b, &res)); }
                else if (mode == 1u && nd->tag == TM_FVAR) {
                    uint32_t si = ((nd->a * 2654435761u) ^ (nd->b * 2246822519u)) & (SUB_HT_CAP - 1u);
                    while (st->sub_ht[si].ep == st->sub_ep_cur) { if (st->sub_ht[si].id == nd->a && st->sub_ht[si].ty == nd->b) { res = st->sub_ht[si].repl; break; } si = (si + 1u) & (SUB_HT_CAP - 1u); }
                } else if (mode == 2u && nd->tag == TM_FVAR && nd->a == aa && nd->b == ab) TRY(MK_BV(st, lvl, ab, &res));
            } else if (nd->tag == TM_CONST) {
                if (mode == 0u && nd->n > 0u) {
                    uint32_t na[MAX_TY_ARITY], i; int chg = 0;
                    for (i = 0u; i < nd->n; i++) { uint32_t oa = st->ty_args[nd->b + i]; TRY(subst_ty(st, oa, NULL, 0u, &na[i])); if (na[i] != oa) chg = 1; }
                    if (chg) TRY(MK_CN(st, nd->a, na, (uint16_t)nd->n, &res));
                }
            } else { fr->entered = 1u; fr->base = vp; fr->ch = 0u; continue; }
            memo_op(&st->tm_memo, id, lvl, &res, 1); st->val_stk[vp++] = res; sp--; continue;
        }
        if ((nd->tag == TM_APP && fr->ch < 2u) || (nd->tag == TM_ABS && fr->ch == 0u)) {
            if (sp >= MAX_AST_DEPTH + 12u) return ERR_LIMIT;
            st->tm_stk[sp].id = (nd->tag == TM_APP) ? ((fr->ch++ == 0u) ? nd->a : nd->b) : (fr->ch = 1u, nd->b);
            st->tm_stk[sp].lvl = (nd->tag == TM_APP) ? lvl : ((mode >= 2u) ? (lvl + 1u) : 0u); st->tm_stk[sp++].entered = 0u;
        } else {
            uint32_t v0 = st->val_stk[fr->base], v1 = (nd->tag == TM_APP) ? st->val_stk[fr->base + 1u] : nd->a; vp = fr->base;
            if (nd->tag == TM_APP) { if (v0 != nd->a || v1 != nd->b) TRY(MK_AP(st, v0, v1, &res)); }
            else { if (mode == 0u) TRY(subst_ty(st, nd->a, NULL, 0u, &v1)); if (v1 != nd->a || v0 != nd->b) TRY(MK_AB(st, v1, v0, &res)); }
            memo_op(&st->tm_memo, id, lvl, &res, 1); st->val_stk[vp++] = res; sp--;
        }
    }
    *out = st->val_stk[0]; return OK;
}

static int hyp_merge(CoreState *st, uint32_t o1, uint32_t n1, uint32_t ex1, uint32_t o2, uint32_t n2, uint32_t ex2, uint32_t *off, uint32_t *len) {
    uint32_t i = 0u, j = 0u, s = st->n_hyps; if (n1 + n2 > CAP_HYP_POOL - s) return ERR_LIMIT;
    while (i < n1 || j < n2) {
        uint32_t v;
        if (i < n1 && st->hyp_pool[o1 + i] == ex1) { i++; continue; } else if (j < n2 && st->hyp_pool[o2 + j] == ex2) { j++; continue; }
        if (j >= n2 || (i < n1 && st->hyp_pool[o1 + i] < st->hyp_pool[o2 + j])) v = st->hyp_pool[o1 + i++];
        else if (i >= n1 || st->hyp_pool[o2 + j] < st->hyp_pool[o1 + i]) v = st->hyp_pool[o2 + j++];
        else { v = st->hyp_pool[o1 + i++]; j++; }
        st->hyp_pool[st->n_hyps++] = v;
    }
    *off = s; *len = st->n_hyps - s; return OK;
}
static int mk_eq(CoreState *st, uint32_t l, uint32_t r, uint32_t *o) { uint32_t c, ty = st->terms[l].ty; TRY(MK_CN(st, CONST_EQ, &ty, 1u, &c)); return mk_ap2(st, c, l, r, o); }
static int split_eq(const CoreState *st, uint32_t t, uint32_t *l, uint32_t *r) {
    const TermNode *n1 = &st->terms[t], *n2, *n3; if (n1->tag != TM_APP) return 0; else n2 = &st->terms[n1->a];
    if (n2->tag != TM_APP) return 0; else n3 = &st->terms[n2->a];
    if (n3->tag != TM_CONST || n3->a != CONST_EQ) return 0; else { *l = n2->b; *r = n1->b; return 1; }
}
static int mk_true(CoreState *st, uint32_t *o) { uint32_t bv, id; TRY(MK_BV(st, 0u, st->ty_bool, &bv)); TRY(MK_AB(st, st->ty_bool, bv, &id)); return mk_eq(st, id, id, o); }
static int mk_and(CoreState *st, uint32_t p, uint32_t q, uint32_t *o) {
    uint32_t bb, bbb, f, tr, a2, b2, l, r; TRY(mk_fun(st, st->ty_bool, st->ty_bool, &bb)); TRY(mk_fun(st, st->ty_bool, bb, &bbb));
    TRY(MK_BV(st, 0u, bbb, &f)); TRY(mk_true(st, &tr)); TRY(mk_ap2(st, f, p, q, &a2)); TRY(mk_ap2(st, f, tr, tr, &b2));
    TRY(MK_AB(st, bbb, a2, &l)); TRY(MK_AB(st, bbb, b2, &r)); return mk_eq(st, l, r, o);
}
static int mk_imp(CoreState *st, uint32_t p, uint32_t q, uint32_t *o) { uint32_t pq; TRY(mk_and(st, p, q, &pq)); return mk_eq(st, pq, p, o); }
static int mk_forall(CoreState *st, uint32_t fid, uint32_t fty, uint32_t bd, uint32_t *o) {
    uint32_t ab, l, tr, r; TRY(term_rw(st, 2u, bd, fid, fty, &ab)); TRY(MK_AB(st, fty, ab, &l)); TRY(mk_true(st, &tr)); TRY(MK_AB(st, fty, tr, &r)); return mk_eq(st, l, r, o);
}
static int mk_exists(CoreState *st, uint32_t fid, uint32_t fty, uint32_t bd, uint32_t qid, uint32_t *o) {
    uint32_t q, i1, fa, i2; TRY(MK_FV(st, qid, st->ty_bool, &q)); TRY(mk_imp(st, bd, q, &i1)); TRY(mk_forall(st, fid, fty, i1, &fa)); TRY(mk_imp(st, fa, q, &i2)); return mk_forall(st, qid, st->ty_bool, i2, o);
}
int hol_insert_thm(CoreState *st, uint32_t concl, uint32_t axioms, Digest128 *d_out, uint32_t *idx_out) {
    Digest128 d; uint32_t hit, idx; TRY(canon_term_hash(st, concl, &d)); hit = hol_find_thm(st, &d);
    if (hit != NONE_IDX) { if (st->thms[hit].concl != concl) return ERR_HASH_COLLISION; idx = hit; }
    else {
        if (st->n_thms >= CAP_THMS) return ERR_LIMIT;
        idx = st->n_thms++; st->thms[idx].digest = d; st->thms[idx].concl = concl; st->thms[idx].axioms = axioms;
        HT_LINK(st->ht_th_h, st->ht_th_n, BKT(le_rd32(d.b), HT_THMS - 1u), idx);
    }
    if (d_out != NULL) *d_out = d;
    if (idx_out != NULL) *idx_out = idx;
    return OK;
}

int hol_exec_op(CoreState *st, uint8_t op, const uint8_t *buf, uint32_t len, uint32_t *pos) {
    StepThm res; uint32_t a = 0u, b = 0u, c = 0u, l = 0u, r = 0u, l2 = 0u, r2 = 0u, i;
    res.hyp_off = res.hyp_len = res.concl = res.axioms = 0u;
    if (op == 0u || op == 5u) {
        TRY(rd_u32(buf, len, pos, &a)); if (a >= st->n_pool_tm) return ERR_DECODE; else a = st->pool_tm[a];
        if (st->terms[a].bvar_depth != 0u) return ERR_RULE;
        if (op == 0u) TRY(mk_eq(st, a, a, &res.concl));
        else if (st->terms[a].ty != st->ty_bool) return ERR_TYPE; else if (st->n_hyps >= CAP_HYP_POOL) return ERR_LIMIT;
        else { res.hyp_off = st->n_hyps; res.hyp_len = 1u; st->hyp_pool[st->n_hyps++] = a; res.concl = a; }
    } else if (op == 1u || op == 2u || op == 6u || op == 7u) {
        uint32_t ex1 = NONE_IDX, ex2 = NONE_IDX; TRY(rd_u32(buf, len, pos, &a)); TRY(rd_u32(buf, len, pos, &b));
        if (a >= st->n_steps || b >= st->n_steps) return ERR_DECODE;
        if (op == 7u) { l = st->steps[a].concl; r = st->steps[b].concl; ex1 = r; ex2 = l; TRY(mk_eq(st, l, r, &res.concl)); }
        else if (op == 6u) { if (!split_eq(st, st->steps[a].concl, &l, &r) || st->steps[b].concl != l) return ERR_RULE; res.concl = r; }
        else if (!split_eq(st, st->steps[a].concl, &l, &r) || !split_eq(st, st->steps[b].concl, &l2, &r2)) return ERR_RULE;
        else if (op == 1u) { if (r != l2) return ERR_RULE; TRY(mk_eq(st, l, r2, &res.concl)); }
        else { uint32_t fx, gy; TRY(MK_AP(st, l, l2, &fx)); TRY(MK_AP(st, r, r2, &gy)); TRY(mk_eq(st, fx, gy, &res.concl)); }
        TRY(hyp_merge(st, st->steps[a].hyp_off, st->steps[a].hyp_len, ex1, st->steps[b].hyp_off, st->steps[b].hyp_len, ex2, &res.hyp_off, &res.hyp_len));
        res.axioms = st->steps[a].axioms | st->steps[b].axioms;
    } else if (op == 3u) {
        uint32_t al, ar, ll, rr; TRY(rd_u32(buf, len, pos, &a)); TRY(rd_u32(buf, len, pos, &b)); TRY(rd_u32(buf, len, pos, &c));
        if (b >= st->n_pool_ty || c >= st->n_steps) return ERR_DECODE; else b = st->pool_ty[b];
        if (!split_eq(st, st->steps[c].concl, &l, &r)) return ERR_RULE;
        for (i = 0u; i < st->steps[c].hyp_len; i++) { int f = tm_scan(st, st->hyp_pool[st->steps[c].hyp_off + i], 0, a, b); if (f < 0) return f; else if (f > 0) return ERR_RULE; }
        TRY(term_rw(st, 2u, l, a, b, &al)); TRY(MK_AB(st, b, al, &ll)); TRY(term_rw(st, 2u, r, a, b, &ar)); TRY(MK_AB(st, b, ar, &rr));
        TRY(mk_eq(st, ll, rr, &res.concl)); res.hyp_off = st->steps[c].hyp_off; res.hyp_len = st->steps[c].hyp_len; res.axioms = st->steps[c].axioms;
    } else if (op == 4u) {
        uint32_t lhs, rhs; TRY(rd_u32(buf, len, pos, &a)); TRY(rd_u32(buf, len, pos, &b));
        if (a >= st->n_pool_tm || b >= st->n_pool_tm) return ERR_DECODE; else { a = st->pool_tm[a]; b = st->pool_tm[b]; }
        if (st->terms[a].tag != TM_ABS || st->terms[a].bvar_depth != 0u || st->terms[b].bvar_depth != 0u) return ERR_RULE; else if (st->terms[b].ty != st->terms[a].a) return ERR_TYPE;
        TRY(MK_AP(st, a, b, &lhs)); TRY(term_rw(st, 3u, st->terms[a].b, b, 0u, &rhs)); TRY(mk_eq(st, lhs, rhs, &res.concl));
    } else if (op == 8u || op == 9u) {
        uint32_t n, s, start, out_n = 0u, mode = (op == 8u) ? 0u : 1u; TRY(rd_u32(buf, len, pos, &n)); if (n > MAX_SUBST_LEN) return ERR_LIMIT;
        if (op == 8u) {
            if (++st->tyvar_ep_cur == 0u) { memset(st->tyvar_ep, 0, sizeof(st->tyvar_ep)); st->tyvar_ep_cur = 1u; }
            for (i = 0u; i < n; i++) {
                uint16_t v; uint32_t tid; TRY(rd_u16(buf, len, pos, &v)); TRY(rd_u32(buf, len, pos, &tid));
                if (tid >= st->n_pool_ty) return ERR_DECODE; else if (st->tyvar_ep[v] == st->tyvar_ep_cur) return ERR_DUPLICATE;
                st->tyvar_ep[v] = st->tyvar_ep_cur; st->tyvar_val[v] = st->pool_ty[tid];
            }
        } else {
            if (++st->sub_ep_cur == 0u) { memset(st->sub_ht, 0, sizeof(st->sub_ht)); st->sub_ep_cur = 1u; }
            for (i = 0u; i < n; i++) {
                uint32_t fid, tid, rm, si; TRY(rd_u32(buf, len, pos, &fid)); TRY(rd_u32(buf, len, pos, &tid)); TRY(rd_u32(buf, len, pos, &rm));
                if (tid >= st->n_pool_ty || rm >= st->n_pool_tm) return ERR_DECODE; else { tid = st->pool_ty[tid]; rm = st->pool_tm[rm]; }
                if (st->terms[rm].bvar_depth != 0u) return ERR_RULE; else if (st->terms[rm].ty != tid) return ERR_TYPE;
                si = ((fid * 2654435761u) ^ (tid * 2246822519u)) & (SUB_HT_CAP - 1u);
                while (st->sub_ht[si].ep == st->sub_ep_cur) { if (st->sub_ht[si].id == fid && st->sub_ht[si].ty == tid) return ERR_DUPLICATE; si = (si + 1u) & (SUB_HT_CAP - 1u); }
                st->sub_ht[si].ep = st->sub_ep_cur; st->sub_ht[si].id = fid; st->sub_ht[si].ty = tid; st->sub_ht[si].repl = rm;
            }
        }
        TRY(rd_u32(buf, len, pos, &s)); if (s >= st->n_steps) return ERR_DECODE; else if (n == 0u) res = st->steps[s];
        else {
            uint32_t hl = st->steps[s].hyp_len; start = st->n_hyps; if (hl > CAP_HYP_POOL - start || hl > CAP_CONSTS) return ERR_LIMIT;
            for (i = 0u; i < hl; i++) { uint32_t nh; TRY(term_rw(st, mode, st->hyp_pool[st->steps[s].hyp_off + i], 0u, 0u, &nh)); st->dg_keys[i] = nh; }
            sort_u64(st->dg_keys, hl);
            for (i = 0u; i < hl; i++) if (out_n == 0u || (uint32_t)st->dg_keys[i] != st->hyp_pool[start + out_n - 1u]) st->hyp_pool[start + out_n++] = (uint32_t)st->dg_keys[i];
            st->n_hyps = start + out_n; TRY(term_rw(st, mode, st->steps[s].concl, 0u, 0u, &res.concl));
            res.hyp_off = start; res.hyp_len = out_n; res.axioms = st->steps[s].axioms;
        }
    } else if (op == 10u || op == 11u) {
        uint16_t ar; uint32_t tvs[MAX_TY_ARITY]; TRY(rd_u32(buf, len, pos, &a)); TRY(rd_u16(buf, len, pos, &ar));
        if (ar > MAX_TY_ARITY) return ERR_LIMIT;
        for (i = 0u; i < ar; i++) TRY(MK_TV(st, i, &tvs[i]));
        if (op == 10u) {
            uint32_t ci, lhs; TRY(rd_u32(buf, len, pos, &b));
            if (b >= st->n_pool_tm) return ERR_DECODE; else if (hol_find_const(st, a) != NONE_IDX) return ERR_DUPLICATE; else b = st->pool_tm[b];
            if (st->terms[b].bvar_depth != 0u || st->terms[b].has_fvar || st->terms[b].max_tyvar >= (int32_t)ar || st->types[st->terms[b].ty].max_tyvar >= (int32_t)ar) return ERR_RULE;
            TRY(add_const(st, a, ar, 1u, st->terms[b].ty, b, NONE_IDX, &ci)); TRY(MK_CN(st, ci, tvs, ar, &lhs));
            TRY(mk_eq(st, lhs, b, &res.concl)); TRY(hol_insert_thm(st, res.concl, 0u, NULL, NULL));
        } else {
            uint32_t ae, re, sw, P, R, rt, ti, ai, ri, tn, at, rty, ac, rc_t, bvt, bvr, t1, t2, t3, t4, ath, rth;
            TRY(rd_u32(buf, len, pos, &ae)); TRY(rd_u32(buf, len, pos, &re)); TRY(rd_u32(buf, len, pos, &sw));
            if (sw >= st->n_steps) return ERR_DECODE;
            else if (ae == re || hol_find_ctor(st, a) != NONE_IDX || hol_find_const(st, ae) != NONE_IDX || hol_find_const(st, re) != NONE_IDX) return ERR_DUPLICATE;
            else if (st->steps[sw].hyp_len != 0u || st->terms[st->steps[sw].concl].tag != TM_APP) return ERR_RULE;
            P = st->terms[st->steps[sw].concl].a;
            if (st->terms[P].bvar_depth != 0u || st->terms[P].has_fvar) return ERR_RULE;
            else if (!is_fun(st, st->terms[P].ty, &R, &rt) || rt != st->ty_bool) return ERR_TYPE;
            else if (st->terms[P].max_tyvar >= (int32_t)ar || st->types[R].max_tyvar >= (int32_t)ar) return ERR_RULE;
            TRY(add_ctor(st, a, ar, 1u, &ti)); TRY(hol_mk_ty(st, TY_APP, ti, tvs, ar, &tn)); TRY(mk_fun(st, R, tn, &at)); TRY(mk_fun(st, tn, R, &rty));
            TRY(add_const(st, ae, ar, 2u, at, NONE_IDX, ti, &ai)); TRY(add_const(st, re, ar, 3u, rty, NONE_IDX, ti, &ri));
            TRY(MK_CN(st, ai, tvs, ar, &ac)); TRY(MK_CN(st, ri, tvs, ar, &rc_t));
            TRY(MK_BV(st, 0u, tn, &bvt)); TRY(MK_AP(st, rc_t, bvt, &t1)); TRY(MK_AP(st, ac, t1, &t2)); TRY(MK_AB(st, tn, t2, &t3)); TRY(MK_AB(st, tn, bvt, &t4)); TRY(mk_eq(st, t3, t4, &ath));
            TRY(MK_BV(st, 0u, R, &bvr)); TRY(MK_AP(st, P, bvr, &t1)); TRY(MK_AB(st, R, t1, &t3)); TRY(MK_AP(st, ac, bvr, &t1)); TRY(MK_AP(st, rc_t, t1, &t2));
            TRY(mk_eq(st, t2, bvr, &t4)); TRY(MK_AB(st, R, t4, &t2)); TRY(mk_eq(st, t3, t2, &rth));
            res.axioms = st->steps[sw].axioms; st->ctors[ti].abs_idx = ai; st->ctors[ti].rep_idx = ri;
            TRY(hol_insert_thm(st, ath, res.axioms, NULL, &st->ctors[ti].abs_rep_thm)); TRY(hol_insert_thm(st, rth, res.axioms, NULL, &st->ctors[ti].rep_abs_thm)); res.concl = ath;
        }
    } else if (op == 12u) {
        uint8_t k; TRY(rd_u8(buf, len, pos, &k));
        if (k == 0u) {
            uint32_t t0, t1, ft, f, bv, fx, lhs; TRY(MK_TV(st, 0u, &t0)); TRY(MK_TV(st, 1u, &t1)); TRY(mk_fun(st, t0, t1, &ft));
            TRY(MK_FV(st, 0u, ft, &f)); TRY(MK_BV(st, 0u, t0, &bv)); TRY(MK_AP(st, f, bv, &fx)); TRY(MK_AB(st, t0, fx, &lhs)); TRY(mk_eq(st, lhs, f, &res.concl)); res.axioms = AX_ETA;
        } else if (k == 1u) {
            uint32_t t0, pb, p, x, px, ch, cp, pcp; TRY(MK_TV(st, 0u, &t0)); TRY(mk_fun(st, t0, st->ty_bool, &pb)); TRY(MK_FV(st, 0u, pb, &p)); TRY(MK_FV(st, 1u, t0, &x));
            TRY(MK_AP(st, p, x, &px)); TRY(MK_CN(st, CONST_CHOICE, &t0, 1u, &ch)); TRY(MK_AP(st, ch, p, &cp)); TRY(MK_AP(st, p, cp, &pcp)); TRY(mk_imp(st, px, pcp, &res.concl)); res.axioms = AX_CHOICE;
        } else if (k == 2u) {
            uint32_t ii, f, x, y, fx, fy, e1, e2, inj, ex, surj, bv, tr, fls, nsurj, both;
            TRY(mk_fun(st, st->ty_ind, st->ty_ind, &ii)); TRY(MK_FV(st, 0u, ii, &f)); TRY(MK_FV(st, 1u, st->ty_ind, &x)); TRY(MK_FV(st, 2u, st->ty_ind, &y));
            TRY(MK_AP(st, f, x, &fx)); TRY(MK_AP(st, f, y, &fy)); TRY(mk_eq(st, fx, fy, &e1)); TRY(mk_eq(st, x, y, &e2));
            TRY(mk_imp(st, e1, e2, &inj)); TRY(mk_forall(st, 2u, st->ty_ind, inj, &inj)); TRY(mk_forall(st, 1u, st->ty_ind, inj, &inj));
            TRY(mk_eq(st, fx, y, &e1)); TRY(mk_exists(st, 1u, st->ty_ind, e1, 10u, &ex)); TRY(mk_forall(st, 2u, st->ty_ind, ex, &surj));
            TRY(MK_BV(st, 0u, st->ty_bool, &bv)); TRY(mk_true(st, &tr)); TRY(MK_AB(st, st->ty_bool, bv, &e1)); TRY(MK_AB(st, st->ty_bool, tr, &e2));
            TRY(mk_eq(st, e1, e2, &fls)); TRY(mk_imp(st, surj, fls, &nsurj)); TRY(mk_and(st, inj, nsurj, &both)); TRY(mk_exists(st, 0u, ii, both, 11u, &res.concl)); res.axioms = AX_INFINITY;
        } else return ERR_AXIOM;
    } else if (op == 13u) {
        Digest128 d; uint32_t hit; if (len - *pos < 128u) return ERR_DECODE;
        memcpy(d.b, buf + *pos, 128u); *pos += 128u; hit = hol_find_thm(st, &d); if (hit == NONE_IDX) return ERR_UNKNOWN;
        res.concl = st->thms[hit].concl; res.axioms = st->thms[hit].axioms;
    } else return ERR_DECODE;
    st->steps[st->n_steps++] = res; return OK;
}

static int visit_refs(CoreState *st, uint32_t is_tm, uint32_t root, int dg, uint32_t *nr, uint32_t *nct, uint32_t *ncn) {
    uint32_t sp = 1u; st->c_stk_k[0] = is_tm; st->c_stk_id[0] = root; st->c_stk_ch[0] = 0u;
    while (sp > 0u) {
        uint32_t top = sp - 1u, k = st->c_stk_k[top], id = st->c_stk_id[top], ch = st->c_stk_ch[top], off = 0u, cnt = 0u;
        if (k == 0u) {
            const TypeNode *nd = &st->types[id];
            if (ch == 0u) {
                if (st->vis_ty[id] == st->vis_ep) { sp--; continue; } else st->vis_ty[id] = st->vis_ep;
                if (nd->tag == TY_APP && nd->a > TY_IND && st->vis_ct[nd->a] != st->vis_ep) {
                    st->vis_ct[nd->a] = st->vis_ep;
                    if (dg) { if (*nr >= MAX_DEFGRAPH) return ERR_LIMIT; st->dg_keys[(*nr)++] = PACK_DG(2u, st->ctors[nd->a].ext_id, nd->a); } else st->sig_ct[(*nct)++] = nd->a;
                }
            }
            if (nd->tag == TY_APP) { off = nd->off; cnt = nd->n; }
        } else {
            const TermNode *nd = &st->terms[id];
            if (ch == 0u) {
                if (st->vis_tm[id] == st->vis_ep) { sp--; continue; } else st->vis_tm[id] = st->vis_ep;
                if (nd->tag == TM_BVAR || nd->tag == TM_FVAR) { st->c_stk_k[top] = 0u; st->c_stk_id[top] = nd->b; continue; }
                if (nd->tag == TM_CONST && nd->a > CONST_CHOICE && st->vis_cn[nd->a] != st->vis_ep) {
                    st->vis_cn[nd->a] = st->vis_ep;
                    if (dg) { if (*nr >= MAX_DEFGRAPH) return ERR_LIMIT; st->dg_keys[(*nr)++] = PACK_DG(1u, st->consts[nd->a].ext_id, nd->a); } else st->sig_cn[(*ncn)++] = nd->a;
                }
            }
            if (nd->tag == TM_CONST) { off = nd->b; cnt = nd->n; }
            else if (ch == 0u) { if (sp >= MAX_AST_DEPTH + 12u) return ERR_LIMIT; st->c_stk_ch[top] = 1u; st->c_stk_k[sp] = (nd->tag == TM_APP) ? 1u : 0u; st->c_stk_id[sp] = nd->a; st->c_stk_ch[sp++] = 0u; continue; }
            else { st->c_stk_k[top] = 1u; st->c_stk_id[top] = nd->b; st->c_stk_ch[top] = 0u; continue; }
        }
        if (ch < cnt) {
            uint32_t tgt = (ch + 1u == cnt) ? top : sp;
            if (tgt == sp) { if (sp >= MAX_AST_DEPTH + 12u) return ERR_LIMIT; st->c_stk_ch[top] = ch + 1u; sp++; }
            st->c_stk_k[tgt] = 0u; st->c_stk_id[tgt] = st->ty_args[off + ch]; st->c_stk_ch[tgt] = 0u;
        } else sp--;
    }
    return OK;
}
static void sort_sig_list(CoreState *st, uint32_t *arr, uint32_t n, int is_ct) {
    uint32_t i; for (i = 0u; i < n; i++) st->dg_keys[i] = PACK_DG(1u, is_ct ? st->ctors[arr[i]].ext_id : st->consts[arr[i]].ext_id, arr[i]);
    sort_u64(st->dg_keys, n); for (i = 0u; i < n; i++) arr[i] = (uint32_t)(st->dg_keys[i] & 0x1FFFFu);
}
int hol_collect_sig(CoreState *st, const uint32_t *ctx, uint32_t n_ctx, uint32_t claim, uint32_t *n_ct, uint32_t *n_cn) {
    uint32_t i, nc = 0u, nk = 0u, d = 0u; vis_reset(st);
    for (i = 0u; i < n_ctx; i++) TRY(visit_refs(st, 1u, ctx[i], 0, &d, &nc, &nk));
    TRY(visit_refs(st, 1u, claim, 0, &d, &nc, &nk));
    for (i = 0u; i < nk; i++) TRY(visit_refs(st, 0u, st->consts[st->sig_cn[i]].ty, 0, &d, &nc, &nk));
    sort_sig_list(st, st->sig_ct, nc, 1); sort_sig_list(st, st->sig_cn, nk, 0); *n_ct = nc; *n_cn = nk; return OK;
}
int core_c_defgraph(CoreState *st, Digest128 *out) { return core_c_root_digest(st, ANCHOR_EXTS, 4u, out); }
int core_c_root_digest(CoreState *st, const uint32_t *roots, uint32_t n, Digest128 *out) {
    uint32_t nr = 0u, q, i, d = 0u; uint8_t b8[16]; HashV2 hv; vis_reset(st);
    if (n == 0u || n > MAX_DEFGRAPH) return ERR_LIMIT;
    for (i = 0u; i < n; i++) {
        uint32_t ci = hol_find_const(st, roots[i]); if (ci == NONE_IDX || st->consts[ci].arity != 0u) return ERR_PIN;
        if (st->vis_cn[ci] != st->vis_ep) { st->vis_cn[ci] = st->vis_ep; st->dg_keys[nr++] = PACK_DG(1u, roots[i], ci); }
    }
    for (q = 0u; q < nr; q++) {
        uint32_t kind = (uint32_t)(st->dg_keys[q] >> 49u), idx = (uint32_t)(st->dg_keys[q] & 0x1FFFFu);
        if (kind == 1u) {
            const ConstEntry *ce = &st->consts[idx]; TRY(visit_refs(st, 0u, ce->ty, 1, &nr, &d, &d));
            if (ce->kind == 1u) TRY(visit_refs(st, 1u, ce->rhs, 1, &nr, &d, &d));
            else if (ce->owner != NONE_IDX && ce->owner > TY_IND && st->vis_ct[ce->owner] != st->vis_ep) {
                if (nr >= MAX_DEFGRAPH) return ERR_LIMIT; else { st->vis_ct[ce->owner] = st->vis_ep; st->dg_keys[nr++] = PACK_DG(2u, st->ctors[ce->owner].ext_id, ce->owner); }
            }
        } else TRY(visit_refs(st, 1u, st->thms[st->ctors[idx].rep_abs_thm].concl, 1, &nr, &d, &d));
    }
    sort_u64(st->dg_keys, nr); hv2_init(&hv, (const uint8_t *)"WRELA-V2-DEFGRAPH", 18u); le_wr32(b8, nr); hv2_update(&hv, b8, 4u);
    for (i = 0u; i < nr; i++) {
        uint32_t kind = (uint32_t)(st->dg_keys[i] >> 49u), idx = (uint32_t)(st->dg_keys[i] & 0x1FFFFu);
        if (kind == 1u) {
            const ConstEntry *ce = &st->consts[idx]; b8[0] = 0x01u; le_wr32(b8 + 1u, ce->ext_id); le_wr16(b8 + 5u, ce->arity); b8[7] = ce->kind;
            hv2_update(&hv, b8, 8u); TRY(canon_emit(st, 0u, ce->ty, &hv, NULL, 0u, NULL));
            if (ce->kind == 1u) TRY(canon_emit(st, 1u, ce->rhs, &hv, NULL, 0u, NULL)); else { le_wr32(b8, st->ctors[ce->owner].ext_id); hv2_update(&hv, b8, 4u); }
        } else {
            const CtorEntry *tc = &st->ctors[idx]; b8[0] = 0x02u; le_wr32(b8 + 1u, tc->ext_id); le_wr16(b8 + 5u, tc->arity);
            le_wr32(b8 + 7u, st->consts[tc->abs_idx].ext_id); le_wr32(b8 + 11u, st->consts[tc->rep_idx].ext_id);
            hv2_update(&hv, b8, 15u); TRY(canon_emit(st, 1u, st->thms[tc->rep_abs_thm].concl, &hv, NULL, 0u, NULL));
        }
    }
    hv2_final(&hv, out->b); return OK;
}

static int build_template(CoreState *st, const uint8_t *code, uint32_t ni, uint32_t *out) {
    uint32_t rc[25], tm[25], t_b, t_p, t_w, t_res, t_nat, t_w32, t_nib, d, r, i, len, fh, fp, fc, ff, a1, a2, a3, env, run, bd;
    for (i = 0u; i < 25u; i++) { rc[i] = hol_find_const(st, VOCAB_EXTS[i]); if (rc[i] == NONE_IDX || st->consts[rc[i]].arity != 0u) return ERR_PIN; TRY(MK_CN(st, rc[i], NULL, 0u, &tm[i])); }
    if (!is_fun(st, st->consts[rc[0]].ty, &t_b, &r) || r != st->ty_bool ||
        !is_fun(st, st->consts[rc[1]].ty, &t_p, &r) || !is_fun(st, r, &d, &r) || d != t_b || !is_fun(st, r, &t_w, &t_res) ||
        !is_fun(st, st->consts[rc[2]].ty, &d, &r) || d != t_b || !is_fun(st, r, &d, &r) || d != t_b || !is_fun(st, r, &d, &r) || d != t_b || r != t_b ||
        st->consts[rc[3]].ty != t_res || !is_fun(st, st->consts[rc[4]].ty, &d, &t_nat) || d != t_b || st->consts[rc[5]].ty != t_nat ||
        !is_fun(st, st->consts[rc[6]].ty, &t_w32, &r) || r != t_p || !is_fun(st, st->consts[rc[7]].ty, &d, &r) || d != t_p || !is_fun(st, r, &d, &r) || d != t_p || r != t_p) return ERR_PIN;
    t_nib = st->consts[rc[9]].ty; r = st->consts[rc[8]].ty;
    for (i = 0u; i < 8u; i++) if (!is_fun(st, r, &d, &r) || d != t_nib) return ERR_PIN;
    if (r != t_w32) return ERR_PIN;
    for (i = 0u; i < 16u; i++) if (st->consts[rc[9u + i]].ty != t_nib) return ERR_PIN;
    for (i = 0u; i < ni; i++) { uint32_t w = le_rd32(code + 4u * i), acc = tm[8], j; for (j = 0u; j < 8u; j++) TRY(MK_AP(st, acc, tm[9u + ((w >> (4u * j)) & 0xFu)], &acc)); TRY(MK_AP(st, tm[6], acc, &st->prog_lvl[i])); }
    for (len = ni; len > 1u; ) { uint32_t j = 0u, k = 0u; while (j + 1u < len) { TRY(mk_ap2(st, tm[7], st->prog_lvl[j], st->prog_lvl[j + 1u], &st->prog_lvl[k++])); j += 2u; } if (j < len) st->prog_lvl[k++] = st->prog_lvl[j]; len = k; }
    TRY(MK_FV(st, 0u, t_b, &fh)); TRY(MK_FV(st, 1u, t_b, &fp)); TRY(MK_FV(st, 2u, t_b, &fc)); TRY(MK_FV(st, 3u, t_w, &ff));
    TRY(MK_AP(st, tm[4], fh, &a1)); TRY(mk_eq(st, a1, tm[5], &a1)); TRY(mk_ap2(st, tm[2], fh, fp, &env)); TRY(MK_AP(st, env, fc, &env));
    TRY(mk_ap2(st, tm[1], st->prog_lvl[0], env, &run)); TRY(MK_AP(st, run, ff, &run)); TRY(mk_eq(st, run, tm[3], &a2));
    TRY(MK_AP(st, tm[0], fp, &a3)); TRY(mk_imp(st, a2, a3, &bd)); TRY(mk_imp(st, a1, bd, &bd));
    TRY(mk_forall(st, 3u, t_w, bd, &bd)); TRY(mk_forall(st, 2u, t_b, bd, &bd)); TRY(mk_forall(st, 1u, t_b, bd, &bd)); return mk_forall(st, 0u, t_b, bd, out);
}
static int reflect_run(CoreState *st, uint32_t ci, const Digest128 *u, uint32_t nu, uint32_t cl, const uint8_t *cert, uint32_t clen, uint64_t fuel) {
    uint32_t ctx[MAX_CHK_REFS], i, plen = 0u, elen; Digest128 ch;
    if (fuel > MAX_CHK_FUEL || nu > MAX_CHK_REFS) return ERR_LIMIT; else if (st->terms[cl].bvar_depth != 0u) return ERR_RULE; else if (st->terms[cl].ty != st->ty_bool) return ERR_TYPE;
    for (i = 0u; i < nu; i++) { uint32_t hi = hol_find_thm(st, &u[i]); if (hi == NONE_IDX) return ERR_UNKNOWN; ctx[i] = st->thms[hi].concl; }
    if (st->mem_hi > 0u) { memset(st->vm_mem, 0, st->mem_hi); st->mem_hi = 0u; }
    TRY(encode_pkg_mem(st, ctx, nu, cl, &plen)); if (clen > MAX_CHK_ENV - 136u - plen) return ERR_LIMIT;
    if (clen > 0u) memcpy(st->vm_mem + 136u + plen, cert, clen);
    TRY(canon_term_hash(st, cl, &ch)); memcpy(st->vm_mem, ch.b, 128u); le_wr32(st->vm_mem + 128u, plen); le_wr32(st->vm_mem + 132u, clen);
    elen = 136u + plen + clen; st->mem_hi = elen;
    vm_run(st->chk_code + st->checkers[ci].code_off, st->checkers[ci].n_instrs, st->vm_mem, elen, fuel, &st->mem_hi, &st->last_vm);
    return (st->last_vm.status == VM_ACCEPT) ? OK : ERR_REJECT;
}
int hol_admit_chk_body(CoreState *st, const Digest128 *ch, uint64_t fuel, const Digest128 *u, uint32_t nu, uint32_t cl, const uint8_t *cert, uint32_t clen, Digest128 *out) {
    uint32_t ci = find_chk(st, ch); if (ci == NONE_IDX) return ERR_UNKNOWN;
    TRY(reflect_run(st, ci, u, nu, cl, cert, clen, fuel)); return hol_insert_thm(st, cl, ALLOWED_AXIOMS, out, NULL);
}
int hol_reg_chk_body(CoreState *st, const uint8_t *code, uint32_t ni, const Digest128 *sthm, uint64_t wf,
                     const Digest128 *wu, uint32_t wnu, uint32_t wcl, const uint8_t *wc, uint32_t wclen, Digest128 *out) {
    HashV2 hv; Digest128 ch, dg; uint8_t lb[4]; uint32_t hit, si, s_exp, ci; int rc; const uint8_t *pin = PIN_REFLECT_DEFGRAPH;
    hv2_init(&hv, (const uint8_t *)"WRELA-V2-PROG", 14u); le_wr32(lb, ni); hv2_update(&hv, lb, 4u); hv2_update(&hv, code, 4u * ni); hv2_final(&hv, ch.b);
    hit = find_chk(st, &ch);
    if (hit != NONE_IDX && (st->checkers[hit].n_instrs != ni || memcmp(st->chk_code + st->checkers[hit].code_off, code, (size_t)ni * 4u) != 0)) return ERR_HASH_COLLISION;
    si = hol_find_thm(st, sthm); if (si == NONE_IDX) return ERR_UNKNOWN; else TRY(core_c_defgraph(st, &dg));
#ifdef WRELA_TEST_CUSTOM_PIN
    if (g_test_pin_set) pin = g_test_pin;
#endif
    if (memcmp(dg.b, pin, 128u) != 0) return ERR_PIN;
    TRY(build_template(st, code, ni, &s_exp)); if (st->thms[si].concl != s_exp) return ERR_SHAPE;
    if (hit == NONE_IDX) {
        if (st->n_checkers >= CAP_CHECKERS || 4u * ni > CAP_CHK_CODE_BYTES - st->n_chk_code) return ERR_LIMIT;
        ci = st->n_checkers++; st->checkers[ci].hash = ch; st->checkers[ci].code_off = st->n_chk_code; st->checkers[ci].n_instrs = ni; st->checkers[ci].sound_thm = si;
        memcpy(st->chk_code + st->n_chk_code, code, (size_t)ni * 4u); st->n_chk_code += 4u * ni; HT_LINK(st->ht_ck_h, st->ht_ck_n, BKT(le_rd32(ch.b), HT_CHKS - 1u), ci);
    } else ci = hit;
    rc = reflect_run(st, ci, wu, wnu, wcl, wc, wclen, wf); if (rc == ERR_REJECT) return ERR_VACUOUS; else if (rc != OK) return rc;
    *out = ch; return OK;
}
void core_c_new(CoreState *st) {
    uint32_t idx, tv0, tvb, eq_ty, ch_ty;
    if (st->initialized == 0x57524C32u) { TxMark z; memset(&z, 0, sizeof(z)); hol_rollback(st, &z); if (st->mem_hi > 0u) { memset(st->vm_mem, 0, st->mem_hi); st->mem_hi = 0u; } }
    else st->n_types = st->n_ty_args = st->n_terms = st->n_ctors = st->n_consts = st->n_thms = st->n_checkers = st->n_chk_code = st->mem_hi = 0u;
    st->n_entries = 0u; memset(&st->tip, 0, sizeof(st->tip)); memset(&st->last_vm, 0, sizeof(st->last_vm)); st->initialized = 0x57524C32u;
    (void)add_ctor(st, TY_BOOL, 0u, 0u, &idx); (void)add_ctor(st, TY_FUN, 2u, 0u, &idx); (void)add_ctor(st, TY_IND, 0u, 0u, &idx);
    (void)hol_mk_ty(st, TY_APP, TY_BOOL, NULL, 0u, &st->ty_bool); (void)hol_mk_ty(st, TY_APP, TY_IND, NULL, 0u, &st->ty_ind);
    (void)MK_TV(st, 0u, &tv0); (void)mk_fun(st, tv0, st->ty_bool, &tvb); (void)mk_fun(st, tv0, tvb, &eq_ty); (void)mk_fun(st, tvb, tv0, &ch_ty);
    (void)add_const(st, CONST_EQ, 1u, 0u, eq_ty, NONE_IDX, NONE_IDX, &idx); (void)add_const(st, CONST_CHOICE, 1u, 0u, ch_ty, NONE_IDX, NONE_IDX, &idx);
}
int core_c_has_thm(const CoreState *st, const Digest128 *d) { return (hol_find_thm(st, d) != NONE_IDX) ? 1 : 0; }
void core_c_tip(const CoreState *st, Digest128 *tip, uint64_t *n_entries) { if (tip != NULL) *tip = st->tip; if (n_entries != NULL) *n_entries = st->n_entries; }
const VmOut *core_c_last_vm(const CoreState *st) { return &st->last_vm; }
