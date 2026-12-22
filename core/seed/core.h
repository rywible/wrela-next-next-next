#ifndef WRELA_SEED_CORE_H
#define WRELA_SEED_CORE_H
#include "hash.h"
#define NONE_IDX     0xFFFFFFFFu
#define MAX_CHK_FUEL 0x100000000ULL
#define TRY(e)       do { int _rc = (e); if (_rc != OK) return _rc; } while (0)
enum {
    CAP_TYPES = 1 << 20, CAP_TY_ARGS = 1 << 21, CAP_TERMS = 1 << 22, CAP_CTORS = 1 << 14, CAP_CONSTS = 1 << 17,
    CAP_THMS = 1 << 18, CAP_CHECKERS = 4096, CAP_CHK_CODE_BYTES = 1 << 24, CAP_STEPS = 1 << 18, CAP_HYP_POOL = 1 << 20,
    CAP_POOL_TY = 1 << 22, CAP_POOL_TM = 1 << 21, CAP_MEMO = 1 << 19, SUB_HT_CAP = 16384,
    HT_TYPES = 1 << 20, HT_TERMS = 1 << 22, HT_CTORS = 1 << 14, HT_CONSTS = 1 << 17, HT_THMS = 1 << 18, HT_CHKS = 1 << 12,
    MAX_AST_DEPTH = 1024, MAX_TC_STEPS = 262144, MAX_TY_ARITY = 64, MAX_SUBST_LEN = 4096, MAX_CANON_BYTES = 4194304,
    MAX_HOLB_BYTES = 16777216, MAX_RECORDS = 4194304, MAX_PROOF_OPS = 262144, MAX_CHK_INSTRS = 65536, MAX_CHK_REFS = 256,
    MAX_DEFGRAPH = 65536, VM_MEM_BYTES = 8388608, MAX_CHK_ENV = 4194304,
    TY_BOOL = 0, TY_FUN = 1, TY_IND = 2, CONST_EQ = 0, CONST_CHOICE = 1, TY_VAR = 0x00, TY_APP = 0x01,
    TM_BVAR = 0x10, TM_FVAR = 0x11, TM_CONST = 0x12, TM_APP = 0x13, TM_ABS = 0x14,
    AX_ETA = 1, AX_CHOICE = 2, AX_INFINITY = 4, ALLOWED_AXIOMS = 7,
    VM_REJECT = 0, VM_ACCEPT = 1, VM_FALLBACK = 2, VM_TRAP = 3, VM_OOF = 4,
    TRAP_NONE = 0, TRAP_PC = 1, TRAP_BAD_OP = 2, TRAP_BAD_FIELD = 3, TRAP_MEM_OOB = 4, TRAP_RO_WRITE = 5, TRAP_DIV_ZERO = 6
};
enum {
    OK = 0, ERR_DECODE = -1, ERR_LIMIT = -2, ERR_UNKNOWN = -3, ERR_DUPLICATE = -4, ERR_TYPE = -5, ERR_RULE = -6,
    ERR_AXIOM = -7, ERR_HASH_COLLISION = -8, ERR_PIN = -9, ERR_SHAPE = -10, ERR_VACUOUS = -11, ERR_REJECT = -12, ERR_LEDGER = -13
};
typedef struct { uint8_t tag, pad; uint16_t depth; uint32_t a, off, n; int32_t max_tyvar; } TypeNode;
typedef struct { uint8_t tag, has_fvar; uint16_t depth; uint32_t a, b, n, ty, bvar_depth; int32_t max_tyvar; } TermNode;
typedef struct { uint32_t ext_id; uint16_t arity; uint8_t kind, pad; uint32_t abs_idx, rep_idx, rep_abs_thm, abs_rep_thm; } CtorEntry;
typedef struct { uint32_t ext_id; uint16_t arity; uint8_t kind, pad; uint32_t ty, rhs, owner; } ConstEntry;
typedef struct { Digest128 digest; uint32_t concl, axioms; } ThmEntry;
typedef struct { uint32_t hyp_off, hyp_len, concl, axioms; } StepThm;
typedef struct { Digest128 hash; uint32_t code_off, n_instrs, sound_thm; } CheckerEntry;
typedef struct { uint32_t status, trap, pc, pad; uint64_t fuel_used; } VmOut;
typedef struct { uint32_t ep, ka, kb, val; } MemoEnt;
typedef struct { uint32_t ep; MemoEnt t[CAP_MEMO]; } MemoTab;
typedef struct { uint32_t id, lvl, base; uint16_t ch, entered; } Frame;
typedef struct { uint32_t ep, id, ty, repl; } SubEnt;
typedef struct { uint32_t n_types, n_ty_args, n_terms, n_ctors, n_consts, n_thms, n_checkers, n_chk_code; } TxMark;
typedef char sa_ty_sz[(sizeof(TypeNode) == 20u) ? 1 : -1];
typedef char sa_tm_sz[(sizeof(TermNode) == 28u) ? 1 : -1];
typedef struct {
    uint32_t initialized, ty_bool, ty_ind, mem_hi, vis_ep, tyvar_ep_cur, sub_ep_cur;
    uint32_t n_types, n_ty_args, n_terms, n_ctors, n_consts, n_thms, n_checkers, n_chk_code, n_steps, n_hyps, n_pool_ty, n_pool_tm;
    uint64_t n_entries; Digest128 tip, used_scratch[MAX_CHK_REFS]; VmOut last_vm;
    TypeNode types[CAP_TYPES]; uint32_t ty_args[CAP_TY_ARGS]; TermNode terms[CAP_TERMS];
    CtorEntry ctors[CAP_CTORS]; ConstEntry consts[CAP_CONSTS]; ThmEntry thms[CAP_THMS];
    CheckerEntry checkers[CAP_CHECKERS]; uint8_t chk_code[CAP_CHK_CODE_BYTES];
    uint32_t ht_ty_h[HT_TYPES], ht_ty_n[CAP_TYPES], ht_tm_h[HT_TERMS], ht_tm_n[CAP_TERMS];
    uint32_t ht_ct_h[HT_CTORS], ht_ct_n[CAP_CTORS], ht_cn_h[HT_CONSTS], ht_cn_n[CAP_CONSTS];
    uint32_t ht_th_h[HT_THMS], ht_th_n[CAP_THMS], ht_ck_h[HT_CHKS], ht_ck_n[CAP_CHECKERS];
    StepThm steps[CAP_STEPS]; uint32_t hyp_pool[CAP_HYP_POOL], pool_ty[CAP_POOL_TY], pool_tm[CAP_POOL_TM];
    uint8_t vm_mem[VM_MEM_BYTES]; MemoTab tm_memo, ty_memo, bw_memo;
    Frame tm_stk[MAX_AST_DEPTH + 16], ty_stk[MAX_AST_DEPTH + 16];
    uint32_t bw_n[2 * MAX_AST_DEPTH + 16], bw_l[2 * MAX_AST_DEPTH + 16];
    uint32_t val_stk[MAX_TY_ARITY * MAX_AST_DEPTH + 64], ty_val_stk[MAX_TY_ARITY * MAX_AST_DEPTH + 64];
    uint32_t vis_ty[CAP_TYPES], vis_tm[CAP_TERMS], vis_ct[CAP_CTORS], vis_cn[CAP_CONSTS], tyvar_ep[65536], tyvar_val[65536];
    SubEnt sub_ht[SUB_HT_CAP]; uint64_t dg_keys[CAP_CONSTS];
    uint32_t sig_ct[CAP_CTORS], sig_cn[CAP_CONSTS], prog_lvl[MAX_CHK_INSTRS];
    uint32_t c_stk_k[MAX_AST_DEPTH + 16], c_stk_id[MAX_AST_DEPTH + 16], c_stk_ch[MAX_AST_DEPTH + 16];
} CoreState;

void core_c_new(CoreState *st);
int  core_c_admit(CoreState *st, uint32_t kind, const uint8_t *blob, uint32_t len, Digest128 *thm_out, uint8_t rec_out[272]);
int  core_c_register_checker(CoreState *st, const uint8_t *blob, uint32_t len, Digest128 *chk_out, uint8_t rec_out[272]);
int  core_c_replay(CoreState *st, const uint8_t rec[272], const uint8_t *blob, uint32_t len);
int  core_c_has_thm(const CoreState *st, const Digest128 *d);
int  core_c_thm_canon(CoreState *st, const Digest128 *d, uint8_t *out, uint32_t cap, uint32_t *len, uint32_t *axioms);
void core_c_tip(const CoreState *st, Digest128 *tip, uint64_t *n_entries);
int  core_c_defgraph(CoreState *st, Digest128 *out);
int  core_c_root_digest(CoreState *st, const uint32_t *roots, uint32_t n, Digest128 *out);
const VmOut *core_c_last_vm(const CoreState *st);

uint16_t le_rd16(const uint8_t *p); uint32_t le_rd32(const uint8_t *p); uint64_t le_rd64(const uint8_t *p);
void le_wr16(uint8_t *p, uint16_t v); void le_wr32(uint8_t *p, uint32_t v); void le_wr64(uint8_t *p, uint64_t v);
uint32_t vm_run(const uint8_t *code, uint32_t ni, uint8_t *mem, uint32_t ro_end, uint64_t fuel, uint32_t *mem_hi, VmOut *out);
int rd_u8(const uint8_t *b, uint32_t l, uint32_t *p, uint8_t *o); int rd_u16(const uint8_t *b, uint32_t l, uint32_t *p, uint16_t *o);
int rd_u32(const uint8_t *b, uint32_t l, uint32_t *p, uint32_t *o); int rd_u64(const uint8_t *b, uint32_t l, uint32_t *p, uint64_t *o);
void hol_mark(const CoreState *st, TxMark *m); void hol_rollback(CoreState *st, const TxMark *m);
uint32_t hol_find_ctor(const CoreState *st, uint32_t e); uint32_t hol_find_const(const CoreState *st, uint32_t e); uint32_t hol_find_thm(const CoreState *st, const Digest128 *d);
int hol_mk_ty(CoreState *st, uint8_t tag, uint32_t a, const uint32_t *args, uint16_t n, uint32_t *out);
int hol_mk_tm(CoreState *st, uint8_t tag, uint32_t a, uint32_t b, const uint32_t *args, uint16_t n, uint32_t *out);
int hol_insert_thm(CoreState *st, uint32_t concl, uint32_t axioms, Digest128 *d_out, uint32_t *idx_out);
int hol_exec_op(CoreState *st, uint8_t op, const uint8_t *buf, uint32_t len, uint32_t *pos);
int hol_admit_chk_body(CoreState *st, const Digest128 *ch, uint64_t fuel, const Digest128 *u, uint32_t nu, uint32_t cl, const uint8_t *cert, uint32_t clen, Digest128 *out);
int hol_reg_chk_body(CoreState *st, const uint8_t *code, uint32_t ni, const Digest128 *sthm, uint64_t wf, const Digest128 *wu, uint32_t wnu, uint32_t wcl, const uint8_t *wc, uint32_t wclen, Digest128 *out);
int hol_collect_sig(CoreState *st, const uint32_t *ctx, uint32_t n_ctx, uint32_t claim, uint32_t *n_ct, uint32_t *n_cn);
int canon_emit(CoreState *st, uint32_t is_tm, uint32_t root, HashV2 *hv, uint8_t *dst, uint32_t cap, uint32_t *pos);
int canon_term_hash(CoreState *st, uint32_t tm, Digest128 *out);
int encode_pkg_mem(CoreState *st, const uint32_t *ctx, uint32_t n_ctx, uint32_t claim, uint32_t *clen_out);
#ifdef WRELA_TEST_CUSTOM_PIN
void core_test_set_pin(const uint8_t pin[128]);
#endif
#endif
