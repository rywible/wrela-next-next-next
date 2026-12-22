/*
 * Wrela native Wasmtime C-API calibration runner.
 *
 * Speaks the same manifest.json -> `CASE <effIters> | <ms,...> | <outs,...>`
 * protocol as the Node/V8 calibration harness in archive/policy/src/cost_model.rs,
 * executing both scalar (Seats, Prog2) and linear-memory (Store, Universe)
 * DetWasm modules in-process under Wasmtime/Cranelift in warm and cold_flush
 * modes with counterbalanced randomized interleaved A/B rounds.
 *
 * Build against an official Wasmtime C-API release tarball:
 *   cc -O3 -std=c11 -Wall -Wextra -I"$WT_DIR/include" \
 *     verification/calibration/wasmtime_calib_runner.c \
 *     -L"$WT_DIR/lib" -Wl,-rpath,"$WT_DIR/lib" -lwasmtime -lpthread -ldl -lm \
 *     -o wrela-wasmtime-runner
 */

#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <wasm.h>
#include <wasmtime.h>

static volatile uint8_t g_flush_sink = 0;

static void die(const char *msg) {
    fprintf(stderr, "wrela-wasmtime-runner: %s\n", msg);
    exit(1);
}

static void die_wasmtime(const char *ctx, wasmtime_error_t *err, wasm_trap_t *trap) {
    fprintf(stderr, "wrela-wasmtime-runner: %s\n", ctx);
    if (err != NULL) {
        wasm_byte_vec_t msg;
        wasmtime_error_message(err, &msg);
        fprintf(stderr, "  wasmtime error: %.*s\n", (int)msg.size, msg.data);
        wasm_byte_vec_delete(&msg);
        wasmtime_error_delete(err);
    }
    if (trap != NULL) {
        wasm_byte_vec_t msg;
        wasm_trap_message(trap, &msg);
        fprintf(stderr, "  wasm trap: %.*s\n", (int)msg.size, msg.data);
        wasm_byte_vec_delete(&msg);
        wasm_trap_delete(trap);
    }
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n > 0 ? n : 1);
    if (!p) die("out of memory");
    return p;
}

static void *xcalloc(size_t count, size_t size) {
    void *p = calloc(count > 0 ? count : 1, size > 0 ? size : 1);
    if (!p) die("out of memory");
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n > 0 ? n : 1);
    if (!p) die("out of memory");
    return p;
}

static uint8_t *read_entire_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "wrela-wasmtime-runner: failed to open %s\n", path);
        exit(1);
    }
    if (fseek(f, 0, SEEK_END) != 0) die("fseek failed");
    long sz = ftell(f);
    if (sz < 0) die("ftell failed");
    if (fseek(f, 0, SEEK_SET) != 0) die("fseek rewind failed");
    size_t len = (size_t)sz;
    uint8_t *buf = (uint8_t *)xmalloc(len + 1);
    if (len > 0 && fread(buf, 1, len, f) != len) {
        fclose(f);
        die("short read");
    }
    buf[len] = '\0';
    fclose(f);
    *out_len = len;
    return buf;
}

/* ---------- Minimal strict JSON parser for manifest.json ---------- */

typedef struct {
    const char *src;
    size_t len;
    size_t pos;
} JsonCursor;

static void json_skip_ws(JsonCursor *c) {
    while (c->pos < c->len) {
        unsigned char ch = (unsigned char)c->src[c->pos];
        if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r') {
            c->pos++;
        } else {
            break;
        }
    }
}

static char json_peek(JsonCursor *c) {
    json_skip_ws(c);
    return c->pos < c->len ? c->src[c->pos] : '\0';
}

static void json_expect(JsonCursor *c, char expected) {
    json_skip_ws(c);
    if (c->pos >= c->len || c->src[c->pos] != expected) {
        fprintf(stderr, "wrela-wasmtime-runner: JSON parse error at byte %zu (expected '%c')\n",
                c->pos, expected);
        exit(1);
    }
    c->pos++;
}

static char *json_parse_string(JsonCursor *c) {
    json_expect(c, '"');
    size_t cap = 64;
    size_t len = 0;
    char *out = (char *)xmalloc(cap);
    while (c->pos < c->len) {
        char ch = c->src[c->pos++];
        if (ch == '"') {
            out[len] = '\0';
            return out;
        }
        if (ch == '\\') {
            if (c->pos >= c->len) die("unterminated JSON escape");
            char esc = c->src[c->pos++];
            switch (esc) {
                case '"': ch = '"'; break;
                case '\\': ch = '\\'; break;
                case '/': ch = '/'; break;
                case 'b': ch = '\b'; break;
                case 'f': ch = '\f'; break;
                case 'n': ch = '\n'; break;
                case 'r': ch = '\r'; break;
                case 't': ch = '\t'; break;
                case 'u': {
                    if (c->pos + 4 > c->len) die("truncated \\u escape");
                    unsigned int code = 0;
                    for (int k = 0; k < 4; k++) {
                        char h = c->src[c->pos++];
                        code <<= 4;
                        if (h >= '0' && h <= '9') code |= (unsigned int)(h - '0');
                        else if (h >= 'a' && h <= 'f') code |= (unsigned int)(h - 'a' + 10);
                        else if (h >= 'A' && h <= 'F') code |= (unsigned int)(h - 'A' + 10);
                        else die("invalid hex in \\u escape");
                    }
                    ch = (code < 0x80) ? (char)code : '?';
                    break;
                }
                default:
                    die("unsupported JSON escape");
            }
        }
        if (len + 2 > cap) {
            cap *= 2;
            out = (char *)xrealloc(out, cap);
        }
        out[len++] = ch;
    }
    die("unterminated JSON string");
    return NULL;
}

static uint64_t json_parse_u64(JsonCursor *c) {
    json_skip_ws(c);
    if (c->pos >= c->len || !isdigit((unsigned char)c->src[c->pos])) {
        die("expected unsigned integer in JSON");
    }
    uint64_t val = 0;
    while (c->pos < c->len && isdigit((unsigned char)c->src[c->pos])) {
        val = val * 10u + (uint64_t)(c->src[c->pos] - '0');
        c->pos++;
    }
    return val;
}

static bool json_parse_bool(JsonCursor *c) {
    json_skip_ws(c);
    if (c->pos + 4 <= c->len && memcmp(c->src + c->pos, "true", 4) == 0) {
        c->pos += 4;
        return true;
    }
    if (c->pos + 5 <= c->len && memcmp(c->src + c->pos, "false", 5) == 0) {
        c->pos += 5;
        return false;
    }
    die("expected boolean in JSON");
    return false;
}

static void json_skip_value(JsonCursor *c);

static void json_skip_array(JsonCursor *c) {
    json_expect(c, '[');
    if (json_peek(c) == ']') {
        c->pos++;
        return;
    }
    for (;;) {
        json_skip_value(c);
        char next = json_peek(c);
        if (next == ',') {
            c->pos++;
        } else if (next == ']') {
            c->pos++;
            return;
        } else {
            die("expected ',' or ']' while skipping JSON array");
        }
    }
}

static void json_skip_object(JsonCursor *c) {
    json_expect(c, '{');
    if (json_peek(c) == '}') {
        c->pos++;
        return;
    }
    for (;;) {
        char *k = json_parse_string(c);
        free(k);
        json_expect(c, ':');
        json_skip_value(c);
        char next = json_peek(c);
        if (next == ',') {
            c->pos++;
        } else if (next == '}') {
            c->pos++;
            return;
        } else {
            die("expected ',' or '}' while skipping JSON object");
        }
    }
}

static void json_skip_value(JsonCursor *c) {
    char ch = json_peek(c);
    if (ch == '"') {
        char *s = json_parse_string(c);
        free(s);
    } else if (ch == '{') {
        json_skip_object(c);
    } else if (ch == '[') {
        json_skip_array(c);
    } else if (ch == 't' && c->pos + 4 <= c->len && memcmp(c->src + c->pos, "true", 4) == 0) {
        c->pos += 4;
    } else if (ch == 'f' && c->pos + 5 <= c->len && memcmp(c->src + c->pos, "false", 5) == 0) {
        c->pos += 5;
    } else if (ch == 'n' && c->pos + 4 <= c->len && memcmp(c->src + c->pos, "null", 4) == 0) {
        c->pos += 4;
    } else if (ch == '-' || isdigit((unsigned char)ch)) {
        if (ch == '-') c->pos++;
        while (c->pos < c->len && (isdigit((unsigned char)c->src[c->pos]) ||
               c->src[c->pos] == '.' || c->src[c->pos] == 'e' ||
               c->src[c->pos] == 'E' || c->src[c->pos] == '+' ||
               c->src[c->pos] == '-')) {
            c->pos++;
        }
    } else {
        die("unexpected JSON value");
    }
}

/* ---------- Manifest and runtime case structures ---------- */

typedef enum {
    BATCH_NONE = 0,
    BATCH_SCALAR = 1,
    BATCH_MEM = 2
} BatchKind;

typedef struct {
    uint8_t *bytes;
    size_t len;
    int32_t arg_i32;
} InputBuf;

typedef struct {
    char *wasm_path;
    char *export_name;
    uint32_t arity;
    bool has_memory;
    bool has_needs_mem_reset;
    bool needs_mem_reset;
    size_t dirty_lo;
    size_t dirty_len;
    size_t iters;
    char **input_paths;
    size_t n_inputs;

    char *batch_wasm_path;
    char *batch_export_name;
    BatchKind batch_kind;
    size_t batch_count;

    /* Prepared runtime state (original module for parity + cold_flush memory cases) */
    wasmtime_store_t *store;
    wasmtime_context_t *ctx;
    wasmtime_instance_t instance;
    wasmtime_func_t func;
    size_t n_results;
    bool has_mem_export;
    wasmtime_memory_t memory;
    uint8_t *init_mem;
    size_t init_mem_len;
    uint8_t *prepared_mem;
    InputBuf *inputs;

    /* Prepared runtime state (optional deterministic in-Wasm batch wrapper) */
    wasmtime_store_t *batch_store;
    wasmtime_context_t *batch_ctx;
    wasmtime_instance_t batch_instance;
    wasmtime_func_t batch_func;
    bool has_batch_func;
    bool has_batch_mem;
    wasmtime_memory_t batch_memory;

    size_t eff_iters;
    double *round_ms;
    uint32_t *outputs;
} CaseSpec;

typedef struct {
    size_t rounds;
    bool cold_mode;
    size_t cold_scratch_bytes;
    size_t cold_batches;
    uint32_t seed;
    CaseSpec *cases;
    size_t n_cases;
} Manifest;

static void parse_case_spec(JsonCursor *c, CaseSpec *out) {
    memset(out, 0, sizeof(*out));
    out->iters = 1;
    out->batch_kind = BATCH_NONE;
    json_expect(c, '{');
    if (json_peek(c) == '}') {
        c->pos++;
        return;
    }
    for (;;) {
        char *key = json_parse_string(c);
        json_expect(c, ':');
        if (strcmp(key, "wasm") == 0) {
            free(out->wasm_path);
            out->wasm_path = json_parse_string(c);
        } else if (strcmp(key, "export") == 0) {
            free(out->export_name);
            out->export_name = json_parse_string(c);
        } else if (strcmp(key, "arity") == 0) {
            out->arity = (uint32_t)json_parse_u64(c);
        } else if (strcmp(key, "has_memory") == 0) {
            out->has_memory = json_parse_bool(c);
        } else if (strcmp(key, "needs_mem_reset") == 0) {
            out->has_needs_mem_reset = true;
            out->needs_mem_reset = json_parse_bool(c);
        } else if (strcmp(key, "dirty_lo") == 0) {
            out->dirty_lo = (size_t)json_parse_u64(c);
        } else if (strcmp(key, "dirty_len") == 0) {
            out->dirty_len = (size_t)json_parse_u64(c);
        } else if (strcmp(key, "batch_wasm") == 0) {
            free(out->batch_wasm_path);
            out->batch_wasm_path = json_parse_string(c);
        } else if (strcmp(key, "batch_export") == 0) {
            free(out->batch_export_name);
            out->batch_export_name = json_parse_string(c);
        } else if (strcmp(key, "batch_kind") == 0) {
            char *bk = json_parse_string(c);
            if (strcmp(bk, "scalar") == 0) out->batch_kind = BATCH_SCALAR;
            else if (strcmp(bk, "mem") == 0) out->batch_kind = BATCH_MEM;
            else out->batch_kind = BATCH_NONE;
            free(bk);
        } else if (strcmp(key, "batch_count") == 0) {
            out->batch_count = (size_t)json_parse_u64(c);
        } else if (strcmp(key, "iters") == 0) {
            out->iters = (size_t)json_parse_u64(c);
            if (out->iters == 0) out->iters = 1;
        } else if (strcmp(key, "inputs") == 0) {
            json_expect(c, '[');
            size_t cap = 8;
            out->input_paths = (char **)xmalloc(cap * sizeof(char *));
            out->n_inputs = 0;
            if (json_peek(c) != ']') {
                for (;;) {
                    if (out->n_inputs == cap) {
                        cap *= 2;
                        out->input_paths = (char **)xrealloc(out->input_paths, cap * sizeof(char *));
                    }
                    out->input_paths[out->n_inputs++] = json_parse_string(c);
                    char nxt = json_peek(c);
                    if (nxt == ',') {
                        c->pos++;
                    } else if (nxt == ']') {
                        break;
                    } else {
                        die("expected ',' or ']' in inputs array");
                    }
                }
            }
            json_expect(c, ']');
        } else {
            json_skip_value(c);
        }
        free(key);
        char nxt = json_peek(c);
        if (nxt == ',') {
            c->pos++;
        } else if (nxt == '}') {
            c->pos++;
            break;
        } else {
            die("expected ',' or '}' in case object");
        }
    }
    if (!out->has_needs_mem_reset) {
        out->needs_mem_reset = out->has_memory;
    }
    if (!out->wasm_path || !out->export_name) {
        die("case missing required 'wasm' or 'export' field");
    }
}

static void parse_manifest(const char *json_text, size_t json_len, Manifest *m) {
    memset(m, 0, sizeof(*m));
    m->rounds = 7;
    m->cold_mode = false;
    m->cold_scratch_bytes = 32u * 1024u * 1024u;
    m->cold_batches = 64;
    m->seed = 0x5752454du;

    JsonCursor c = { json_text, json_len, 0 };
    json_expect(&c, '{');
    if (json_peek(&c) != '}') {
        for (;;) {
            char *key = json_parse_string(&c);
            json_expect(&c, ':');
            if (strcmp(key, "rounds") == 0) {
                m->rounds = (size_t)json_parse_u64(&c);
                if (m->rounds == 0) m->rounds = 1;
            } else if (strcmp(key, "cache_mode") == 0) {
                char *mode = json_parse_string(&c);
                m->cold_mode = (strcmp(mode, "cold_flush") == 0 || strcmp(mode, "cold") == 0);
                free(mode);
            } else if (strcmp(key, "cold_scratch_bytes") == 0) {
                m->cold_scratch_bytes = (size_t)json_parse_u64(&c);
                if (m->cold_scratch_bytes == 0) m->cold_scratch_bytes = 32u * 1024u * 1024u;
            } else if (strcmp(key, "cold_batches_per_round") == 0) {
                m->cold_batches = (size_t)json_parse_u64(&c);
                if (m->cold_batches == 0) m->cold_batches = 64;
            } else if (strcmp(key, "seed") == 0) {
                m->seed = (uint32_t)json_parse_u64(&c);
                if (m->seed == 0) m->seed = 1u;
            } else if (strcmp(key, "cases") == 0) {
                json_expect(&c, '[');
                size_t cap = 8;
                m->cases = (CaseSpec *)xcalloc(cap, sizeof(CaseSpec));
                m->n_cases = 0;
                if (json_peek(&c) != ']') {
                    for (;;) {
                        if (m->n_cases == cap) {
                            cap *= 2;
                            m->cases = (CaseSpec *)xrealloc(m->cases, cap * sizeof(CaseSpec));
                        }
                        parse_case_spec(&c, &m->cases[m->n_cases++]);
                        char nxt = json_peek(&c);
                        if (nxt == ',') {
                            c.pos++;
                        } else if (nxt == ']') {
                            break;
                        } else {
                            die("expected ',' or ']' in cases array");
                        }
                    }
                }
                json_expect(&c, ']');
            } else {
                json_skip_value(&c);
            }
            free(key);
            char nxt = json_peek(&c);
            if (nxt == ',') {
                c.pos++;
            } else if (nxt == '}') {
                c.pos++;
                break;
            } else {
                die("expected ',' or '}' in root manifest");
            }
        }
    }
}

/* ---------- Timing, RNG, and cache flushing ---------- */

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        die("clock_gettime(CLOCK_MONOTONIC) failed");
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t xorshift32(uint32_t *state) {
    uint32_t x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    return x;
}

static uint8_t flush_l2_l3(const uint8_t *scratch, size_t scratch_len, uint8_t salt) {
    if (!scratch || scratch_len == 0) return 0;
    uint32_t a0 = salt;
    uint32_t a1 = (uint32_t)salt + 17u;
    uint32_t a2 = (uint32_t)salt + 31u;
    uint32_t a3 = (uint32_t)salt + 53u;
    size_t off = 0;
    for (; off + 255u < scratch_len; off += 256u) {
        a0 += scratch[off];
        a1 += scratch[off + 64u];
        a2 += scratch[off + 128u];
        a3 += scratch[off + 192u];
    }
    for (; off < scratch_len; off += 64u) {
        a0 += scratch[off];
    }
    uint8_t acc = (uint8_t)(a0 ^ a1 ^ a2 ^ a3);
    g_flush_sink ^= acc;
    return acc;
}

static int cmp_dbl_asc(const void *a, const void *b) {
    double x = *(const double *)a;
    double y = *(const double *)b;
    return (x > y) - (x < y);
}

static double cold_trimmed_mean(double *vals, size_t n) {
    if (n == 0) return 0.0;
    qsort(vals, n, sizeof(double), cmp_dbl_asc);
    size_t lo = (n * 15u) / 100u;
    size_t hi = (n * 50u) / 100u;
    if (hi <= lo) {
        lo = 0;
        hi = n;
    }
    double sum = 0.0;
    for (size_t i = lo; i < hi; i++) {
        sum += vals[i];
    }
    return sum / (double)(hi - lo);
}

static double interquartile_mean(double *vals, size_t n) {
    if (n == 0) return 0.0;
    qsort(vals, n, sizeof(double), cmp_dbl_asc);
    size_t lo = n / 4u;
    size_t hi = n - lo;
    if (hi <= lo) {
        lo = 0;
        hi = n;
    }
    double sum = 0.0;
    for (size_t i = lo; i < hi; i++) {
        sum += vals[i];
    }
    return sum / (double)(hi - lo);
}

/* Separate zero-memory noop module exporting noop0/noop1/noop2/noop4 (all returning i32)
 * used in cold_flush mode to pre-warm Wasmtime's shared runtime trampoline and clock_gettime
 * vDSO after the 32 MiB cache flush while keeping target JIT code and linear memory 100% cold. */
static const uint8_t k_noop_wasm[99] = {
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x18, 0x04, 0x60, 0x00, 0x01, 0x7f,
    0x60, 0x01, 0x7f, 0x01, 0x7f, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x60, 0x04, 0x7f, 0x7f,
    0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x05, 0x04, 0x00, 0x01, 0x02, 0x03, 0x07, 0x21, 0x04, 0x05,
    0x6e, 0x6f, 0x6f, 0x70, 0x30, 0x00, 0x00, 0x05, 0x6e, 0x6f, 0x6f, 0x70, 0x31, 0x00, 0x01,
    0x05, 0x6e, 0x6f, 0x6f, 0x70, 0x32, 0x00, 0x02, 0x05, 0x6e, 0x6f, 0x6f, 0x70, 0x34, 0x00,
    0x03, 0x0a, 0x15, 0x04, 0x04, 0x00, 0x41, 0x00, 0x0b, 0x04, 0x00, 0x20, 0x00, 0x0b, 0x04,
    0x00, 0x20, 0x00, 0x0b, 0x04, 0x00, 0x20, 0x00, 0x0b
};

typedef struct {
    wasmtime_store_t *store;
    wasmtime_context_t *ctx;
    wasmtime_instance_t instance;
    wasmtime_func_t fn0;
    wasmtime_func_t fn1;
    wasmtime_func_t fn2;
    wasmtime_func_t fn4;
    double timer_floor_ns;
    double floor0_ns;
    double floor1_ns;
    double floor2_ns;
    double floor4_ns;
} NoopHarness;

static uint32_t call_noop_arity(NoopHarness *nh, uint32_t arity, int32_t salt) {
    wasmtime_val_raw_t raw[4];
    size_t nvals = 1;
    wasmtime_func_t *fn = &nh->fn1;
    raw[0].i32 = salt;
    raw[1].i32 = 1;
    raw[2].i32 = 1;
    raw[3].i32 = salt;
    if (arity == 0) {
        fn = &nh->fn0;
        nvals = 1;
    } else if (arity == 2) {
        fn = &nh->fn2;
        nvals = 2;
    } else if (arity == 4) {
        fn = &nh->fn4;
        nvals = 4;
    }
    wasm_trap_t *trap = NULL;
    wasmtime_error_t *err = wasmtime_func_call_unchecked(nh->ctx, fn, raw, nvals, &trap);
    if (err != NULL || trap != NULL) {
        die_wasmtime("noop call failed", err, trap);
    }
    return (uint32_t)raw[0].i32;
}

static double measure_noop_floor_ns(NoopHarness *nh, uint32_t arity, bool call_wasm, uint32_t *sink) {
    enum { N_SAMPLES = 256 };
    double samples[N_SAMPLES];
    for (size_t i = 0; i < N_SAMPLES; i++) {
        uint64_t a = monotonic_ns();
        if (call_wasm) {
            *sink ^= call_noop_arity(nh, arity, (int32_t)i);
        }
        uint64_t b = monotonic_ns();
        samples[i] = (b >= a) ? (double)(b - a) : 0.0;
    }
    return interquartile_mean(samples, N_SAMPLES);
}

static void init_noop_harness(wasm_engine_t *engine, NoopHarness *nh, bool cold_mode, uint32_t *sink) {
    memset(nh, 0, sizeof(*nh));
    nh->timer_floor_ns = measure_noop_floor_ns(nh, 0, false, sink);
    if (!cold_mode) {
        return;
    }
    wasmtime_module_t *mod = NULL;
    wasmtime_error_t *err = wasmtime_module_new(engine, k_noop_wasm, sizeof(k_noop_wasm), &mod);
    if (err != NULL) die_wasmtime("noop module_new failed", err, NULL);
    nh->store = wasmtime_store_new(engine, NULL, NULL);
    if (!nh->store) die("noop store_new failed");
    nh->ctx = wasmtime_store_context(nh->store);
    wasm_trap_t *trap = NULL;
    err = wasmtime_instance_new(nh->ctx, mod, NULL, 0, &nh->instance, &trap);
    wasmtime_module_delete(mod);
    if (err != NULL || trap != NULL) die_wasmtime("noop instance_new failed", err, trap);

    wasmtime_extern_t ext;
    if (!wasmtime_instance_export_get(nh->ctx, &nh->instance, "noop0", 5, &ext) || ext.kind != WASMTIME_EXTERN_FUNC)
        die("missing noop0");
    nh->fn0 = ext.of.func;
    if (!wasmtime_instance_export_get(nh->ctx, &nh->instance, "noop1", 5, &ext) || ext.kind != WASMTIME_EXTERN_FUNC)
        die("missing noop1");
    nh->fn1 = ext.of.func;
    if (!wasmtime_instance_export_get(nh->ctx, &nh->instance, "noop2", 5, &ext) || ext.kind != WASMTIME_EXTERN_FUNC)
        die("missing noop2");
    nh->fn2 = ext.of.func;
    if (!wasmtime_instance_export_get(nh->ctx, &nh->instance, "noop4", 5, &ext) || ext.kind != WASMTIME_EXTERN_FUNC)
        die("missing noop4");
    nh->fn4 = ext.of.func;

    for (int i = 0; i < 1000; i++) {
        *sink ^= call_noop_arity(nh, 0, i);
        *sink ^= call_noop_arity(nh, 1, i);
        *sink ^= call_noop_arity(nh, 2, i);
        *sink ^= call_noop_arity(nh, 4, i);
    }
    nh->floor0_ns = measure_noop_floor_ns(nh, 0, true, sink);
    nh->floor1_ns = measure_noop_floor_ns(nh, 1, true, sink);
    nh->floor2_ns = measure_noop_floor_ns(nh, 2, true, sink);
    nh->floor4_ns = measure_noop_floor_ns(nh, 4, true, sink);
}

/* ---------- Wasmtime execution helpers ---------- */

static void prepare_case(wasm_engine_t *engine, CaseSpec *cs, const Manifest *m) {
    size_t wasm_len = 0;
    uint8_t *wasm_bytes = read_entire_file(cs->wasm_path, &wasm_len);

    wasmtime_module_t *module = NULL;
    wasmtime_error_t *err = wasmtime_module_new(engine, wasm_bytes, wasm_len, &module);
    free(wasm_bytes);
    if (err != NULL) die_wasmtime("wasmtime_module_new failed", err, NULL);

    cs->store = wasmtime_store_new(engine, NULL, NULL);
    if (!cs->store) die("wasmtime_store_new failed");
    cs->ctx = wasmtime_store_context(cs->store);

    wasm_trap_t *trap = NULL;
    err = wasmtime_instance_new(cs->ctx, module, NULL, 0, &cs->instance, &trap);
    wasmtime_module_delete(module);
    if (err != NULL || trap != NULL) die_wasmtime("wasmtime_instance_new failed", err, trap);

    wasmtime_extern_t ext;
    if (!wasmtime_instance_export_get(cs->ctx, &cs->instance,
                                      cs->export_name, strlen(cs->export_name), &ext) ||
        ext.kind != WASMTIME_EXTERN_FUNC) {
        fprintf(stderr, "wrela-wasmtime-runner: missing func export '%s' in %s\n",
                cs->export_name, cs->wasm_path);
        exit(1);
    }
    cs->func = ext.of.func;

    wasm_functype_t *ft = wasmtime_func_type(cs->ctx, &cs->func);
    cs->n_results = wasm_functype_results(ft)->size;
    wasm_functype_delete(ft);
    if (cs->n_results > 1) die("entry export returns more than 1 value");

    if (cs->has_memory) {
        wasmtime_extern_t mext;
        if (wasmtime_instance_export_get(cs->ctx, &cs->instance, "memory", 6, &mext) &&
            mext.kind == WASMTIME_EXTERN_MEMORY) {
            cs->has_mem_export = true;
            cs->memory = mext.of.memory;
            size_t msz = wasmtime_memory_data_size(cs->ctx, &cs->memory);
            uint8_t *mdata = wasmtime_memory_data(cs->ctx, &cs->memory);
            cs->init_mem_len = msz;
            if (msz > 0) {
                cs->init_mem = (uint8_t *)xmalloc(msz);
                memcpy(cs->init_mem, mdata, msz);
            }
        }
    }

    cs->inputs = (InputBuf *)xcalloc(cs->n_inputs, sizeof(InputBuf));
    for (size_t i = 0; i < cs->n_inputs; i++) {
        cs->inputs[i].bytes = read_entire_file(cs->input_paths[i], &cs->inputs[i].len);
        if (cs->inputs[i].len == 4) {
            const uint8_t *b = cs->inputs[i].bytes;
            uint32_t u = (uint32_t)b[0] | ((uint32_t)b[1] << 8) |
                         ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
            cs->inputs[i].arg_i32 = (int32_t)u;
        }
    }

    if (cs->has_memory && cs->has_mem_export && cs->n_inputs == 1 && cs->init_mem_len > 0) {
        cs->prepared_mem = (uint8_t *)xmalloc(cs->init_mem_len);
        memcpy(cs->prepared_mem, cs->init_mem, cs->init_mem_len);
        if (cs->inputs[0].len > cs->init_mem_len) {
            die("input exceeds linear memory size");
        }
        if (cs->inputs[0].len > 0) {
            memcpy(cs->prepared_mem, cs->inputs[0].bytes, cs->inputs[0].len);
        }
    }

    if (cs->batch_wasm_path && cs->batch_export_name && cs->batch_kind != BATCH_NONE) {
        size_t bw_len = 0;
        uint8_t *bw_bytes = read_entire_file(cs->batch_wasm_path, &bw_len);
        wasmtime_module_t *bmod = NULL;
        err = wasmtime_module_new(engine, bw_bytes, bw_len, &bmod);
        free(bw_bytes);
        if (err != NULL) die_wasmtime("batch wasmtime_module_new failed", err, NULL);

        cs->batch_store = wasmtime_store_new(engine, NULL, NULL);
        if (!cs->batch_store) die("batch wasmtime_store_new failed");
        cs->batch_ctx = wasmtime_store_context(cs->batch_store);
        wasm_trap_t *btrap = NULL;
        err = wasmtime_instance_new(cs->batch_ctx, bmod, NULL, 0, &cs->batch_instance, &btrap);
        wasmtime_module_delete(bmod);
        if (err != NULL || btrap != NULL) die_wasmtime("batch wasmtime_instance_new failed", err, btrap);

        wasmtime_extern_t bext;
        if (!wasmtime_instance_export_get(cs->batch_ctx, &cs->batch_instance,
                                          cs->batch_export_name, strlen(cs->batch_export_name), &bext) ||
            bext.kind != WASMTIME_EXTERN_FUNC) {
            die("missing batch export in batch wasm");
        }
        cs->batch_func = bext.of.func;
        cs->has_batch_func = true;

        wasmtime_extern_t bmext;
        if (wasmtime_instance_export_get(cs->batch_ctx, &cs->batch_instance, "memory", 6, &bmext) &&
            bmext.kind == WASMTIME_EXTERN_MEMORY) {
            cs->has_batch_mem = true;
            cs->batch_memory = bmext.of.memory;
            if (cs->batch_kind == BATCH_MEM && cs->prepared_mem != NULL) {
                uint8_t *bmdata = wasmtime_memory_data(cs->batch_ctx, &cs->batch_memory);
                size_t bmsz = wasmtime_memory_data_size(cs->batch_ctx, &cs->batch_memory);
                size_t clen = cs->init_mem_len <= bmsz ? cs->init_mem_len : bmsz;
                memcpy(bmdata, cs->prepared_mem, clen);
            }
        }
    }

    cs->eff_iters = m->cold_mode ? m->cold_batches : cs->iters;
    cs->round_ms = (double *)xcalloc(m->rounds, sizeof(double));
    cs->outputs = (uint32_t *)xcalloc(cs->n_inputs, sizeof(uint32_t));
}

static void restore_and_write_mem(CaseSpec *cs, const InputBuf *inp) {
    uint8_t *mdata = wasmtime_memory_data(cs->ctx, &cs->memory);
    size_t msz = wasmtime_memory_data_size(cs->ctx, &cs->memory);
    if (cs->init_mem_len > 0) {
        size_t copy_len = cs->init_mem_len <= msz ? cs->init_mem_len : msz;
        memcpy(mdata, cs->init_mem, copy_len);
    }
    if (msz > cs->init_mem_len) {
        memset(mdata + cs->init_mem_len, 0, msz - cs->init_mem_len);
    }
    if (inp->len > msz) {
        die("input exceeds linear memory size");
    }
    if (inp->len > 0) {
        memcpy(mdata, inp->bytes, inp->len);
    }
}

static void prep_single_mem_full(CaseSpec *cs) {
    if (!cs->has_memory || !cs->has_mem_export || !cs->prepared_mem) return;
    uint8_t *mdata = wasmtime_memory_data(cs->ctx, &cs->memory);
    size_t msz = wasmtime_memory_data_size(cs->ctx, &cs->memory);
    size_t copy_len = cs->init_mem_len <= msz ? cs->init_mem_len : msz;
    memcpy(mdata, cs->prepared_mem, copy_len);
    if (msz > copy_len) {
        memset(mdata + copy_len, 0, msz - copy_len);
    }
}

static void restore_single_mem_dirty(CaseSpec *cs) {
    if (!cs->has_memory || !cs->has_mem_export || !cs->needs_mem_reset) return;
    uint8_t *mdata = wasmtime_memory_data(cs->ctx, &cs->memory);
    size_t msz = wasmtime_memory_data_size(cs->ctx, &cs->memory);
    if (cs->prepared_mem && cs->dirty_len > 0 && cs->dirty_lo + cs->dirty_len <= msz &&
        cs->dirty_lo + cs->dirty_len <= cs->init_mem_len) {
        memcpy(mdata + cs->dirty_lo, cs->prepared_mem + cs->dirty_lo, cs->dirty_len);
    } else if (cs->prepared_mem) {
        prep_single_mem_full(cs);
    } else if (cs->n_inputs > 0) {
        restore_and_write_mem(cs, &cs->inputs[0]);
    }
}

static uint32_t invoke_single_mem_prepared(CaseSpec *cs, const InputBuf *inp) {
    wasmtime_val_raw_t raw[2];
    size_t nvals = 0;
    if (cs->arity == 0) {
        nvals = cs->n_results;
        raw[0].i32 = 0;
    } else if (cs->arity == 2) {
        raw[0].i32 = 0;
        raw[1].i32 = (int32_t)inp->len;
        nvals = 2;
    } else {
        raw[0].i32 = (int32_t)inp->len;
        nvals = 1;
    }

    wasm_trap_t *trap = NULL;
    wasmtime_error_t *err = wasmtime_func_call_unchecked(
        cs->ctx, &cs->func, nvals > 0 ? raw : NULL, nvals, &trap);
    if (err != NULL || trap != NULL) {
        die_wasmtime("wasmtime_func_call_unchecked failed (memory module)", err, trap);
    }
    return cs->n_results > 0 ? (uint32_t)raw[0].i32 : 0u;
}

static uint32_t invoke_scalar_batch(CaseSpec *cs, size_t reps) {
    wasmtime_val_raw_t raw[4];
    raw[0].i32 = 0;
    raw[1].i32 = (int32_t)cs->batch_count;
    raw[2].i32 = (int32_t)reps;
    raw[3].i32 = (int32_t)(cs->batch_count * 4u);
    wasm_trap_t *trap = NULL;
    wasmtime_error_t *err = wasmtime_func_call_unchecked(
        cs->batch_ctx, &cs->batch_func, raw, 4, &trap);
    if (err != NULL || trap != NULL) {
        die_wasmtime("wasmtime_func_call_unchecked failed (scalar batch)", err, trap);
    }
    return (uint32_t)raw[0].i32;
}

static uint32_t invoke_mem_batch(CaseSpec *cs, size_t reps) {
    wasmtime_val_raw_t raw[2];
    raw[0].i32 = (int32_t)cs->inputs[0].len;
    raw[1].i32 = (int32_t)reps;
    wasm_trap_t *trap = NULL;
    wasmtime_error_t *err = wasmtime_func_call_unchecked(
        cs->batch_ctx, &cs->batch_func, raw, 2, &trap);
    if (err != NULL || trap != NULL) {
        die_wasmtime("wasmtime_func_call_unchecked failed (mem batch)", err, trap);
    }
    return (uint32_t)raw[0].i32;
}

static uint32_t run_case_once(CaseSpec *cs, bool collect_outputs) {
    uint32_t acc = 0;
    for (size_t i = 0; i < cs->n_inputs; i++) {
        const InputBuf *inp = &cs->inputs[i];
        uint32_t res_u32 = 0;
        if (cs->has_memory && cs->has_mem_export) {
            restore_and_write_mem(cs, inp);
            res_u32 = invoke_single_mem_prepared(cs, inp);
        } else {
            wasmtime_val_raw_t raw[1];
            size_t nvals = cs->n_results;
            raw[0].i32 = 0;
            if (inp->len == 4) {
                raw[0].i32 = inp->arg_i32;
                nvals = 1;
            }
            wasm_trap_t *trap = NULL;
            wasmtime_error_t *err = wasmtime_func_call_unchecked(
                cs->ctx, &cs->func, nvals > 0 ? raw : NULL, nvals, &trap);
            if (err != NULL || trap != NULL) {
                die_wasmtime("wasmtime_func_call_unchecked failed (scalar module)", err, trap);
            }
            res_u32 = cs->n_results > 0 ? (uint32_t)raw[0].i32 : 0u;
        }
        if (collect_outputs) {
            cs->outputs[i] = res_u32;
        }
        acc ^= res_u32;
    }
    return acc;
}

static uint32_t noop_arity_for_case(const CaseSpec *cs) {
    if (cs->has_batch_func && cs->batch_kind == BATCH_SCALAR) {
        return 4u;
    }
    if (cs->arity == 0u) return 0u;
    if (cs->arity == 2u) return 2u;
    return 1u;
}

static void prewarm_noop_for_case(NoopHarness *nh, uint32_t arity, int32_t salt, uint32_t *sink) {
    *sink ^= call_noop_arity(nh, arity, salt);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s <manifest.json>\n", argv[0]);
        return 1;
    }

    size_t json_len = 0;
    uint8_t *json_raw = read_entire_file(argv[1], &json_len);
    Manifest m;
    parse_manifest((const char *)json_raw, json_len, &m);
    free(json_raw);

    wasm_engine_t *engine = wasm_engine_new();
    if (!engine) die("wasm_engine_new failed");

    for (size_t i = 0; i < m.n_cases; i++) {
        prepare_case(engine, &m.cases[i], &m);
    }

    uint8_t *cold_scratch = NULL;
    double *batch_ns = NULL;
    if (m.cold_mode) {
        cold_scratch = (uint8_t *)xmalloc(m.cold_scratch_bytes);
        /* Fault in distinct physical RAM pages once at startup so read-only 32 MiB
         * eviction sweeps touch real physical lines without dirty writeback stalls. */
        for (size_t off = 0; off < m.cold_scratch_bytes; off += 64u) {
            cold_scratch[off] = (uint8_t)(((off >> 6) * 131u) ^ 0x5au);
        }
        batch_ns = (double *)xcalloc(m.cold_batches, sizeof(double));
    }

    uint32_t sink = 0;
    NoopHarness nh;
    init_noop_harness(engine, &nh, m.cold_mode, &sink);

    /* Parity collection on original unmodified module + Cranelift warmup */
    for (size_t i = 0; i < m.n_cases; i++) {
        CaseSpec *cs = &m.cases[i];
        sink ^= run_case_once(cs, true);
        if (cs->has_batch_func && cs->batch_kind == BATCH_SCALAR) {
            size_t burst = cs->iters / 4;
            if (burst < 50) burst = 50;
            if (burst > 500) burst = 500;
            for (size_t k = 0; k < 2; k++) {
                sink ^= invoke_scalar_batch(cs, burst);
            }
        } else if (cs->has_batch_func && cs->batch_kind == BATCH_MEM) {
            size_t burst = cs->iters / 4;
            if (burst < 20) burst = 20;
            if (burst > 200) burst = 200;
            sink ^= invoke_mem_batch(cs, burst);
            prep_single_mem_full(cs);
            for (size_t k = 0; k < 32; k++) {
                restore_single_mem_dirty(cs);
                sink ^= invoke_single_mem_prepared(cs, &cs->inputs[0]);
            }
        } else {
            size_t warm = cs->iters / 4;
            if (warm < 5) warm = 5;
            if (warm > 200) warm = 200;
            for (size_t k = 0; k < warm; k++) {
                sink ^= run_case_once(cs, false);
            }
        }
    }
    if (m.cold_mode) {
        for (uint8_t w = 1; w <= 2; w++) {
            sink ^= flush_l2_l3(cold_scratch, m.cold_scratch_bytes, w);
        }
    }

    /* Counterbalanced randomized interleaved A/B rounds:
     * even rounds draw a seeded Fisher-Yates permutation, odd rounds reverse it. */
    size_t *indices = (size_t *)xcalloc(m.n_cases, sizeof(size_t));
    size_t *last_order = (size_t *)xcalloc(m.n_cases, sizeof(size_t));
    for (size_t i = 0; i < m.n_cases; i++) {
        last_order[i] = i;
    }
    uint32_t rng = m.seed ? m.seed : 1u;

    for (size_t r = 0; r < m.rounds; r++) {
        if ((r & 1u) == 0u) {
            for (size_t i = 0; i < m.n_cases; i++) indices[i] = i;
            for (size_t i = m.n_cases; i > 1; i--) {
                size_t j = (size_t)(xorshift32(&rng) % (uint32_t)i);
                size_t tmp = indices[i - 1];
                indices[i - 1] = indices[j];
                indices[j] = tmp;
            }
            memcpy(last_order, indices, m.n_cases * sizeof(size_t));
        } else {
            for (size_t i = 0; i < m.n_cases; i++) {
                indices[i] = last_order[m.n_cases - 1 - i];
            }
        }

        for (size_t pos = 0; pos < m.n_cases; pos++) {
            size_t idx = indices[pos];
            CaseSpec *cs = &m.cases[idx];
            bool single_mem = cs->has_memory && cs->has_mem_export && cs->n_inputs == 1;
            if (m.cold_mode) {
                if (single_mem) {
                    prep_single_mem_full(cs);
                }
                uint32_t na = noop_arity_for_case(cs);
                double floor_ns = nh.timer_floor_ns;
                const size_t cold_scalar_reps = 16u;
                for (size_t b = 0; b < m.cold_batches; b++) {
                    if (single_mem) {
                        restore_single_mem_dirty(cs);
                    }
                    uint8_t salt = (uint8_t)((r * 31u + idx * 7u + b + 1u) & 0xffu);
                    sink ^= flush_l2_l3(cold_scratch, m.cold_scratch_bytes, salt);
                    prewarm_noop_for_case(&nh, na, (int32_t)b, &sink);
                    uint64_t t0 = monotonic_ns();
                    double div = 1.0;
                    if (cs->has_batch_func && cs->batch_kind == BATCH_SCALAR) {
                        sink ^= invoke_scalar_batch(cs, cold_scalar_reps);
                        div = (double)cold_scalar_reps;
                    } else if (single_mem) {
                        sink ^= invoke_single_mem_prepared(cs, &cs->inputs[0]);
                    } else {
                        sink ^= run_case_once(cs, false);
                    }
                    uint64_t t1 = monotonic_ns();
                    uint64_t raw_dt = (t1 >= t0) ? (t1 - t0) : 0u;
                    double v = ((double)raw_dt - floor_ns) / div;
                    batch_ns[b] = v > 1.0 ? v : 1.0;
                }
                double iqm_ns = cold_trimmed_mean(batch_ns, m.cold_batches);
                cs->round_ms[r] = (iqm_ns * (double)m.cold_batches) / 1e6;
            } else if (cs->has_batch_func && cs->batch_kind == BATCH_SCALAR) {
                uint64_t t0 = monotonic_ns();
                sink ^= invoke_scalar_batch(cs, cs->iters);
                uint64_t t1 = monotonic_ns();
                uint64_t raw_dt = (t1 >= t0) ? (t1 - t0) : 0u;
                double dt = ((double)raw_dt > nh.timer_floor_ns) ? ((double)raw_dt - nh.timer_floor_ns) : 1.0;
                cs->round_ms[r] = dt / 1e6;
            } else if (cs->has_batch_func && cs->batch_kind == BATCH_MEM) {
                if (cs->has_batch_mem && cs->prepared_mem) {
                    uint8_t *bmdata = wasmtime_memory_data(cs->batch_ctx, &cs->batch_memory);
                    size_t bmsz = wasmtime_memory_data_size(cs->batch_ctx, &cs->batch_memory);
                    size_t clen = cs->init_mem_len <= bmsz ? cs->init_mem_len : bmsz;
                    memcpy(bmdata, cs->prepared_mem, clen);
                }
                uint64_t t0 = monotonic_ns();
                sink ^= invoke_mem_batch(cs, cs->iters);
                uint64_t t1 = monotonic_ns();
                uint64_t raw_dt = (t1 >= t0) ? (t1 - t0) : 0u;
                double dt = ((double)raw_dt > nh.timer_floor_ns) ? ((double)raw_dt - nh.timer_floor_ns) : 1.0;
                cs->round_ms[r] = dt / 1e6;
            } else if (single_mem) {
                prep_single_mem_full(cs);
                uint64_t t0 = monotonic_ns();
                for (size_t k = 0; k < cs->iters; k++) {
                    if (cs->needs_mem_reset) {
                        restore_single_mem_dirty(cs);
                    }
                    sink ^= invoke_single_mem_prepared(cs, &cs->inputs[0]);
                }
                uint64_t t1 = monotonic_ns();
                uint64_t raw_dt = (t1 >= t0) ? (t1 - t0) : 0u;
                double dt = ((double)raw_dt > nh.timer_floor_ns) ? ((double)raw_dt - nh.timer_floor_ns) : 1.0;
                cs->round_ms[r] = dt / 1e6;
            } else {
                uint64_t t0 = monotonic_ns();
                for (size_t k = 0; k < cs->iters; k++) {
                    sink ^= run_case_once(cs, false);
                }
                uint64_t t1 = monotonic_ns();
                uint64_t raw_dt = (t1 >= t0) ? (t1 - t0) : 0u;
                double dt = ((double)raw_dt > nh.timer_floor_ns) ? ((double)raw_dt - nh.timer_floor_ns) : 1.0;
                cs->round_ms[r] = dt / 1e6;
            }
        }
    }

    for (size_t i = 0; i < m.n_cases; i++) {
        CaseSpec *cs = &m.cases[i];
        printf("CASE %zu | ", cs->eff_iters);
        for (size_t r = 0; r < m.rounds; r++) {
            if (r > 0) putchar(',');
            printf("%.6f", cs->round_ms[r]);
        }
        printf(" | ");
        for (size_t j = 0; j < cs->n_inputs; j++) {
            if (j > 0) putchar(',');
            printf("%u", cs->outputs[j]);
        }
        putchar('\n');
    }
    if (sink == 0x7fffffffu && g_flush_sink == 0xffu) {
        fputs("", stderr);
    }

    if (nh.store) wasmtime_store_delete(nh.store);
    free(indices);
    free(last_order);
    free(cold_scratch);
    free(batch_ns);
    for (size_t i = 0; i < m.n_cases; i++) {
        CaseSpec *cs = &m.cases[i];
        if (cs->store) wasmtime_store_delete(cs->store);
        if (cs->batch_store) wasmtime_store_delete(cs->batch_store);
        free(cs->wasm_path);
        free(cs->export_name);
        free(cs->batch_wasm_path);
        free(cs->batch_export_name);
        free(cs->init_mem);
        free(cs->prepared_mem);
        free(cs->round_ms);
        free(cs->outputs);
        for (size_t j = 0; j < cs->n_inputs; j++) {
            free(cs->input_paths[j]);
            free(cs->inputs[j].bytes);
        }
        free(cs->input_paths);
        free(cs->inputs);
    }
    free(m.cases);
    wasm_engine_delete(engine);
    return 0;
}
