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
 *     scripts/wasmtime_calib_runner.c \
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
    size_t iters;
    char **input_paths;
    size_t n_inputs;

    /* Prepared runtime state */
    wasmtime_store_t *store;
    wasmtime_context_t *ctx;
    wasmtime_instance_t instance;
    wasmtime_func_t func;
    size_t n_results;
    bool has_mem_export;
    wasmtime_memory_t memory;
    uint8_t *init_mem;
    size_t init_mem_len;
    InputBuf *inputs;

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

static uint8_t flush_l2_l3(uint8_t *scratch, size_t scratch_len, uint8_t salt) {
    if (!scratch || scratch_len == 0) return 0;
    uint8_t acc = salt;
    for (size_t off = 0; off < scratch_len; off += 64) {
        uint8_t v = (uint8_t)(scratch[off] + acc + 1u);
        scratch[off] = v;
        acc ^= v;
    }
    g_flush_sink ^= acc;
    return acc;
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

static uint32_t invoke_single_mem_prepared(CaseSpec *cs, const InputBuf *inp) {
    wasmtime_val_t args[2];
    size_t nargs = 0;
    if (cs->arity == 0) {
        nargs = 0;
    } else if (cs->arity == 2) {
        args[0].kind = WASMTIME_I32;
        args[0].of.i32 = 0;
        args[1].kind = WASMTIME_I32;
        args[1].of.i32 = (int32_t)inp->len;
        nargs = 2;
    } else {
        args[0].kind = WASMTIME_I32;
        args[0].of.i32 = (int32_t)inp->len;
        nargs = 1;
    }

    wasmtime_val_t results[1];
    results[0].kind = WASMTIME_I32;
    results[0].of.i32 = 0;
    wasm_trap_t *trap = NULL;
    wasmtime_error_t *err = wasmtime_func_call(
        cs->ctx, &cs->func, nargs > 0 ? args : NULL, nargs,
        cs->n_results > 0 ? results : NULL, cs->n_results, &trap);
    if (err != NULL || trap != NULL) {
        die_wasmtime("wasmtime_func_call failed (memory module)", err, trap);
    }
    return cs->n_results > 0 ? (uint32_t)results[0].of.i32 : 0u;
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
            wasmtime_val_t args[1];
            size_t nargs = 0;
            if (inp->len == 4) {
                args[0].kind = WASMTIME_I32;
                args[0].of.i32 = inp->arg_i32;
                nargs = 1;
            }
            wasmtime_val_t results[1];
            results[0].kind = WASMTIME_I32;
            results[0].of.i32 = 0;
            wasm_trap_t *trap = NULL;
            wasmtime_error_t *err = wasmtime_func_call(
                cs->ctx, &cs->func, nargs > 0 ? args : NULL, nargs,
                cs->n_results > 0 ? results : NULL, cs->n_results, &trap);
            if (err != NULL || trap != NULL) {
                die_wasmtime("wasmtime_func_call failed (scalar module)", err, trap);
            }
            res_u32 = cs->n_results > 0 ? (uint32_t)results[0].of.i32 : 0u;
        }
        if (collect_outputs) {
            cs->outputs[i] = res_u32;
        }
        acc ^= res_u32;
    }
    return acc;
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
    if (m.cold_mode) {
        cold_scratch = (uint8_t *)xcalloc(m.cold_scratch_bytes, 1);
    }

    /* Parity collection + Cranelift warmup */
    uint32_t sink = 0;
    for (size_t i = 0; i < m.n_cases; i++) {
        CaseSpec *cs = &m.cases[i];
        sink ^= run_case_once(cs, true);
        size_t warm = cs->iters / 4;
        if (warm < 5) warm = 5;
        if (warm > 200) warm = 200;
        for (size_t k = 0; k < warm; k++) {
            sink ^= run_case_once(cs, false);
        }
    }
    if (m.cold_mode) {
        sink ^= flush_l2_l3(cold_scratch, m.cold_scratch_bytes, 1u);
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
            if (m.cold_mode) {
                uint64_t total_ns = 0;
                bool single_mem = cs->has_memory && cs->has_mem_export && cs->n_inputs == 1;
                for (size_t b = 0; b < m.cold_batches; b++) {
                    if (single_mem) {
                        restore_and_write_mem(cs, &cs->inputs[0]);
                    }
                    uint8_t salt = (uint8_t)((r * 31u + idx * 7u + b + 1u) & 0xffu);
                    sink ^= flush_l2_l3(cold_scratch, m.cold_scratch_bytes, salt);
                    uint64_t t0 = monotonic_ns();
                    sink ^= single_mem
                        ? invoke_single_mem_prepared(cs, &cs->inputs[0])
                        : run_case_once(cs, false);
                    uint64_t t1 = monotonic_ns();
                    total_ns += (t1 - t0);
                }
                cs->round_ms[r] = (double)total_ns / 1e6;
            } else {
                uint64_t t0 = monotonic_ns();
                for (size_t k = 0; k < cs->iters; k++) {
                    sink ^= run_case_once(cs, false);
                }
                uint64_t t1 = monotonic_ns();
                cs->round_ms[r] = (double)(t1 - t0) / 1e6;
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

    free(indices);
    free(last_order);
    free(cold_scratch);
    for (size_t i = 0; i < m.n_cases; i++) {
        CaseSpec *cs = &m.cases[i];
        if (cs->store) wasmtime_store_delete(cs->store);
        free(cs->wasm_path);
        free(cs->export_name);
        free(cs->init_mem);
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
