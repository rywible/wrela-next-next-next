/* Wrela Layer-2 Atomic Pointer Launcher (Stage 4 PR-50b, m2_locked_abi_spec.md §5.6).
 * Strict CompCert-compatible C99. Zero policy logic, zero arithmetic, zero malloc. */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
#include "hash_abi.h"

#define ACTIVATE_AUTH_EXT 0x301A0100u
#define C_NIB_BASE        0x30110020u
#define C_BNIL_EXT        0x30120000u
#define C_BCONS_EXT       0x30120001u
#define C_B8_EXT          0x30120002u
#define MAX_ARG_BYTES     2048u
#define CANON_CAP         264192u
#define PATH_CAP          4096u

static uint8_t g_arg[4][MAX_ARG_BYTES];
static uint8_t g_canon[CANON_CAP];

static int hex_nib(char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a') + 10;
    if (c >= 'A' && c <= 'F') return (int)(c - 'A') + 10;
    return -1;
}

static int decode_hex(const char *s, uint8_t *out, size_t *out_len) {
    size_t n = strlen(s), i;
    if ((n & 1u) != 0u || (n >> 1) > MAX_ARG_BYTES) return -1;
    for (i = 0u; i < n; i += 2u) {
        int hi = hex_nib(s[i]), lo = hex_nib(s[i + 1u]);
        if (hi < 0 || lo < 0) return -1;
        out[i >> 1] = (uint8_t)((hi << 4) | lo);
    }
    *out_len = n >> 1;
    return 0;
}

static int emit_const0(size_t *pos, uint32_t ext) {
    size_t p = *pos;
    if (p + 7u > CANON_CAP) return -1;
    g_canon[p] = 0x12u;
    g_canon[p + 1u] = (uint8_t)(ext & 0xFFu); g_canon[p + 2u] = (uint8_t)((ext >> 8) & 0xFFu);
    g_canon[p + 3u] = (uint8_t)((ext >> 16) & 0xFFu); g_canon[p + 4u] = (uint8_t)((ext >> 24) & 0xFFu);
    g_canon[p + 5u] = 0u; g_canon[p + 6u] = 0u;
    *pos = p + 7u;
    return 0;
}

static int emit_bytes_lit(size_t *pos, const uint8_t *buf, size_t len) {
    size_t i;
    for (i = 0u; i < len; i++) {
        uint8_t b = buf[i];
        if (*pos + 32u > CANON_CAP) return -1;
        g_canon[(*pos)++] = 0x13u; g_canon[(*pos)++] = 0x13u;
        if (emit_const0(pos, C_BCONS_EXT) != 0) return -1;
        g_canon[(*pos)++] = 0x13u; g_canon[(*pos)++] = 0x13u;
        if (emit_const0(pos, C_B8_EXT) != 0) return -1;
        if (emit_const0(pos, C_NIB_BASE + (uint32_t)(b & 0x0Fu)) != 0) return -1;
        if (emit_const0(pos, C_NIB_BASE + (uint32_t)((b >> 4) & 0x0Fu)) != 0) return -1;
    }
    return emit_const0(pos, C_BNIL_EXT);
}

static int write_all(int fd, const uint8_t *buf, size_t len) {
    size_t off = 0u;
    while (off < len) {
        ssize_t w = write(fd, buf + off, len - off);
        if (w < 0) { if (errno == EINTR) continue; return -1; }
        off += (size_t)w;
    }
    return 0;
}

static int atomic_swap(const char *pointer_path, const char *target_str) {
    char tmp_path[PATH_CAP], dir_path[PATH_CAP];
    size_t plen = strlen(pointer_path), tlen = strlen(target_str), dlen;
    const char *slash = strrchr(pointer_path, '/');
    int fd, dfd;
    if (plen == 0u || plen + 5u > PATH_CAP) return -1;
    memcpy(tmp_path, pointer_path, plen); memcpy(tmp_path + plen, ".tmp", 5u);
    dlen = (slash == NULL) ? 0u : (size_t)(slash - pointer_path);
    memcpy(dir_path, dlen ? pointer_path : (slash ? "/" : "."), dlen ? dlen : 1u);
    dir_path[dlen ? dlen : 1u] = '\0';
    fd = open(tmp_path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return -1;
    if (write_all(fd, (const uint8_t *)target_str, tlen) != 0 || fsync(fd) != 0) {
        close(fd); unlink(tmp_path); return -1;
    }
    if (close(fd) != 0 || rename(tmp_path, pointer_path) != 0) { unlink(tmp_path); return -1; }
    dfd = open(dir_path, O_RDONLY);
    if (dfd < 0) return -1;
    if (fsync(dfd) != 0) { close(dfd); return -1; }
    return close(dfd) == 0 ? 0 : -1;
}

static int query_holw_seed(char *seed_bin, char *cas_dir, char *hex_digest) {
    char cmd[] = "has-thm", flag[] = "--cas";
    char *child_argv[6];
    pid_t pid;
    int st = 0;
    child_argv[0] = seed_bin; child_argv[1] = cmd; child_argv[2] = flag;
    child_argv[3] = cas_dir; child_argv[4] = hex_digest; child_argv[5] = NULL;
    pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) { execv(seed_bin, child_argv); _exit(127); }
    while (waitpid(pid, &st, 0) < 0) { if (errno != EINTR) return -1; }
    return (WIFEXITED(st) && WEXITSTATUS(st) == 0) ? 0 : -1;
}

int main(int argc, char **argv) {
    static const uint8_t thm_tag[13] = "WRELA-V2-THM";
    static const char hex_chars[17] = "0123456789abcdef";
    char *cas_dir = NULL, *ptr_path = NULL, *seed_bin = NULL, *target_str = NULL;
    const char *hex_args[4] = { NULL, NULL, NULL, NULL };
    size_t arg_lens[4] = { 0u, 0u, 0u, 0u }, pos = 0u, j;
    HashV2 hv;
    uint8_t digest[128];
    char hex_digest[257];
    int i;
    if (argc != 17) return 2;
    for (i = 1; i < argc; i += 2) {
        if (strcmp(argv[i], "--cas") == 0) cas_dir = argv[i + 1];
        else if (strcmp(argv[i], "--pointer") == 0) ptr_path = argv[i + 1];
        else if (strcmp(argv[i], "--holw-seed") == 0) seed_bin = argv[i + 1];
        else if (strcmp(argv[i], "--policy") == 0) hex_args[0] = argv[i + 1];
        else if (strcmp(argv[i], "--contract") == 0) hex_args[1] = argv[i + 1];
        else if (strcmp(argv[i], "--cur") == 0) hex_args[2] = argv[i + 1];
        else if (strcmp(argv[i], "--new") == 0) hex_args[3] = argv[i + 1];
        else if (strcmp(argv[i], "--target") == 0) target_str = argv[i + 1];
        else return 2;
    }
    if (!cas_dir || !cas_dir[0] || !ptr_path || !ptr_path[0]
        || !seed_bin || !seed_bin[0] || !target_str || !target_str[0]) return 2;
    for (j = 0u; j < 4u; j++) {
        if (!hex_args[j] || decode_hex(hex_args[j], g_arg[j], &arg_lens[j]) != 0) return 2;
    }
    g_canon[pos++] = 0x13u; g_canon[pos++] = 0x13u; g_canon[pos++] = 0x13u; g_canon[pos++] = 0x13u;
    if (emit_const0(&pos, ACTIVATE_AUTH_EXT) != 0) return 1;
    for (j = 0u; j < 4u; j++) if (emit_bytes_lit(&pos, g_arg[j], arg_lens[j]) != 0) return 1;
    hv2_init(&hv, thm_tag, 13u);
    hv2_update(&hv, g_canon, (uint32_t)pos);
    hv2_final(&hv, digest);
    for (j = 0u; j < 128u; j++) {
        hex_digest[j * 2u] = hex_chars[(digest[j] >> 4) & 0x0Fu];
        hex_digest[j * 2u + 1u] = hex_chars[digest[j] & 0x0Fu];
    }
    hex_digest[256] = '\0';
    if (query_holw_seed(seed_bin, cas_dir, hex_digest) != 0) return 1;
    return atomic_swap(ptr_path, target_str) == 0 ? 0 : 1;
}
