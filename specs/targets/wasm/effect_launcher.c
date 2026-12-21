/* Wrela Category-2 Dumb Bounded Host-Effect Syscall Loop (Stage 4 PR-50b).
 * Strict CompCert-compatible C99. Zero batching, zero dirty-rect, zero caching,
 * zero malloc, zero system(). Executes only explicit typed stdin/stdout frames. */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>

#define OP_WAL_APPEND      1u
#define OP_WAL_FSYNC       2u
#define OP_WAL_APPEND_SYNC 3u
#define OP_RENDER_PRESENT  4u
#define MAX_PAYLOAD_BYTES  6291456u
#define MAX_EFFECT_STEPS   1000000u

static uint8_t g_buf[MAX_PAYLOAD_BYTES];

static int read_exact(int fd, uint8_t *buf, size_t len, int allow_eof0) {
    size_t off = 0u;
    while (off < len) {
        ssize_t r = read(fd, buf + off, len - off);
        if (r < 0) { if (errno == EINTR) continue; return -1; }
        if (r == 0) return (allow_eof0 && off == 0u) ? 1 : -1;
        off += (size_t)r;
    }
    return 0;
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

static int parse_fd(const char *s) {
    uint32_t v = 0u;
    size_t i;
    if (s[0] == '\0') return -1;
    for (i = 0u; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || v > 100000u) return -1;
        v = v * 10u + (uint32_t)(s[i] - '0');
    }
    return (int)v;
}

int main(int argc, char **argv) {
    const char *wal_path = NULL;
    int wal_fd = -1, fb_fd = -1, i, exit_code = 0;
    uint32_t step;
    for (i = 1; i + 1 < argc; i += 2) {
        if (strcmp(argv[i], "--wal") == 0 && argv[i + 1][0] != '\0') wal_path = argv[i + 1];
        else if (strcmp(argv[i], "--fb-fd") == 0) { fb_fd = parse_fd(argv[i + 1]); if (fb_fd < 2) return 2; }
        else return 2;
    }
    if (i != argc || (wal_path == NULL && fb_fd < 0)) return 2;
    if (wal_path != NULL && (wal_fd = open(wal_path, O_WRONLY | O_CREAT | O_APPEND, 0644)) < 0) return 1;
    for (step = 0u; step < MAX_EFFECT_STEPS; step++) {
        uint8_t hdr[8], resp[4];
        uint32_t op, len;
        int rc = read_exact(STDIN_FILENO, hdr, 8u, 1), ok = 0;
        if (rc == 1) break;
        if (rc != 0) { exit_code = 1; break; }
        op = (uint32_t)hdr[0];
        len = (uint32_t)hdr[4] | ((uint32_t)hdr[5] << 8) | ((uint32_t)hdr[6] << 16) | ((uint32_t)hdr[7] << 24);
        if ((hdr[1] | hdr[2] | hdr[3]) != 0u || len > MAX_PAYLOAD_BYTES
            || (len > 0u && read_exact(STDIN_FILENO, g_buf, (size_t)len, 0) != 0)) { exit_code = 1; break; }
        if (op == OP_WAL_APPEND && wal_fd >= 0 && len > 0u) ok = (write_all(wal_fd, g_buf, (size_t)len) == 0);
        else if (op == OP_WAL_FSYNC && wal_fd >= 0 && (len == 0u || len == 4u)) ok = (fsync(wal_fd) == 0);
        else if (op == OP_WAL_APPEND_SYNC && wal_fd >= 0 && len > 0u)
            ok = (write_all(wal_fd, g_buf, (size_t)len) == 0 && fsync(wal_fd) == 0);
        else if (op == OP_RENDER_PRESENT && fb_fd >= 0 && len > 0u) ok = (write_all(fb_fd, g_buf, (size_t)len) == 0);
        resp[0] = (uint8_t)(ok ? 0u : 1u); resp[1] = hdr[0]; resp[2] = 0u; resp[3] = 0u;
        if (write_all(STDOUT_FILENO, resp, 4u) != 0 || !ok) { exit_code = 1; break; }
    }
    if (wal_fd >= 0 && close(wal_fd) != 0) exit_code = 1;
    return exit_code;
}
