#include "hash.h"
#include <string.h>

#define ROR64(x, r) (((x) >> (r)) | ((x) << (64u - (r))))

static uint64_t rd_be64(const uint8_t *p) {
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) | ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) | ((uint64_t)p[6] << 8)  | (uint64_t)p[7];
}
static uint64_t rd_le64_h(const uint8_t *p) {
    return (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) | ((uint64_t)p[5] << 40) | ((uint64_t)p[6] << 48) | ((uint64_t)p[7] << 56);
}
static void wr_be64(uint8_t *p, uint64_t v) {
    uint32_t i;
    for (i = 0u; i < 8u; i++) p[i] = (uint8_t)(v >> (56u - 8u * i));
}

static const uint64_t SHA512_H0[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL, 0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL, 0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};
static const uint64_t SHA512_K[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

static void sha512_compress(uint64_t h[8], const uint8_t blk[128]) {
    uint64_t w[80], a, b, c, d, e, f, g, hh; uint32_t i;
    for (i = 0u; i < 16u; i++) w[i] = rd_be64(blk + 8u * i);
    for (i = 16u; i < 80u; i++) {
        uint64_t s0 = ROR64(w[i - 15u], 1u) ^ ROR64(w[i - 15u], 8u) ^ (w[i - 15u] >> 7u);
        uint64_t s1 = ROR64(w[i - 2u], 19u) ^ ROR64(w[i - 2u], 61u) ^ (w[i - 2u] >> 6u);
        w[i] = w[i - 16u] + s0 + w[i - 7u] + s1;
    }
    a = h[0]; b = h[1]; c = h[2]; d = h[3]; e = h[4]; f = h[5]; g = h[6]; hh = h[7];
    for (i = 0u; i < 80u; i++) {
        uint64_t S1 = ROR64(e, 14u) ^ ROR64(e, 18u) ^ ROR64(e, 41u);
        uint64_t ch = (e & f) ^ ((~e) & g);
        uint64_t t1 = hh + S1 + ch + SHA512_K[i] + w[i];
        uint64_t S0 = ROR64(a, 28u) ^ ROR64(a, 34u) ^ ROR64(a, 39u);
        uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t t2 = S0 + maj;
        hh = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

void sha512_init(Sha512Ctx *c) { memcpy(c->h, SHA512_H0, sizeof(SHA512_H0)); c->pos = 0u; c->nb = 0u; }
void sha512_update(Sha512Ctx *c, const uint8_t *p, uint32_t n) {
    uint32_t off = 0u; c->nb += (uint64_t)n;
    if (c->pos > 0u) {
        uint32_t take = 128u - c->pos; if (take > n) take = n;
        memcpy(c->buf + c->pos, p, take); c->pos += take; off += take;
        if (c->pos == 128u) { sha512_compress(c->h, c->buf); c->pos = 0u; }
    }
    while (n - off >= 128u) { sha512_compress(c->h, p + off); off += 128u; }
    if (off < n) { c->pos = n - off; memcpy(c->buf, p + off, c->pos); }
}
void sha512_final(Sha512Ctx *c, uint8_t out[64]) {
    uint64_t hi = c->nb >> 61u, lo = c->nb << 3u; uint32_t i;
    c->buf[c->pos++] = 0x80u;
    if (c->pos > 112u) { memset(c->buf + c->pos, 0, 128u - c->pos); sha512_compress(c->h, c->buf); c->pos = 0u; }
    memset(c->buf + c->pos, 0, 112u - c->pos);
    wr_be64(c->buf + 112u, hi); wr_be64(c->buf + 120u, lo); sha512_compress(c->h, c->buf);
    for (i = 0u; i < 8u; i++) wr_be64(out + 8u * i, c->h[i]);
}

#define ROL64(v, r) (((v) << (r)) | ((v) >> (64u - (r))))

static void keccak_f1600(uint64_t s[25]) {
    uint64_t a[25]; uint8_t lfsr = 1u; uint32_t rnd;
    memcpy(a, s, sizeof(a));
    for (rnd = 0u; rnd < 24u; rnd++) {
        uint64_t c[5], d[5], cur, tmp, rc = 0u; uint32_t x, y, t, r = 0u, j;
        for (x = 0u; x < 5u; x++) c[x] = a[x] ^ a[x + 5u] ^ a[x + 10u] ^ a[x + 15u] ^ a[x + 20u];
        d[0] = c[4] ^ ROL64(c[1], 1u); d[1] = c[0] ^ ROL64(c[2], 1u); d[2] = c[1] ^ ROL64(c[3], 1u);
        d[3] = c[2] ^ ROL64(c[4], 1u); d[4] = c[3] ^ ROL64(c[0], 1u);
        for (y = 0u; y < 25u; y += 5u) {
            a[y] ^= d[0]; a[y + 1u] ^= d[1]; a[y + 2u] ^= d[2]; a[y + 3u] ^= d[3]; a[y + 4u] ^= d[4];
        }
        x = 1u; y = 0u; cur = a[1];
        for (t = 1u; t <= 24u; t++) {
            uint32_t nx = y, ny = (2u * x + 3u * y) % 5u;
            r = (r + t) & 63u;
            tmp = a[nx + 5u * ny]; a[nx + 5u * ny] = ROL64(cur, r); cur = tmp; x = nx; y = ny;
        }
        for (y = 0u; y < 25u; y += 5u) {
            uint64_t b0 = a[y], b1 = a[y + 1u], b2 = a[y + 2u], b3 = a[y + 3u], b4 = a[y + 4u];
            a[y]      = b0 ^ ((~b1) & b2); a[y + 1u] = b1 ^ ((~b2) & b3); a[y + 2u] = b2 ^ ((~b3) & b4);
            a[y + 3u] = b3 ^ ((~b4) & b0); a[y + 4u] = b4 ^ ((~b0) & b1);
        }
        for (j = 0u; j < 7u; j++) {
            if (lfsr & 1u) rc ^= (uint64_t)1u << ((1u << j) - 1u);
            lfsr = (uint8_t)((lfsr << 1u) ^ ((lfsr & 0x80u) ? 0x71u : 0u));
        }
        a[0] ^= rc;
    }
    memcpy(s, a, sizeof(a));
}

void sha3_512_init(Sha3Ctx *c) { memset(c->s, 0, sizeof(c->s)); c->pos = 0u; }
void sha3_512_update(Sha3Ctx *c, const uint8_t *p, uint32_t n) {
    uint32_t off = 0u;
    while (off < n && c->pos > 0u) {
        c->s[c->pos >> 3u] ^= ((uint64_t)p[off++]) << ((c->pos & 7u) * 8u);
        if (++c->pos == 72u) { keccak_f1600(c->s); c->pos = 0u; }
    }
    while (n - off >= 72u) {
        uint32_t k;
        for (k = 0u; k < 9u; k++) c->s[k] ^= rd_le64_h(p + off + 8u * k);
        keccak_f1600(c->s); off += 72u;
    }
    while (off < n) {
        c->s[c->pos >> 3u] ^= ((uint64_t)p[off++]) << ((c->pos & 7u) * 8u);
        c->pos++;
    }
}
void sha3_512_final(Sha3Ctx *c, uint8_t out[64]) {
    uint32_t i;
    c->s[c->pos >> 3u] ^= ((uint64_t)0x06u) << ((c->pos & 7u) * 8u);
    c->s[8] ^= ((uint64_t)0x80u) << 56u;
    keccak_f1600(c->s);
    for (i = 0u; i < 64u; i++) out[i] = (uint8_t)(c->s[i >> 3u] >> ((i & 7u) * 8u));
}

void hv2_init(HashV2 *h, const uint8_t *tag, uint32_t tag_len) {
    sha512_init(&h->s512); sha3_512_init(&h->s3);
    if (tag_len > 0u) { sha512_update(&h->s512, tag, tag_len); sha3_512_update(&h->s3, tag, tag_len); }
}
void hv2_update(HashV2 *h, const uint8_t *p, uint32_t n) {
    if (n > 0u) { sha512_update(&h->s512, p, n); sha3_512_update(&h->s3, p, n); }
}
void hv2_final(HashV2 *h, uint8_t out[128]) {
    sha512_final(&h->s512, out); sha3_512_final(&h->s3, out + 64u);
#ifdef WRELA_TEST_WEAK_HASH
    memset(out + 1u, 0, 127u);
#endif
}
void hv2_hash(const uint8_t *tag, uint32_t tag_len, const uint8_t *p, uint32_t n, uint8_t out[128]) {
    HashV2 h; hv2_init(&h, tag, tag_len); hv2_update(&h, p, n); hv2_final(&h, out);
}
