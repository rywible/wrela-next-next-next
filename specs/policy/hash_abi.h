#ifndef WRELA_POLICY_HASH_ABI_H
#define WRELA_POLICY_HASH_ABI_H

#include <stddef.h>
#include <stdint.h>

/* Streaming v2:sha512+sha3_512 ABI mirrored verbatim from core/seed/hash.h
 * (Stage 4 M2, m2_locked_abi_spec.md §4.1). Guarded by WRELA_SEED_HASH_H so
 * translation units may include core/seed/hash.h before or after this header
 * without duplicate typedefs, while specs/policy/launcher.c still compiles
 * standalone and links directly against core/seed/hash.c. */
#ifndef WRELA_SEED_HASH_H
#define WRELA_SEED_HASH_H

typedef struct {
    uint8_t b[128];
} Digest128;

typedef struct {
    uint64_t h[8];
    uint8_t buf[128];
    uint32_t pos;
    uint64_t nb;
} Sha512Ctx;

typedef struct {
    uint64_t s[25];
    uint32_t pos;
} Sha3Ctx;

typedef struct {
    Sha512Ctx s512;
    Sha3Ctx s3;
} HashV2;

void sha512_init(Sha512Ctx *c);
void sha512_update(Sha512Ctx *c, const uint8_t *p, uint32_t n);
void sha512_final(Sha512Ctx *c, uint8_t out[64]);

void sha3_512_init(Sha3Ctx *c);
void sha3_512_update(Sha3Ctx *c, const uint8_t *p, uint32_t n);
void sha3_512_final(Sha3Ctx *c, uint8_t out[64]);

void hv2_init(HashV2 *h, const uint8_t *tag, uint32_t tag_len);
void hv2_update(HashV2 *h, const uint8_t *p, uint32_t n);
void hv2_final(HashV2 *h, uint8_t out[128]);
void hv2_hash(const uint8_t *tag, uint32_t tag_len, const uint8_t *p, uint32_t n, uint8_t out[128]);

#endif

#endif
