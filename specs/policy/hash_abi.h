#ifndef WRELA_POLICY_HASH_ABI_H
#define WRELA_POLICY_HASH_ABI_H

#include <stddef.h>
#include <stdint.h>

/* v2:sha512+sha3_512 domain-tagged digest interface (m2_locked_abi_spec.md §4.1).
 * Implemented by core/seed/hash.c (PR-48) or linked test harness. */
void hv2_tagged(const uint8_t *tag, size_t tag_len,
                const uint8_t *msg, size_t msg_len,
                uint8_t out[128]);

#endif
