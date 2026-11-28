/*
 * Shared declarations of the Airbender zkVM runtime: the eth-act accelerator status codes and the
 * helpers the accelerator sources share. The public entry points follow
 * eth-act/zkvm-standards c-interface-accelerators/zkvm_accelerators.h.
 */
#ifndef AIRBENDER_ZKVM_H
#define AIRBENDER_ZKVM_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The bare-metal build has no libc headers; the runtime provides both. */
void *memcpy(void *dst, const void *src, size_t n);
void *memset(void *dst, int c, size_t n);

typedef enum
{
    ZKVM_EOK = 0,
    ZKVM_EFAIL = -1
} zkvm_status;

/* Ends the program as failed. The accelerators the guest never reaches on the blocks it proves
   call it rather than return a wrong answer. */
__attribute__((noreturn)) void airbender_fail(uint32_t code);

/* The Keccak-f[1600] permutation: the platform's, a delegation on Airbender. */
void keccak_f1600(uint64_t state[25]);
#ifdef AIRBENDER
void airbender_keccak256(const uint8_t *data, size_t len, uint8_t out[32]);
/* Keccak-256 of len bytes laid out as the guest's EVM memory is, from an aligned group: byte k at data[k ^ 3]. */
void airbender_keccak256_laid_out(const uint8_t *data, size_t len, uint8_t out[32]);
#endif
void keccak_f1600_soft(uint64_t state[25]);

void airbender_blake2s256(const uint8_t *data, uint32_t len, uint8_t out[32]);
void airbender_blake2s_compress(uint32_t h[8], const uint8_t *block, uint32_t length, uint32_t last);

/* Recovers the uncompressed public keys (x || y, big-endian) of count signatures: msgs holds 32-byte hashes,
   sigs 64-byte r || s, recids one byte each. ok[i] is 1 when outputs[i] holds signature i's key, as
   zkvm_secp256k1_ecrecover would give it, and 0 when that call would fail. The inverses of every r and of every
   recovered z are taken together, an exponentiation each for the whole batch rather than per signature. */
void airbender_secp256k1_ecrecover_batch(const uint8_t *msgs, const uint8_t *sigs, const uint8_t *recids,
                                         uint8_t *outputs, uint8_t *ok, uint32_t count);

/* Returns 1 when airbender_secp256k1_ecrecover_batch would recover keys[i] (x || y, big-endian) from every
   signature i, given rys[i], the big-endian y of the signature's R, and 0 otherwise, with a false 1 at a chance of
   about 2^-127. weights holds 16 random little-endian bytes per signature, which must be drawn after the keys and
   the ys are fixed. The checks are one multi-scalar product for the whole batch rather than a recovery each. */
int airbender_secp256k1_verify_batch(const uint8_t *msgs, const uint8_t *sigs, const uint8_t *recids,
                                     const uint8_t *keys, const uint8_t *rys, const uint8_t *weights, uint32_t count);

#endif
