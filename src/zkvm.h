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

/* The bare-metal build has no libc headers; the runtime provides both. Their contracts are those of the runtime's:
   with n = 0 they touch no memory, so a pointer just past a buffer is a valid argument, as the hashes pass when the
   message is a whole number of blocks. (C11 asks for valid pointers even then, as does the libc of Frama-C.) */
/*@ requires \valid((char *)dst + (0 .. n - 1)) && \valid_read((char *)src + (0 .. n - 1));
    requires \separated((char *)dst + (0 .. n - 1), (char *)src + (0 .. n - 1));
    terminates \true;
    assigns ((char *)dst)[0 .. n - 1] \from ((char *)src)[0 .. n - 1];
    assigns \result \from dst;
    ensures \result == dst;
    exits \false; */
void *memcpy(void *dst, const void *src, size_t n);
/*@ requires \valid((char *)dst + (0 .. n - 1));
    terminates \true;
    assigns ((char *)dst)[0 .. n - 1] \from c;
    assigns \result \from dst;
    ensures \result == dst;
    exits \false; */
void *memset(void *dst, int c, size_t n);

/* Unrolls the loop that follows fully. Frama-C does not parse clang's loop pragma, and the unrolling does not
   change what the loop computes. */
#ifdef __FRAMAC__
#define UNROLL_FULL
#define UNROLL_COUNT(n)
/* Frama-C knows no alignment hint, and no contract of the builtin memcpy: the pointer is the same, the copy is
   memcpy's. */
#define __builtin_assume_aligned(p, a) ((void *)(p))
#define __builtin_memcpy memcpy
#else
#define UNROLL_FULL _Pragma("clang loop unroll(full)")
#define UNROLL_PRAGMA(x) _Pragma(#x)
/* Unrolls the loop that follows n times. */
#define UNROLL_COUNT(n) UNROLL_PRAGMA(clang loop unroll_count(n))
#endif

typedef enum
{
    ZKVM_EOK = 0,
    ZKVM_EFAIL = -1
} zkvm_status;

/* Ends the program as failed. The accelerators the guest never reaches on the blocks it proves
   call it rather than return a wrong answer. */
__attribute__((noreturn)) void airbender_fail(uint32_t code);

/* The Keccak-f[1600] permutation: the platform's, a delegation on Airbender. */
/*@ requires \valid(state + (0 .. 24));
    assigns state[0 .. 24] \from state[0 .. 24]; */
void keccak_f1600(uint64_t state[25]);
#ifdef AIRBENDER
/*@ requires \valid_read(data + (0 .. len - 1)) && \valid(out + (0 .. 31));
    assigns out[0 .. 31] \from data[0 .. len - 1], len; */
void airbender_keccak256(const uint8_t *data, size_t len, uint8_t out[32]);
/* Keccak-256 of len bytes laid out as the guest's EVM memory is, from an aligned group: byte k at data[k ^ 3]. */
void airbender_keccak256_laid_out(const uint8_t *data, size_t len, uint8_t out[32]);
#endif
/*@ requires \valid(state + (0 .. 24));
    assigns state[0 .. 24] \from state[0 .. 24]; */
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
