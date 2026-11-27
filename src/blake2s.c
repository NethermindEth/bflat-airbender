/*
 * BLAKE2s-256 (RFC 7693, 32-byte digest, no key, salt or personalization), the hash of ZKsync OS's state tree,
 * preimages and commitments.
 *
 * On Airbender a compression is one run of the BLAKE2s round-function delegation (CSR 0x7c7,
 * common_constants delegation_types/blake2s_with_control.rs of zksync-airbender 7a147da32e0c): x10 holds the
 * state, the eight chaining words then the sixteen working words, 128-byte aligned in RAM; x11 the sixteen message
 * words, 64-byte aligned in RAM; x12 the control word. In normal mode with full rounds the delegation loads the
 * working words from the chaining words and the IV, except words 12 and 14, which the caller sets to t ^ IV[4] and
 * f ^ IV[6]. Word 13 is always IV[5]: the length must stay below 4 GiB. The tenth round XORs both halves of the
 * working words into the chaining words. The transpiler runs the ten rounds at the first of ten consecutive CSR
 * accesses, so they are one asm block. Elsewhere the same compression is computed in software.
 */
#include "zkvm.h"

enum
{
    BlockBytes = 64,
    NormalModeFullRounds = 0x8u << 16
};

static const uint32_t Iv[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                               0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};

static uint32_t State[24] __attribute__((aligned(128)));
static uint32_t Block[16] __attribute__((aligned(64)));

#ifndef AIRBENDER
static const uint8_t Sigma[10][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
    {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
    {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
    {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
    {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};

static inline uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void mix(uint32_t *v, int a, int b, int c, int d, uint32_t x, uint32_t y)
{
    v[a] = v[a] + v[b] + x;
    v[d] = rotr(v[d] ^ v[a], 16);
    v[c] = v[c] + v[d];
    v[b] = rotr(v[b] ^ v[c], 12);
    v[a] = v[a] + v[b] + y;
    v[d] = rotr(v[d] ^ v[a], 8);
    v[c] = v[c] + v[d];
    v[b] = rotr(v[b] ^ v[c], 7);
}
#endif

/* Compresses Block into the chaining words of State, with working words 12 and 14 already set. */
static inline __attribute__((always_inline)) void compress(void)
{
#ifdef AIRBENDER
    register uint32_t x10 __asm__("a0") = (uint32_t)State;
    register uint32_t x11 __asm__("a1") = (uint32_t)Block;
    register uint32_t x12 __asm__("a2") = NormalModeFullRounds;
    __asm__ volatile("csrrw x0, 0x7c7, x0\n csrrw x0, 0x7c7, x0\n csrrw x0, 0x7c7, x0\n csrrw x0, 0x7c7, x0\n"
                     "csrrw x0, 0x7c7, x0\n csrrw x0, 0x7c7, x0\n csrrw x0, 0x7c7, x0\n csrrw x0, 0x7c7, x0\n"
                     "csrrw x0, 0x7c7, x0\n csrrw x0, 0x7c7, x0\n"
                     : "+r"(x12)
                     : "r"(x10), "r"(x11)
                     : "memory");
#else
    uint32_t *v = State + 8;
    for (int i = 0; i < 8; i++)
        v[i] = State[i];
    v[8] = Iv[0];
    v[9] = Iv[1];
    v[10] = Iv[2];
    v[11] = Iv[3];
    v[13] = Iv[5];
    v[15] = Iv[7];
    for (int round = 0; round < 10; round++)
    {
        const uint8_t *s = Sigma[round];
        mix(v, 0, 4, 8, 12, Block[s[0]], Block[s[1]]);
        mix(v, 1, 5, 9, 13, Block[s[2]], Block[s[3]]);
        mix(v, 2, 6, 10, 14, Block[s[4]], Block[s[5]]);
        mix(v, 3, 7, 11, 15, Block[s[6]], Block[s[7]]);
        mix(v, 0, 5, 10, 15, Block[s[8]], Block[s[9]]);
        mix(v, 1, 6, 11, 12, Block[s[10]], Block[s[11]]);
        mix(v, 2, 7, 8, 13, Block[s[12]], Block[s[13]]);
        mix(v, 3, 4, 9, 14, Block[s[14]], Block[s[15]]);
    }
    for (int i = 0; i < 8; i++)
        State[i] ^= v[i] ^ v[i + 8];
#endif
}

static inline __attribute__((always_inline)) void compress_counted(uint32_t length, uint32_t last)
{
    State[8 + 12] = length ^ Iv[4];
    State[8 + 14] = (0u - last) ^ Iv[6];
    compress();
}

/* Loads len (at most 64) bytes into Block, zero-padded. Word-aligned data is copied as words; the last word may
 * be read past the data, within its own aligned word, and its excess bytes are cleared. */
static inline __attribute__((always_inline)) void load_block(const uint8_t *data, uint32_t len)
{
    if (((uintptr_t)data & 3) == 0)
    {
        const uint32_t *w = (const uint32_t *)data;
        uint32_t words = (len + 3) >> 2;
        uint32_t i = 0;
        for (; i < words; i++)
            Block[i] = w[i];
        for (; i < 16; i++)
            Block[i] = 0;
        if (len & 3)
            Block[words - 1] &= 0xFFFFFFFFu >> (32 - 8 * (len & 3));
        return;
    }
    for (int i = 0; i < 16; i++)
        Block[i] = 0;
    memcpy(Block, data, len);
}

static inline __attribute__((always_inline)) void store_chaining(uint32_t *h)
{
    for (int i = 0; i < 8; i++)
        h[i] = State[i];
}

/* One compression of the chaining words h (word aligned): the 64-byte block, the total length absorbed with it
 * (below 4 GiB) and whether it is the last block. The block may have any alignment. */
void airbender_blake2s_compress(uint32_t h[8], const uint8_t *block, uint32_t length, uint32_t last)
{
    for (int i = 0; i < 8; i++)
        State[i] = h[i];
    load_block(block, BlockBytes);
    compress_counted(length, last);
    store_chaining(h);
}

/* BLAKE2s-256 of the len (below 4 GiB) bytes at data, any alignment, into out (any alignment). */
void airbender_blake2s256(const uint8_t *data, uint32_t len, uint8_t out[32])
{
    for (int i = 0; i < 8; i++)
        State[i] = Iv[i];
    /* Parameter block word 0: digest length 32, key length 0, fanout 1, depth 1. */
    State[0] ^= 0x01010020;
    uint32_t absorbed = 0;
    while (len - absorbed > BlockBytes)
    {
        load_block(data + absorbed, BlockBytes);
        absorbed += BlockBytes;
        compress_counted(absorbed, 0);
    }
    load_block(data + absorbed, len - absorbed);
    compress_counted(len, 1);
    if (((uintptr_t)out & 3) == 0)
        store_chaining((uint32_t *)out);
    else
        memcpy(out, State, 32);
}
