/* SHA-256 (FIPS 180-4). */

#include "zkvm.h"

static const uint32_t K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
};

/*@ requires 0 < n < 32;
    assigns \nothing; */
static inline uint32_t rotr32(uint32_t x, unsigned n)
{
    return (x >> n) | (x << (32 - n));
}

#define BSIG0(x) (rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22))
#define BSIG1(x) (rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25))
#define SSIG0(x) (rotr32(x, 7) ^ rotr32(x, 18) ^ ((x) >> 3))
#define SSIG1(x) (rotr32(x, 17) ^ rotr32(x, 19) ^ ((x) >> 10))

/* One round with the working variables renamed rather than moved: eight rounds bring them back
 * to their places. kw is K[i] + W[i]. Maj(a, b, c) = b ^ ((a ^ b) & (b ^ c)), and this round's a ^ b
 * is the next one's b ^ c: bc carries it. */
#define ROUND(a, b, c, d, e, f, g, h, kw)                                                          \
    do                                                                                             \
    {                                                                                              \
        uint32_t t1 = (h) + BSIG1(e) + ((g) ^ ((e) & ((f) ^ (g)))) + (kw);                         \
        uint32_t ab = (a) ^ (b);                                                                   \
        (d) += t1;                                                                                 \
        (h) = t1 + BSIG0(a) + ((b) ^ (ab & bc));                                                   \
        bc = ab;                                                                                   \
    } while (0)

/* The 64 rounds over kw[i] = K[i] + W[i]. */
/*@ requires \valid(h + (0 .. 7)) && \valid_read(kw + (0 .. 63));
    requires \separated(h + (0 .. 7), kw + (0 .. 63));
    assigns h[0 .. 7]; */
static void rounds(uint32_t h[8], const uint32_t kw[64])
{
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
    uint32_t bc = b ^ c;
    /*@ loop invariant 0 <= i <= 64 && i % 8 == 0;
        loop assigns i, a, b, c, d, e, f, g, hh, bc;
        loop variant 64 - i; */
    for (int i = 0; i < 64; i += 8)
    {
        ROUND(a, b, c, d, e, f, g, hh, kw[i]);
        ROUND(hh, a, b, c, d, e, f, g, kw[i + 1]);
        ROUND(g, hh, a, b, c, d, e, f, kw[i + 2]);
        ROUND(f, g, hh, a, b, c, d, e, kw[i + 3]);
        ROUND(e, f, g, hh, a, b, c, d, kw[i + 4]);
        ROUND(d, e, f, g, hh, a, b, c, kw[i + 5]);
        ROUND(c, d, e, f, g, hh, a, b, kw[i + 6]);
        ROUND(b, c, d, e, f, g, hh, a, kw[i + 7]);
    }
    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
    h[5] += f;
    h[6] += g;
    h[7] += hh;
}

/*@ requires \valid_read(p + (0 .. 3));
    assigns \nothing; */
static inline uint32_t load_be32(const uint8_t *p)
{
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
}

/* kw[i] = K[i] + W[i] for the message schedule W of a block whose i-th word LOAD(i) reads. The words go straight
 * into a window of sixteen locals, renamed rather than moved over sixteen steps a round: the window stays in
 * registers, where a window in memory costs four loads and a store a step, and the words a store and a load each
 * before the first. */
#define SCHEDULE(LOAD)                                                                                                 \
    uint32_t w0 = LOAD(0), w1 = LOAD(1), w2 = LOAD(2), w3 = LOAD(3), w4 = LOAD(4), w5 = LOAD(5), w6 = LOAD(6);       \
    uint32_t w7 = LOAD(7), w8 = LOAD(8), w9 = LOAD(9), w10 = LOAD(10), w11 = LOAD(11), w12 = LOAD(12);               \
    uint32_t w13 = LOAD(13), w14 = LOAD(14), w15 = LOAD(15);                                                          \
    schedule_window(kw, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15)

/*@ requires \valid(kw + (0 .. 63));
    assigns kw[0 .. 63]; */
static inline __attribute__((always_inline)) void schedule_window(uint32_t kw[64], uint32_t w0, uint32_t w1,
    uint32_t w2, uint32_t w3, uint32_t w4, uint32_t w5, uint32_t w6, uint32_t w7, uint32_t w8, uint32_t w9,
    uint32_t w10, uint32_t w11, uint32_t w12, uint32_t w13, uint32_t w14, uint32_t w15)
{
    kw[0] = K[0] + w0;
    kw[1] = K[1] + w1;
    kw[2] = K[2] + w2;
    kw[3] = K[3] + w3;
    kw[4] = K[4] + w4;
    kw[5] = K[5] + w5;
    kw[6] = K[6] + w6;
    kw[7] = K[7] + w7;
    kw[8] = K[8] + w8;
    kw[9] = K[9] + w9;
    kw[10] = K[10] + w10;
    kw[11] = K[11] + w11;
    kw[12] = K[12] + w12;
    kw[13] = K[13] + w13;
    kw[14] = K[14] + w14;
    kw[15] = K[15] + w15;
    /* After each step, the window is pinned where it is: otherwise clang 22 hoists the rotations of later steps to the
     * top of the round, and the sixteen words and their rotations no longer fit in the registers. Only RISC-V has the
     * registers to pin all sixteen. */
#if defined(__FRAMAC__) || !defined(__riscv)
#define PIN_WINDOW()
#else
#define PIN_WINDOW()                                                                                                   \
    __asm__("" : "+r"(w0), "+r"(w1), "+r"(w2), "+r"(w3), "+r"(w4), "+r"(w5), "+r"(w6), "+r"(w7), "+r"(w8), "+r"(w9),  \
            "+r"(w10), "+r"(w11), "+r"(w12), "+r"(w13), "+r"(w14), "+r"(w15))
#endif
#define STEP(wj, wj1, wj9, wj14, j)                                                                \
    do                                                                                             \
    {                                                                                              \
        (wj) += SSIG0(wj1) + (wj9) + SSIG1(wj14);                                                  \
        kw[i + (j)] = K[i + (j)] + (wj);                                                           \
        PIN_WINDOW();                                                                              \
    } while (0)
    /*@ loop invariant i == 16 || i == 32 || i == 48 || i == 64;
        loop assigns i, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, kw[16 .. 63];
        loop variant 64 - i; */
    for (int i = 16; i < 64; i += 16)
    {
        STEP(w0, w1, w9, w14, 0);
        STEP(w1, w2, w10, w15, 1);
        STEP(w2, w3, w11, w0, 2);
        STEP(w3, w4, w12, w1, 3);
        STEP(w4, w5, w13, w2, 4);
        STEP(w5, w6, w14, w3, 5);
        STEP(w6, w7, w15, w4, 6);
        STEP(w7, w8, w0, w5, 7);
        STEP(w8, w9, w1, w6, 8);
        STEP(w9, w10, w2, w7, 9);
        STEP(w10, w11, w3, w8, 10);
        STEP(w11, w12, w4, w9, 11);
        STEP(w12, w13, w5, w10, 12);
        STEP(w13, w14, w6, w11, 13);
        STEP(w14, w15, w7, w12, 14);
        STEP(w15, w0, w8, w13, 15);
    }
#undef STEP
#undef PIN_WINDOW
}

/* The schedule of a block given as its sixteen words, as a merkle tree's own nodes are kept. */
/*@ requires \valid(kw + (0 .. 63)) && \valid_read(w + (0 .. 15));
    requires \separated(kw + (0 .. 63), w + (0 .. 15));
    assigns kw[0 .. 63]; */
static void schedule_words(uint32_t kw[64], const uint32_t w[16])
{
#define LOAD_WORD(i) w[i]
    SCHEDULE(LOAD_WORD);
#undef LOAD_WORD
}

/*@ requires \valid(kw + (0 .. 63)) && \valid_read(block + (0 .. 63));
    requires \separated(kw + (0 .. 63), block + (0 .. 63));
    assigns kw[0 .. 63]; */
static void schedule(uint32_t kw[64], const uint8_t block[64])
{
#define LOAD_BE(i) load_be32(block + 4 * (i))
    SCHEDULE(LOAD_BE);
#undef LOAD_BE
}

/*@ requires \valid(h + (0 .. 7)) && \valid_read(block + (0 .. 63));
    requires \separated(h + (0 .. 7), block + (0 .. 63));
    assigns h[0 .. 7]; */
static void compress(uint32_t h[8], const uint8_t block[64])
{
    uint32_t kw[64];
    schedule(kw, block);
    rounds(h, kw);
}

/* The padding block of a 64-byte message, the SSZ pair hash, is a constant: its schedule is
 * computed once. The block is 0x80, then zeros, then the message length in bits, 512, big-endian. */
static const uint8_t PadBlock64[64] = {0x80, [62] = 0x02};
static uint32_t PadKw64[64];
static int PadKw64Ready;

/*@ requires \valid(h + (0 .. 7));
    requires \separated(h + (0 .. 7), PadKw64 + (0 .. 63), &PadKw64Ready);
    assigns h[0 .. 7], PadKw64[0 .. 63], PadKw64Ready; */
static void compress_pad64(uint32_t h[8])
{
    if (!PadKw64Ready)
    {
        schedule(PadKw64, PadBlock64);
        PadKw64Ready = 1;
    }
    rounds(h, PadKw64);
}

/*@ requires \valid_read(data + (0 .. len - 1)) && \valid(output + (0 .. 31));
    requires \separated(output + (0 .. 31), PadKw64 + (0 .. 63), &PadKw64Ready);
    requires \separated(data + (0 .. len - 1), PadKw64 + (0 .. 63), &PadKw64Ready);
    assigns output[0 .. 31], PadKw64[0 .. 63], PadKw64Ready;
    ensures \result == ZKVM_EOK; */
zkvm_status zkvm_sha256(const uint8_t *data, size_t len, uint8_t output[32])
{
    uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    uint64_t bits = (uint64_t)len * 8;

    /*@ loop invariant 0 <= len <= \at(len, Pre);
        loop invariant data == \at(data, Pre) + (\at(len, Pre) - len);
        loop invariant \valid_read(data + (0 .. len - 1));
        loop assigns len, data, h[0 .. 7];
        loop variant len; */
    while (len >= 64)
    {
        compress(h, data);
        data += 64;
        len -= 64;
    }

    if (len == 0 && bits == 512)
        compress_pad64(h);
    else
    {
        uint8_t tail[128] = {0};
        memcpy(tail, data, len);
        tail[len] = 0x80;
        size_t tailLen = len < 56 ? 64 : 128;
        /*@ loop invariant 0 <= i <= 8;
            loop assigns i, tail[0 .. 127];
            loop variant 8 - i; */
        for (int i = 0; i < 8; i++)
            tail[tailLen - 1 - i] = (uint8_t)(bits >> (8 * i));
        compress(h, tail);
        if (tailLen == 128)
            compress(h, tail + 64);
    }

    /*@ loop invariant 0 <= i <= 8;
        loop assigns i, output[0 .. 31];
        loop variant 8 - i; */
    for (int i = 0; i < 8; i++)
    {
        output[4 * i] = (uint8_t)(h[i] >> 24);
        output[4 * i + 1] = (uint8_t)(h[i] >> 16);
        output[4 * i + 2] = (uint8_t)(h[i] >> 8);
        output[4 * i + 3] = (uint8_t)h[i];
    }
    return ZKVM_EOK;
}

static const uint32_t InitialState[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                         0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};

/*@ requires \valid(dst + (0 .. 7)) && \valid_read(src + (0 .. 7));
    requires \separated(dst + (0 .. 7), src + (0 .. 7));
    assigns dst[0 .. 7]; */
static inline void copy8(uint32_t *dst, const uint32_t *src)
{
    /*@ loop invariant 0 <= i <= 8;
        loop assigns i, dst[0 .. 7];
        loop variant 8 - i; */
    for (int i = 0; i < 8; i++)
        dst[i] = src[i];
}

/* The digest, as its eight words, of the 64-byte message whose sixteen words are w. digest may overlap w. */
/*@ requires \valid(digest + (0 .. 7)) && \valid_read(w + (0 .. 15));
    requires \separated(digest + (0 .. 7), PadKw64 + (0 .. 63), &PadKw64Ready);
    requires \separated(w + (0 .. 15), PadKw64 + (0 .. 63), &PadKw64Ready);
    assigns digest[0 .. 7], PadKw64[0 .. 63], PadKw64Ready; */
static void hash_pair_words(uint32_t digest[8], const uint32_t w[16])
{
    uint32_t h[8], kw[64];
    copy8(h, InitialState);
    schedule_words(kw, w);
    rounds(h, kw);
    compress_pad64(h);
    copy8(digest, h);
}

/* SSZ merkleization above the leaves, for a tree of `depth` levels whose level above the leaves has `count` nodes:
 * the `pairs` sibling pairs of `leaves` hash into its first nodes, and `odd`, when `count` is one more, is its last.
 * The level is reduced in `nodes`, a lone last node of a level pairing with that level's root of an all-zero subtree
 * in `zero_hashes`, and the root goes to `root`. Chunks and digests are 32 bytes, big-endian. In between, the nodes
 * are the words of their digests: the schedule of their parent takes them without byte loads. */
/*@ requires 1 <= depth <= 64 && 1 <= count <= 0x1000000;
    requires count == pairs || count == pairs + 1;
    requires \valid_read(leaves + (0 .. 64 * pairs - 1));
    requires count == pairs + 1 ==> \valid_read(odd + (0 .. 31));
    requires \valid(nodes + (0 .. 8 * count - 1));
    requires \valid_read(zero_hashes + (0 .. 32 * depth - 1));
    requires \valid(root + (0 .. 31));
    requires \separated(nodes + (0 .. 8 * count - 1), root + (0 .. 31), PadKw64 + (0 .. 63), &PadKw64Ready);
    requires \separated(leaves + (0 .. 64 * pairs - 1), nodes + (0 .. 8 * count - 1), PadKw64 + (0 .. 63), &PadKw64Ready);
    requires \separated(zero_hashes + (0 .. 32 * depth - 1), PadKw64 + (0 .. 63), &PadKw64Ready);
    assigns nodes[0 .. 8 * count - 1], root[0 .. 31], PadKw64[0 .. 63], PadKw64Ready; */
void airbender_sha256_tree(const uint8_t *leaves, uint32_t pairs, const uint8_t *odd, uint32_t *nodes, uint32_t count,
                           uint32_t depth, const uint8_t *zero_hashes, uint8_t root[32])
{
    uint32_t h[8];
    /*@ loop invariant 0 <= i <= pairs;
        loop assigns i, h[0 .. 7], nodes[0 .. 8 * pairs - 1], PadKw64[0 .. 63], PadKw64Ready;
        loop variant pairs - i; */
    for (uint32_t i = 0; i < pairs; i++)
    {
        copy8(h, InitialState);
        compress(h, leaves + 64 * i);
        compress_pad64(h);
        copy8(nodes + 8 * i, h);
    }
    if (count > pairs)
    {
        /*@ loop invariant 0 <= j <= 8;
            loop assigns j, nodes[8 * pairs .. 8 * pairs + 7];
            loop variant 8 - j; */
        for (int j = 0; j < 8; j++)
            nodes[8 * pairs + j] = load_be32(odd + 4 * j);
    }

    /*@ loop invariant 1 <= level <= depth;
        loop invariant 1 <= count <= \at(count, Pre);
        loop assigns level, count, nodes[0 .. 8 * \at(count, Pre) - 1], PadKw64[0 .. 63], PadKw64Ready;
        loop variant depth - level; */
    for (uint32_t level = 1; level < depth; level++)
    {
        uint32_t parents = count / 2;
        /*@ loop invariant 0 <= i <= parents;
            loop assigns i, nodes[0 .. 8 * \at(count, Pre) - 1], PadKw64[0 .. 63], PadKw64Ready;
            loop variant parents - i; */
        for (uint32_t i = 0; i < parents; i++)
            hash_pair_words(nodes + 8 * i, nodes + 16 * i);
        if (count % 2 == 1)
        {
            uint32_t w[16];
            copy8(w, nodes + 8 * (count - 1));
            /*@ loop invariant 0 <= j <= 8;
                loop assigns j, w[8 .. 15];
                loop variant 8 - j; */
            for (int j = 0; j < 8; j++)
                w[8 + j] = load_be32(zero_hashes + 32 * level + 4 * j);
            hash_pair_words(nodes + 8 * parents, w);
            parents++;
        }
        count = parents;
    }

    /*@ loop invariant 0 <= j <= 8;
        loop assigns j, root[0 .. 31];
        loop variant 8 - j; */
    for (int j = 0; j < 8; j++)
    {
        root[4 * j] = (uint8_t)(nodes[j] >> 24);
        root[4 * j + 1] = (uint8_t)(nodes[j] >> 16);
        root[4 * j + 2] = (uint8_t)(nodes[j] >> 8);
        root[4 * j + 3] = (uint8_t)nodes[j];
    }
}
