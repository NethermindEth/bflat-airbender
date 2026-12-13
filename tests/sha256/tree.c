/*
 * airbender_sha256_tree on the host against the merkleization it stands for, built from zkvm_sha256 a pair at a time:
 * every shape of tree up to 33 leaves and depth 7, with and without a lone last leaf the caller hashed, and the
 * one-block and padding paths of zkvm_sha256 against FIPS 180-4 vectors.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../src/sha256.c"

static int Failures;

static void check(int ok, const char *name, unsigned a, unsigned b)
{
    if (!ok)
    {
        printf("FAIL %s (%u, %u)\n", name, a, b);
        Failures++;
    }
}

static void hash_pair(const uint8_t left[32], const uint8_t right[32], uint8_t out[32])
{
    uint8_t block[64];
    memcpy(block, left, 32);
    memcpy(block + 32, right, 32);
    zkvm_sha256(block, 64, out);
}

static uint8_t ZeroHashes[64][32];

/* The root of `n` chunks in a tree of `depth` levels, padded with zero chunks, level by level. */
static void reference(const uint8_t *chunks, uint32_t n, uint32_t depth, uint8_t root[32])
{
    uint8_t level[64][32];
    memcpy(level, chunks, 32 * n);
    for (uint32_t d = 0; d < depth; d++)
    {
        uint32_t parents = (n + 1) / 2;
        for (uint32_t i = 0; i < parents; i++)
            hash_pair(level[2 * i], 2 * i + 1 < n ? level[2 * i + 1] : ZeroHashes[d], level[i]);
        n = parents;
    }
    memcpy(root, level[0], 32);
}

static void hex(const char *s, uint8_t *out)
{
    for (size_t i = 0; s[2 * i]; i++)
        sscanf(s + 2 * i, "%2hhx", out + i);
}

int main(void)
{
    /* The zero hash of level d + 1 is the pair hash of two of level d. */
    memset(ZeroHashes[0], 0, 32);
    for (int d = 0; d < 63; d++)
        hash_pair(ZeroHashes[d], ZeroHashes[d], ZeroHashes[d + 1]);

    uint8_t expected[32], actual[32];
    hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", expected);
    zkvm_sha256((const uint8_t *)"abc", 3, actual);
    check(!memcmp(actual, expected, 32), "sha256 abc", 3, 0);
    hex("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1", expected);
    zkvm_sha256((const uint8_t *)"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", 56, actual);
    check(!memcmp(actual, expected, 32), "sha256 two blocks", 56, 0);
    hex("f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b", expected);
    check(!memcmp(ZeroHashes[1], expected, 32), "sha256 of 64 zero bytes", 64, 0);

    uint8_t chunks[33][32];
    srand(1);
    for (size_t i = 0; i < sizeof(chunks); i++)
        ((uint8_t *)chunks)[i] = (uint8_t)rand();

    for (uint32_t n = 2; n <= 33; n++)
        for (uint32_t depth = 1; depth <= 7; depth++)
        {
            if ((1u << depth) < n)
                continue;
            reference(&chunks[0][0], n, depth, expected);

            /* As the merkleizer calls it: the leaf pairs, and a lone last leaf hashed with a zero chunk. */
            uint32_t pairs = n / 2, count = (n + 1) / 2;
            uint8_t odd[32];
            if (n % 2 == 1)
                hash_pair(chunks[n - 1], ZeroHashes[0], odd);
            uint32_t nodes[8 * 17];
            memset(actual, 0, 32);
            airbender_sha256_tree(&chunks[0][0], pairs, odd, nodes, count, depth, &ZeroHashes[0][0], actual);
            check(!memcmp(actual, expected, 32), "tree", n, depth);
        }

    printf("%s\n", Failures ? "sha256 tree: FAILED" : "sha256 tree: ok");
    return Failures != 0;
}
