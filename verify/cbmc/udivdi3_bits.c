/*
 * CBMC proofs of the bit facts that the WP proof of udivdi3.c takes as given (verify/udivdi3.opts leaves them out),
 * for every value:
 *
 *   zeros_bound, normalized   leading_zeros(x) <= 31 and x << leading_zeros(x) has its top bit, for x != 0
 *   top_normalized            for v of 2^32 or more, the top word of v shifted by the leading zeros of that word
 *                             is not 0 (the divisor divide_64 hands divide_64_by_32)
 *   divisor_top               v << leading_zeros(v) has a top half other than 0, for v != 0
 *   low_word                  v != 0 below 2^32 has a low word other than 0
 *
 * The harnesses call the functions of the source themselves, so the facts are of its code. Run: verify/run_cbmc.sh.
 */
#include "../../src/udivdi3.c"

uint32_t nondet_u32(void);
uint64_t nondet_u64(void);

void harness_leading_zeros(void)
{
    uint32_t x = nondet_u32();
    __CPROVER_assume(x != 0);
    uint32_t n = leading_zeros(x);
    __CPROVER_assert(n <= 31 && (uint32_t)(x << n) >= 0x80000000u, "zeros_bound, normalized");
}

void harness_top_normalized(void)
{
    uint64_t v = nondet_u64();
    __CPROVER_assume(v >> 32 != 0);
    uint32_t n = leading_zeros((uint32_t)(v >> 32));
    __CPROVER_assert((uint32_t)((v << n) >> 32) != 0, "top_normalized");
}

void harness_divisor_top(void)
{
    uint32_t v = nondet_u32();
    __CPROVER_assume(v != 0);
    uint32_t s = leading_zeros(v);
    v <<= s;
    __CPROVER_assert(v >> 16 != 0, "divisor_top");
}

void harness_low_word(void)
{
    uint64_t v = nondet_u64();
    __CPROVER_assume(v != 0 && (uint32_t)(v >> 32) == 0);
    __CPROVER_assert((uint32_t)v != 0, "low_word");
}
