/*
 * CBMC proofs of the bit facts that the WP proof of modexp.c takes as given (verify/modexp.opts leaves them out).
 *
 * The provers of WP do not relate a mask, an or or a shift to magnitude. CBMC decides each fact bit-precisely, for
 * every value of the operands' C types, which cover every value the lemma is applied to:
 *
 *   or_lower_bound     (a | b) >= a and >= b, for a and b below 2^64
 *   top_half_nonzero   (0xffff0000 & d) != 0, for 2^31 <= d < 2^32 (divisor >> 16 != 0)
 *   asr32_sign         (t >> 32) == (t < 0 ? -1 : 0), for -2^32 <= t < 2^32 (the borrow of algorithm D)
 *   normalized         (uint32_t)(x << clz(x)) >= 2^31, for x != 0 (the ensures of norm_shift)
 *
 * Each harness takes the variables nondeterministically and asserts the conclusion under the hypotheses.
 * Run: verify/run_cbmc.sh.
 */
#include <stdint.h>

uint32_t nondet_u32(void);
uint64_t nondet_u64(void);
int64_t nondet_i64(void);

void harness_or_lower_bound(void)
{
    uint64_t a = nondet_u64(), b = nondet_u64();
    __CPROVER_assert((a | b) >= a && (a | b) >= b, "or_lower_bound");
}

void harness_top_half_nonzero(void)
{
    uint32_t d = nondet_u32();
    __CPROVER_assume(d >= 0x80000000u);
    __CPROVER_assert((0xffff0000u & d) != 0, "top_half_nonzero");
}

void harness_asr32_sign(void)
{
    int64_t t = nondet_i64();
    __CPROVER_assume(t >= -(int64_t)0x100000000 && t <= 0xffffffff);
    /* An arithmetic shift, as clang compiles >> of a negative int64_t for riscv32. */
    __CPROVER_assert((t >> 32) == (t < 0 ? -1 : 0), "asr32_sign");
}

void harness_normalized(void)
{
    uint32_t x = nondet_u32();
    __CPROVER_assume(x != 0);
    unsigned s = (unsigned)__builtin_clz(x);
    __CPROVER_assert(s <= 31 && (uint32_t)(x << s) >= 0x80000000u, "normalized");
}
