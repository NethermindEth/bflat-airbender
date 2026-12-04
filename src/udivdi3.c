/*
 * 64-bit unsigned division for RV32IM, which the manifest wraps __udivdi3 and __umoddi3 onto on Airbender. Its own
 * file, so that WP proves it on its own (verify/files.txt); the bit facts it rests on are CBMC's
 * (verify/cbmc/udivdi3_bits.c), and tests/platform/division.c checks the quotients against the compiler's.
 */
#include <stdint.h>

/* 64-bit unsigned division for RV32IM: the compiler-rt routine shifts and subtracts a bit at a time, some
 * 29 instructions for each bit of the quotient. These divide by 16-bit digits with divu (Hacker's Delight,
 * divlu and its 64-by-64 form). The manifest wraps __udivdi3 and __umoddi3 onto them. */
/*@ requires x != 0;
    assigns \nothing;
    ensures zeros_bound: \result <= 31;
    ensures normalized: (uint32_t)(x << \result) >= 0x80000000; */
static inline __attribute__((always_inline)) uint32_t leading_zeros(uint32_t x)
{
    uint32_t n = 0;
    if (x <= 0x0000ffffu) { n += 16; x <<= 16; }
    if (x <= 0x00ffffffu) { n += 8; x <<= 8; }
    if (x <= 0x0fffffffu) { n += 4; x <<= 4; }
    if (x <= 0x3fffffffu) { n += 2; x <<= 2; }
    if (x <= 0x7fffffffu) { n += 1; }
    return n;
}
/* (u1:u0) / v for u1 < v; the remainder to *r. */
/*@ requires v != 0 && \valid(r);
    assigns *r; */
static inline __attribute__((always_inline)) uint32_t divide_64_by_32(uint32_t u1, uint32_t u0, uint32_t v, uint32_t *r)
{
    const uint32_t b = 65536;
    uint32_t s = leading_zeros(v);
    v <<= s;
    uint32_t vn1 = v >> 16, vn0 = v & 0xffff;
    /* v normalized has its top bit, so its top half is not 0 (verify/cbmc/udivdi3_bits.c). */
    //@ assert divisor_top: vn1 != 0;
    uint32_t un32 = s ? (u1 << s) | (u0 >> (32 - s)) : u1;
    uint32_t un10 = u0 << s;
    uint32_t un1 = un10 >> 16, un0 = un10 & 0xffff;
    uint32_t q1 = un32 / vn1, rhat = un32 - q1 * vn1;
    /*@ loop assigns q1, rhat;
        loop variant q1; */
    while (q1 >= b || q1 * vn0 > b * rhat + un1)
    {
        q1--;
        rhat += vn1;
        if (rhat >= b)
            break;
    }
    uint32_t un21 = un32 * b + un1 - q1 * v;
    uint32_t q0 = un21 / vn1;
    rhat = un21 - q0 * vn1;
    /*@ loop assigns q0, rhat;
        loop variant q0; */
    while (q0 >= b || q0 * vn0 > b * rhat + un0)
    {
        q0--;
        rhat += vn1;
        if (rhat >= b)
            break;
    }
    *r = (un21 * b + un0 - q0 * v) >> s;
    return q1 * b + q0;
}
/*@ requires v != 0 && \valid(rem);
    assigns *rem; */
static inline __attribute__((always_inline)) uint64_t divide_64(uint64_t u, uint64_t v, uint64_t *rem)
{
    uint32_t u1 = (uint32_t)(u >> 32), u0 = (uint32_t)u, v1 = (uint32_t)(v >> 32), v0 = (uint32_t)v, r;
    if (v1 == 0)
    {
        /* v is not 0, and its top word is (verify/cbmc/udivdi3_bits.c). */
        //@ assert low_word: v0 != 0;
        if (u1 == 0)
        {
            uint32_t q = u0 / v0;
            *rem = u0 - q * v0;
            return q;
        }
        uint32_t q1 = 0;
        if (u1 >= v0)
        {
            q1 = u1 / v0;
            u1 -= q1 * v0;
        }
        uint32_t q0 = divide_64_by_32(u1, u0, v0, &r);
        *rem = r;
        return ((uint64_t)q1 << 32) | q0;
    }
    uint32_t n = leading_zeros(v1);
    uint32_t vn = (uint32_t)((v << n) >> 32);
    /* v's top word, normalized, is the top of v shifted: not 0 (verify/cbmc/udivdi3_bits.c). */
    //@ assert top_normalized: vn != 0;
    uint64_t half = u >> 1;
    uint32_t q1 = divide_64_by_32((uint32_t)(half >> 32), (uint32_t)half, vn, &r);
    uint64_t q = ((uint64_t)q1 << n) >> 31;
    if (q != 0)
        q--;
    uint64_t left = u - q * v;
    if (left >= v)
    {
        q++;
        left -= v;
    }
    *rem = left;
    return q;
}
/* A division by 0 is undefined before it is ever called. */
/*@ requires v != 0;
    assigns \nothing; */
uint64_t __wrap___udivdi3(uint64_t u, uint64_t v)
{
    uint64_t r;
    return divide_64(u, v, &r);
}
/*@ requires v != 0;
    assigns \nothing; */
uint64_t __wrap___umoddi3(uint64_t u, uint64_t v)
{
    uint64_t r;
    divide_64(u, v, &r);
    return r;
}
