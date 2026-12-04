/* The 64-bit division of src/udivdi3.c against the compiler's, on the edges of every path and on random operands of
   every size of dividend and divisor. WP proves it free of undefined behaviour (verify/run_wp.sh); this checks what
   it computes. */
#include <stdint.h>
#include <stdio.h>

#include "../../src/udivdi3.c"

static uint64_t State = 0x9e3779b97f4a7c15ull;

static uint64_t next(void)
{
    State ^= State << 13;
    State ^= State >> 7;
    State ^= State << 17;
    return State;
}

static int check(uint64_t u, uint64_t v)
{
    uint64_t q = __wrap___udivdi3(u, v), r = __wrap___umoddi3(u, v);
    if (q == u / v && r == u % v)
        return 0;
    printf("division: %llu / %llu gave %llu rem %llu\n", (unsigned long long)u, (unsigned long long)v,
           (unsigned long long)q, (unsigned long long)r);
    return 1;
}

int main(void)
{
    static const uint64_t edges[] = {0, 1, 2, 3, 0xffff, 0x10000, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000ull,
                                     0x100000001ull, 0x7fffffffffffffffull, 0x8000000000000000ull, 0xffffffff00000000ull,
                                     0xfffffffeffffffffull, 0xffffffffffffffffull};
    int fail = 0;
    enum { Edges = sizeof edges / sizeof edges[0] };
    for (int i = 0; i < Edges; i++)
        for (int j = 0; j < Edges; j++)
            if (edges[j])
                fail |= check(edges[i], edges[j]);
    for (long k = 0; k < 20000000; k++)
    {
        /* Each size of each operand, from a bit to 64. */
        uint64_t u = next() >> (next() & 63), v = next() >> (next() & 63);
        if (v)
            fail |= check(u, v);
    }
    puts(fail ? "Division: FAILED" : "Division against the compiler's: passed");
    return fail;
}
