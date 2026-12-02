/*
 * Montgomery arithmetic on the u256 delegation (see mont.h).
 *
 * The delegation reads both operands from RAM, so nothing here takes an operand from a constant:
 * scratch values are static (RAM) and contexts are filled at run time.
 */
#include "mont.h"

/* The scratch of the functions below, in RAM as the delegation needs it. At file scope rather than static in each
   function, so that their contracts can name what they write. */
static u256d OnePlain;
static u256d PowTable[16], PowAcc;
static u256d InitX, InitT, InitU, InitTwo;

void mont_to(u256d *r, const u256d *a, const mont_ctx *ctx)
{
    mont_mul(r, a, &ctx->r2, ctx);
}

/*@ requires \valid(r) && \valid_read(a) && mont_ctx_ok(ctx) && (r == a || \separated(r, a));
    requires \separated(r, &ctx->n, &ctx->ninv, &ctx->t, &ctx->hi);
    requires \separated(a, &ctx->t, &ctx->hi);
    requires \separated(&OnePlain, r) && \separated(&OnePlain, a) && \separated(&OnePlain, ctx);
    assigns *r, ctx->t, ctx->hi, OnePlain; */
void mont_from(u256d *r, const u256d *a, const mont_ctx *ctx)
{
    OnePlain = (u256d){{1}};
    mont_mul(r, a, &OnePlain, ctx);
}

/* By 4-bit windows from the top non-zero one. */
/*@ requires \valid(r) && \valid_read(a) && \valid_read(e) && mont_ctx_ok(ctx);
    requires \separated(r, ctx) && \separated(a, &ctx->t, &ctx->hi);
    requires \separated(PowTable + (0 .. 15), &PowAcc, r, a, e, ctx);
    assigns *r, ctx->t, ctx->hi, PowTable[0 .. 15], PowAcc; */
void mont_pow(u256d *r, const u256d *a, const u256d *e, const mont_ctx *ctx)
{
    PowTable[0] = ctx->one;
    PowTable[1] = *a;
    /*@ loop invariant 2 <= i <= 16;
        loop assigns i, PowTable[2 .. 15], ctx->t, ctx->hi;
        loop variant 16 - i; */
    for (int i = 2; i < 16; i++)
        mont_mul(&PowTable[i], &PowTable[i - 1], a, ctx);

    int window = 63;
    /*@ loop invariant 0 <= window <= 63;
        loop assigns window;
        loop variant window; */
    while (window > 0 && ((e->w[window / 8] >> (4 * (window % 8))) & 15) == 0)
        window--;
    PowAcc = PowTable[(e->w[window / 8] >> (4 * (window % 8))) & 15];
    /*@ loop invariant -1 <= window <= 62;
        loop assigns window, PowAcc, ctx->t, ctx->hi;
        loop variant window; */
    for (window--; window >= 0; window--)
    {
        /*@ loop invariant 0 <= s <= 4;
            loop assigns s, PowAcc, ctx->t, ctx->hi;
            loop variant 4 - s; */
        for (int s = 0; s < 4; s++)
            mont_mul(&PowAcc, &PowAcc, &PowAcc, ctx);
        uint32_t bits = (e->w[window / 8] >> (4 * (window % 8))) & 15;
        if (bits)
            mont_mul(&PowAcc, &PowAcc, &PowTable[bits], ctx);
    }
    *r = PowAcc;
}

/* The termination of the loop that finds R mod n is not proved (see there). */
/*@ requires \valid(ctx) && \valid_read(n + (0 .. 7)) && \separated(ctx, n + (0 .. 7));
    requires \separated(&InitX, &InitT, &InitU, &InitTwo, ctx, n + (0 .. 7));
    terminates \false;
    assigns *ctx, InitX, InitT, InitU, InitTwo; */
void mont_init(mont_ctx *ctx, const uint32_t n[8])
{
    /*@ loop invariant 0 <= i <= 8;
        loop assigns i, ctx->n.w[0 .. 7];
        loop variant 8 - i; */
    for (int i = 0; i < 8; i++)
        ctx->n.w[i] = n[i];

    /* n^-1 mod R by Newton: n is its own inverse mod 8, and each step doubles the bits. */
    InitX = ctx->n;
    /*@ loop invariant 0 <= step <= 7;
        loop assigns step, InitT, InitTwo, InitX;
        loop variant 7 - step; */
    for (int step = 0; step < 7; step++)
    {
        InitT = ctx->n;
        u256_op(&InitT, &InitX, U256_MUL_LOW);
        InitTwo = (u256d){{2}};
        u256_op(&InitTwo, &InitT, U256_SUB);
        u256_op(&InitX, &InitTwo, U256_MUL_LOW);
    }
    ctx->ninv = InitX;

    /* R mod n = (R - n) mod n. */
    InitU = (u256d){{0}};
    u256_op(&InitU, &ctx->n, U256_SUB);
    /* Each round takes n off u, which stays below 2^256: at most 2^256 / n rounds, a bound the contract of the
       delegation does not give, so no variant. */
    /*@ loop assigns InitT, InitU; */
    for (;;)
    {
        InitT = InitU;
        if (u256_op(&InitT, &ctx->n, U256_SUB))
            break;
        InitU = InitT;
    }
    ctx->one = InitU;

    /* R^2 mod n: double R mod n 256 times. */
    /*@ loop invariant 0 <= i <= 256;
        loop assigns i, InitT, InitU, ctx->t;
        loop variant 256 - i; */
    for (int i = 0; i < 256; i++)
    {
        InitT = InitU;
        uint32_t wrapped = u256_op(&InitU, &InitT, U256_ADD);
        mont_reduce_once(&InitU, wrapped, ctx);
    }
    ctx->r2 = InitU;
}
