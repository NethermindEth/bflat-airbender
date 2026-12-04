/*
 * Montgomery arithmetic modulo an odd 256-bit modulus on the u256 delegation, R = 2^256.
 * Values are little-endian u256d; everything but mont_init is a handful of delegations.
 */
#ifndef AIRBENDER_MONT_H
#define AIRBENDER_MONT_H

#include "u256.h"

typedef struct
{
    u256d n;      /* the modulus, odd */
    u256d ninv;   /* n^-1 mod R */
    u256d r2;     /* R^2 mod n, to enter the domain */
    u256d one;    /* R mod n, the domain's 1 */
    /* Scratch of the inline operations below, where the delegation reads its operands. In the context, each is an
       offset from a pointer already in a register rather than an address formed again at every use. */
    u256d t, hi;
} mont_ctx;

/* Fills ctx for the modulus n (little-endian words). */
void mont_init(mont_ctx *ctx, const uint32_t n[8]);

/* Inline: a call and its return cost as much as the operation's own glue. Copies go through the
   delegation too (MEMCOPY), one instruction instead of sixteen. */
#define MONT_INLINE static inline __attribute__((always_inline))

/* The context's scratch: contexts live in RAM and are written only here and by mont_init, while the operations
   take them as const. */
/*@ assigns \nothing;
    ensures \result == &ctx->t; */
MONT_INLINE u256d *mont_t(const mont_ctx *ctx)
{
    return (u256d *)&ctx->t;
}

/*@ assigns \nothing;
    ensures \result == &ctx->hi; */
MONT_INLINE u256d *mont_hi(const mont_ctx *ctx)
{
    return (u256d *)&ctx->hi;
}

/*@ // A context the operations read, and whose scratch, t and hi, they write through the const pointer they take.
    predicate mont_ctx_ok(mont_ctx *ctx) =
        \valid_read(ctx) && \valid((u256d *)&ctx->t) && \valid((u256d *)&ctx->hi);
*/

/* *v -= n when that does not borrow, or unconditionally when `wrapped` says *v overflowed. */
/*@ requires \valid(v) && mont_ctx_ok(ctx) && \separated(v, &ctx->n, &ctx->t);
    assigns *v, ctx->t; */
MONT_INLINE void mont_reduce_once(u256d *v, uint32_t wrapped, const mont_ctx *ctx)
{
    if (wrapped)
    {
        u256_op(v, &ctx->n, U256_SUB);
        return;
    }
    /* A top word below the modulus' settles it without the trial subtraction. */
    if (v->w[7] < ctx->n.w[7])
        return;
    u256_op(mont_t(ctx), v, U256_MEMCOPY);
    if (!u256_op(mont_t(ctx), &ctx->n, U256_SUB))
        u256_op(v, mont_t(ctx), U256_MEMCOPY);
}

/* r = a * b * R^-1 mod n, for a, b < n. r may alias a or b. */
/* With m = lo(ab) * n^-1 mod R, m*n has the low half of ab, so (ab - mn) / R = hi(ab) - hi(mn): a
   difference in (-n, n) that needs no carry from the low halves. hi(ab) is formed in r itself. */
/*@ requires \valid(r) && \valid_read(a) && \valid_read(b) && mont_ctx_ok(ctx);
    requires (r == a || \separated(r, a)) && (r == b || \separated(r, b)) && (a == b || \separated(a, b));
    requires \separated(r, &ctx->n, &ctx->ninv, &ctx->t, &ctx->hi);
    requires \separated(a, &ctx->t, &ctx->hi) && \separated(b, &ctx->t, &ctx->hi);
    assigns *r, ctx->t, ctx->hi; */
MONT_INLINE void mont_mul(u256d *r, const u256d *a, const u256d *b, const mont_ctx *ctx)
{
    if (r == b && r != a)
    {
        const u256d *t = a;
        a = b;
        b = t;
    }
    /* Now r is a or neither; a square in place needs b in a copy of its own. */
    if (b == r)
    {
        u256_op(mont_hi(ctx), b, U256_MEMCOPY);
        b = mont_hi(ctx);
    }
    u256_op(mont_t(ctx), a, U256_MEMCOPY);
    u256_op(mont_t(ctx), b, U256_MUL_LOW);
    u256_op(mont_t(ctx), &ctx->ninv, U256_MUL_LOW);
    u256_op(mont_t(ctx), &ctx->n, U256_MUL_HIGH);
    if (r != a)
        u256_op(r, a, U256_MEMCOPY);
    u256_op(r, b, U256_MUL_HIGH);
    /* A borrow leaves 1 in x12, which is U256_ADD, so the addition takes the flag as its operation. */
    uint32_t borrow = u256_op(r, mont_t(ctx), U256_SUB);
    if (borrow)
        u256_op(r, &ctx->n, borrow);
}

/* r = a^2, mont_mul of a by itself: its contract asks no more of the two operands than that each is the other, which
   a pointer that may be one of several places (a hint or a value of its own) meets without telling which. r may be a. */
/*@ requires \valid(r) && \valid_read(a) && mont_ctx_ok(ctx);
    requires r == a || \separated(r, a);
    requires \separated(r, &ctx->n, &ctx->ninv, &ctx->t, &ctx->hi);
    requires \separated(a, &ctx->t, &ctx->hi);
    assigns *r, ctx->t, ctx->hi; */
MONT_INLINE void mont_sqr(u256d *r, const u256d *a, const mont_ctx *ctx)
{
    /* As mont_mul with b = a: a square in place needs a copy. */
    const u256d *b = a;
    if (r == a)
    {
        u256_op(mont_hi(ctx), a, U256_MEMCOPY);
        b = mont_hi(ctx);
    }
    u256_op(mont_t(ctx), a, U256_MEMCOPY);
    u256_op(mont_t(ctx), b, U256_MUL_LOW);
    u256_op(mont_t(ctx), &ctx->ninv, U256_MUL_LOW);
    u256_op(mont_t(ctx), &ctx->n, U256_MUL_HIGH);
    if (r != a)
        u256_op(r, a, U256_MEMCOPY);
    u256_op(r, b, U256_MUL_HIGH);
    uint32_t borrow = u256_op(r, mont_t(ctx), U256_SUB);
    if (borrow)
        u256_op(r, &ctx->n, borrow);
}

/* r = a + b mod n and r = a - b mod n, for a, b < n. r may alias a or b. */
/*@ requires \valid(r) && \valid_read(a) && \valid_read(b) && mont_ctx_ok(ctx);
    requires (r == a || \separated(r, a)) && (r == b || \separated(r, b)) && (a == b || \separated(a, b));
    requires \separated(r, &ctx->n, &ctx->ninv, &ctx->t, &ctx->hi);
    requires \separated(a, &ctx->t, &ctx->hi) && \separated(b, &ctx->t, &ctx->hi);
    assigns *r, ctx->t, ctx->hi; */
MONT_INLINE void mont_add(u256d *r, const u256d *a, const u256d *b, const mont_ctx *ctx)
{
    if (r == b)
    {
        const u256d *t = a;
        a = b;
        b = t;
    }
    if (r == b)
    {
        /* r = 2r: the delegation's operands must differ. */
        u256_op(mont_hi(ctx), b, U256_MEMCOPY);
        b = mont_hi(ctx);
    }
    if (r != a)
        u256_op(r, a, U256_MEMCOPY);
    uint32_t wrapped = u256_op(r, b, U256_ADD);
    mont_reduce_once(r, wrapped, ctx);
}

/*@ requires \valid(r) && \valid_read(a) && \valid_read(b) && mont_ctx_ok(ctx);
    requires (r == a || \separated(r, a)) && (r == b || \separated(r, b)) && (a == b || \separated(a, b));
    requires \separated(r, &ctx->n, &ctx->ninv, &ctx->t, &ctx->hi);
    requires \separated(a, &ctx->t, &ctx->hi) && \separated(b, &ctx->t, &ctx->hi);
    assigns *r, ctx->hi; */
MONT_INLINE void mont_sub(u256d *r, const u256d *a, const u256d *b, const mont_ctx *ctx)
{
    if (r == b)
    {
        u256_op(mont_hi(ctx), b, U256_MEMCOPY);
        b = mont_hi(ctx);
    }
    if (r != a)
        u256_op(r, a, U256_MEMCOPY);
    uint32_t borrow = u256_op(r, b, U256_SUB);
    if (borrow)
        u256_op(r, &ctx->n, borrow);
}

/* Into the domain (a < n) and out of it. */
/*@ requires \valid(r) && \valid_read(a) && mont_ctx_ok(ctx) && (r == a || \separated(r, a));
    requires \separated(r, &ctx->n, &ctx->ninv, &ctx->r2, &ctx->t, &ctx->hi);
    requires \separated(a, &ctx->r2, &ctx->t, &ctx->hi);
    assigns *r, ctx->t, ctx->hi; */
void mont_to(u256d *r, const u256d *a, const mont_ctx *ctx);
void mont_from(u256d *r, const u256d *a, const mont_ctx *ctx);

/* r = a^e in the domain; e is a plain 256-bit exponent. r may alias a. */
void mont_pow(u256d *r, const u256d *a, const u256d *e, const mont_ctx *ctx);

#endif
