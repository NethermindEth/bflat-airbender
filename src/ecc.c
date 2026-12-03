/*
 * secp256k1 public-key recovery and secp256r1 (P-256) verification.
 *
 * Field and scalar arithmetic is Montgomery arithmetic on the u256 delegation (mont.c); field
 * elements live in the Montgomery domain from input decoding to output encoding. Points are
 * Jacobian; the double-scalar product u1*G + u2*Q is computed with Shamir's trick. Nothing here is
 * constant time: a zkVM guest has no side channel.
 */
#include "mont.h"
#include "zkvm.h"

typedef struct
{
    mont_ctx p;
    mont_ctx n;
    u256d a;  /* Montgomery form */
    u256d b;  /* Montgomery form */
    u256d gx; /* Montgomery form */
    u256d gy; /* Montgomery form */
    int a_is_zero;
} curve;

typedef struct
{
    u256d x, y, z; /* Montgomery form; z == 0 is the point at infinity */
} jpoint;

static void from_be(u256d *r, const uint8_t in[32])
{
    if (((uintptr_t)in & 3) == 0)
    {
        const uint32_t *w = (const uint32_t *)in;
#ifndef __FRAMAC__
#pragma clang loop unroll(full)
#endif
        for (int i = 0; i < 8; i++)
            r->w[i] = rev8(w[7 - i]);
        return;
    }
    for (int i = 0; i < 8; i++)
        r->w[i] = ((uint32_t)in[31 - 4 * i - 3] << 24) | ((uint32_t)in[31 - 4 * i - 2] << 16) |
                  ((uint32_t)in[31 - 4 * i - 1] << 8) | in[31 - 4 * i];
}

static void to_be(uint8_t out[32], const u256d *a)
{
    for (int i = 0; i < 8; i++)
    {
        out[31 - 4 * i] = (uint8_t)a->w[i];
        out[31 - 4 * i - 1] = (uint8_t)(a->w[i] >> 8);
        out[31 - 4 * i - 2] = (uint8_t)(a->w[i] >> 16);
        out[31 - 4 * i - 3] = (uint8_t)(a->w[i] >> 24);
    }
}

static int is_zero(const u256d *a)
{
    uint32_t acc = 0;
    for (int i = 0; i < 8; i++)
        acc |= a->w[i];
    return acc == 0;
}

static int equal(const u256d *a, const u256d *b)
{
    uint32_t acc = 0;
    for (int i = 0; i < 8; i++)
        acc |= a->w[i] ^ b->w[i];
    return acc == 0;
}

/* a < b as plain integers. */
static int less(const u256d *a, const u256d *b)
{
    for (int i = 7; i >= 0; i--)
        if (a->w[i] != b->w[i])
            return a->w[i] < b->w[i];
    return 0;
}

#define MUL(r, x, y) mont_mul((r), (x), (y), f)
#define SQR(r, x) mont_sqr((r), (x), f)
#define ADD(r, x, y) mont_add((r), (x), (y), f)
#define SUB(r, x, y) mont_sub((r), (x), (y), f)

static void jdouble(jpoint *r, const jpoint *p, const curve *cv)
{
    const mont_ctx *f = &cv->p;
    if (is_zero(&p->z) || is_zero(&p->y))
    {
        memset(r, 0, sizeof(*r)); /* infinity, whole: the callers' merged states read x and y */
        return;
    }
    u256d xx, yy, yyyy, zz, s, m, t, x3, y3, z3;
    SQR(&xx, &p->x);
    SQR(&yy, &p->y);
    SQR(&yyyy, &yy);
    SQR(&zz, &p->z);

    MUL(&s, &p->x, &yy);
    ADD(&s, &s, &s);
    ADD(&s, &s, &s);

    ADD(&m, &xx, &xx);
    ADD(&m, &m, &xx);
    if (!cv->a_is_zero)
    {
        SQR(&t, &zz);
        MUL(&t, &t, &cv->a);
        ADD(&m, &m, &t);
    }

    SQR(&x3, &m);
    SUB(&x3, &x3, &s);
    SUB(&x3, &x3, &s);

    SUB(&t, &s, &x3);
    MUL(&y3, &m, &t);
    ADD(&t, &yyyy, &yyyy);
    ADD(&t, &t, &t);
    ADD(&t, &t, &t);
    SUB(&y3, &y3, &t);

    MUL(&z3, &p->y, &p->z);
    ADD(&z3, &z3, &z3);

    r->x = x3;
    r->y = y3;
    r->z = z3;
}

static void jadd(jpoint *r, const jpoint *p, const jpoint *q, const curve *cv)
{
    const mont_ctx *f = &cv->p;
    if (is_zero(&p->z))
    {
        *r = *q;
        return;
    }
    if (is_zero(&q->z))
    {
        *r = *p;
        return;
    }
    u256d z1z1, z2z2, u1, u2, s1, s2, h, rr, hh, hhh, v, x3, y3, z3, t;
    SQR(&z1z1, &p->z);
    SQR(&z2z2, &q->z);
    MUL(&u1, &p->x, &z2z2);
    MUL(&u2, &q->x, &z1z1);
    MUL(&t, &q->z, &z2z2);
    MUL(&s1, &p->y, &t);
    MUL(&t, &p->z, &z1z1);
    MUL(&s2, &q->y, &t);

    if (equal(&u1, &u2))
    {
        if (equal(&s1, &s2))
            jdouble(r, p, cv);
        else
            memset(r, 0, sizeof(*r)); /* infinity, whole: the callers' merged states read x and y */
        return;
    }

    SUB(&h, &u2, &u1);
    SUB(&rr, &s2, &s1);
    SQR(&hh, &h);
    MUL(&hhh, &hh, &h);
    MUL(&v, &u1, &hh);

    SQR(&x3, &rr);
    SUB(&x3, &x3, &hhh);
    SUB(&x3, &x3, &v);
    SUB(&x3, &x3, &v);

    SUB(&t, &v, &x3);
    MUL(&y3, &rr, &t);
    MUL(&t, &s1, &hhh);
    SUB(&y3, &y3, &t);

    MUL(&z3, &p->z, &q->z);
    MUL(&z3, &z3, &h);

    r->x = x3;
    r->y = y3;
    r->z = z3;
}

/* u1*G + u2*Q, for plain (non-Montgomery) scalars. */
static void double_mul(jpoint *r, const u256d *u1, const u256d *u2, const jpoint *q, const curve *cv)
{
    jpoint g, gq, acc;
    g.x = cv->gx;
    g.y = cv->gy;
    g.z = cv->p.one;
    jadd(&gq, &g, q, cv);

    /* Infinity, x and y as well: no doubling of it reads them, but no analysis follows which states have z = 0. */
    memset(&acc, 0, sizeof(acc));
    for (int i = 255; i >= 0; i--)
    {
        jdouble(&acc, &acc, cv);
        int b1 = (u1->w[i / 32] >> (i % 32)) & 1;
        int b2 = (u2->w[i / 32] >> (i % 32)) & 1;
        if (b1 && b2)
            jadd(&acc, &acc, &gq, cv);
        else if (b1)
            jadd(&acc, &acc, &g, cv);
        else if (b2)
            jadd(&acc, &acc, q, cv);
    }
    *r = acc;
}

/* Inverse by Fermat; every modulus here is prime. */
static void inverse(u256d *r, const u256d *a, const mont_ctx *m)
{
    static u256d e, two;
    e = m->n;
    two = (u256d){{2}};
    u256_op(&e, &two, U256_SUB);
    mont_pow(r, a, &e, m);
}

/* Affine coordinates, plain. */
static void to_affine(u256d *x, u256d *y, const jpoint *p, const curve *cv)
{
    const mont_ctx *f = &cv->p;
    u256d zinv, zinv2, zinv3;
    inverse(&zinv, &p->z, f);
    SQR(&zinv2, &zinv);
    MUL(&zinv3, &zinv2, &zinv);
    MUL(x, &p->x, &zinv2);
    MUL(y, &p->y, &zinv3);
    mont_from(x, x, f);
    mont_from(y, y, f);
}

typedef struct
{
    uint8_t p[32], n[32], a[32], b[32], gx[32], gy[32];
} curve_params;

static void load_curve(curve *cv, const curve_params *cp)
{
    u256d v;
    uint32_t words[8];
    from_be(&v, cp->p);
    for (int i = 0; i < 8; i++)
        words[i] = v.w[i];
    mont_init(&cv->p, words);
    from_be(&v, cp->n);
    for (int i = 0; i < 8; i++)
        words[i] = v.w[i];
    mont_init(&cv->n, words);
    from_be(&v, cp->a);
    cv->a_is_zero = is_zero(&v);
    mont_to(&cv->a, &v, &cv->p);
    from_be(&v, cp->b);
    mont_to(&cv->b, &v, &cv->p);
    from_be(&v, cp->gx);
    mont_to(&cv->gx, &v, &cv->p);
    from_be(&v, cp->gy);
    mont_to(&cv->gy, &v, &cv->p);
}

static const curve_params K1 = {
    .p = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xfc, 0x2f},
    .n = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
          0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41},
    .a = {0},
    .b = {[31] = 7},
    .gx = {0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07,
           0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98},
    .gy = {0x48, 0x3a, 0xda, 0x77, 0x26, 0xa3, 0xc4, 0x65, 0x5d, 0xa4, 0xfb, 0xfc, 0x0e, 0x11, 0x08, 0xa8,
           0xfd, 0x17, 0xb4, 0x48, 0xa6, 0x85, 0x54, 0x19, 0x9c, 0x47, 0xd0, 0x8f, 0xfb, 0x10, 0xd4, 0xb8},
};

static const curve_params R1 = {
    .p = {0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff},
    .n = {0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xbc, 0xe6, 0xfa, 0xad, 0xa7, 0x17, 0x9e, 0x84, 0xf3, 0xb9, 0xca, 0xc2, 0xfc, 0x63, 0x25, 0x51},
    .a = {0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfc},
    .b = {0x5a, 0xc6, 0x35, 0xd8, 0xaa, 0x3a, 0x93, 0xe7, 0xb3, 0xeb, 0xbd, 0x55, 0x76, 0x98, 0x86, 0xbc,
          0x65, 0x1d, 0x06, 0xb0, 0xcc, 0x53, 0xb0, 0xf6, 0x3b, 0xce, 0x3c, 0x3e, 0x27, 0xd2, 0x60, 0x4b},
    .gx = {0x6b, 0x17, 0xd1, 0xf2, 0xe1, 0x2c, 0x42, 0x47, 0xf8, 0xbc, 0xe6, 0xe5, 0x63, 0xa4, 0x40, 0xf2,
           0x77, 0x03, 0x7d, 0x81, 0x2d, 0xeb, 0x33, 0xa0, 0xf4, 0xa1, 0x39, 0x45, 0xd8, 0x98, 0xc2, 0x96},
    .gy = {0x4f, 0xe3, 0x42, 0xe2, 0xfe, 0x1a, 0x7f, 0x9b, 0x8e, 0xe7, 0xeb, 0x4a, 0x7c, 0x0f, 0x9e, 0x16,
           0x2b, 0xce, 0x33, 0x57, 0x6b, 0x31, 0x5e, 0xce, 0xcb, 0xb6, 0x40, 0x68, 0x37, 0xbf, 0x51, 0xf5},
};

/* The curves, set up once: a context costs a few hundred delegations. */
static curve CurveK1, CurveR1;
static int CurveK1Ready, CurveR1Ready;

static const curve *get_curve(curve *cv, int *ready, const curve_params *cp)
{
    if (!*ready)
    {
        load_curve(cv, cp);
        *ready = 1;
    }
    return cv;
}

static int in_scalar_range(const u256d *v, const curve *cv)
{
    return !is_zero(v) && less(v, &cv->n.n);
}

/* The message hash as a scalar, mod n, in the Montgomery domain of n. */
static void hash_to_scalar(u256d *e, const uint8_t msg[32], const curve *cv)
{
    from_be(e, msg);
    if (!less(e, &cv->n.n))
        u256_op(e, &cv->n.n, U256_SUB);
    mont_to(e, e, &cv->n);
}

static int on_curve(const u256d *x, const u256d *y, const curve *cv)
{
    const mont_ctx *f = &cv->p;
    u256d lhs, rhs, t;
    SQR(&lhs, y);
    SQR(&rhs, x);
    MUL(&rhs, &rhs, x);
    MUL(&t, &cv->a, x);
    ADD(&rhs, &rhs, &t);
    ADD(&rhs, &rhs, &cv->b);
    return equal(&lhs, &rhs);
}

/* ---- secp256k1: GLV, wNAF and mixed additions ---------------------------------------------- */
/*
 * Recovery computes u1*G + u2*R. With the endomorphism lambda*(x, y) = (beta*x, y), each scalar
 * splits into two of about 128 bits (libsecp256k1's split_lambda), so one doubling chain of ~129
 * steps serves four terms. Their wNAF digits add odd multiples from tables: window 8 against G and
 * lambda*G, built once and kept affine so each addition is a mixed one; window 5 against R and
 * lambda*R, built per call. The square root and the field inverse use libsecp256k1's addition
 * chains. Every operand the delegation reads lives in RAM, so the constants are copied there.
 */

typedef struct
{
    u256d x, y; /* Montgomery form */
} apoint;

enum
{
    WindowG = 8,
    EntriesG = 1 << (WindowG - 2),
    WindowR = 5,
    EntriesR = 1 << (WindowR - 2),
    MaxDigits = 131 /* the parts are below 2^129; one more position takes the last carry */
};

static const uint32_t GlvG1[8] = {0x45dbb031, 0xe893209a, 0x71e8ca7f, 0x3daa8a14, 0x9284eb15, 0xe86c90e4, 0xa7d46bcd, 0x3086d221};
static const uint32_t GlvG2[8] = {0x8ac47f71, 0x1571b4ae, 0x9df506c6, 0x221208ac, 0x0abfe4c4, 0x6f547fa9, 0x010e8828, 0xe4437ed6};
static const uint32_t MinusB1[8] = {0x0abfe4c3, 0x6f547fa9, 0x010e8828, 0xe4437ed6, 0, 0, 0, 0};
static const uint32_t MinusB2[8] = {0x3db1562c, 0xd765cda8, 0x0774346d, 0x8a280ac5, 0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff};
static const uint32_t MinusLambda[8] = {0xb51283cf, 0xe0cfc810, 0x8ec739c2, 0xa880b9fc, 0x77ed9ba4, 0x5ad9e3fd, 0x3fa3cf1f, 0xac9c52b3};
static const uint32_t Beta[8] = {0x719501ee, 0xc1396c28, 0x12f58995, 0x9cf04975, 0xac3434e9, 0x6e64479e, 0x657c0710, 0x7ae96a2b};
static const uint32_t HalfN[8] = {0x681b20a0, 0xdfe92f46, 0x57a4501d, 0x5d576e73, 0xffffffff, 0xffffffff, 0xffffffff, 0x7fffffff};

static struct
{
    int ready, constants_ready;
    u256d g1, g2, half_n;                       /* plain */
    u256d minus_b1, minus_b2, minus_lambda;     /* Montgomery form mod n */
    u256d beta;                                 /* Montgomery form mod p */
    apoint g[EntriesG], lambda_g[EntriesG];     /* odd multiples of G and lambda*G */
    apoint neg_g[EntriesG], neg_lambda_g[EntriesG]; /* and their negations */
} Glv;

static void load_words(u256d *r, const uint32_t w[8])
{
    for (int i = 0; i < 8; i++)
        r->w[i] = w[i];
}

/* The doubling's and the addition's scratch, after the doubling's constants: 2^255, to halve by MUL_HIGH, and
   (p + 1) / 2. Static, as 32-byte aligned locals would make the functions realign their stacks and keep a frame
   pointer. */
typedef struct
{
    u256d bit255, half_p1, zero;
    u256d s, l;
    u256d z12, h, rr, h2, h3, az;
} ec_scratch;

static ec_scratch EcScratch = {.bit255 = {{0, 0, 0, 0, 0, 0, 0, 0x80000000u}}};

/* Tells the compiler that two words are apart. The Montgomery operations test their operands for aliasing, as the
   delegation's must differ; told, the compiler drops the tests it cannot fold by itself, such as of the scratch, which
   it sees only through ec_scratch_base, against a point's coordinates. */
#ifndef __FRAMAC__
#define APART(a, b) __builtin_assume((const void *)(a) != (const void *)(b))
#else
/* For the analysis, what the compiler is told is checked: a false assumption would be undefined behaviour. */
/*@ requires a != b;
    assigns \nothing; */
static void apart(const void *a, const void *b);
#define APART(a, b) apart((a), (b))
#endif

/* EcScratch through a pointer the compiler cannot see through: it stays in a register, and each word is an offset
   from it rather than an address formed again at every use. */
static inline __attribute__((always_inline)) ec_scratch *ec_scratch_base(void)
{
    ec_scratch *k = &EcScratch;
#ifndef __FRAMAC__
    __asm__("" : "+r"(k));
#endif
    return k;
}

/* r = 2p for a = 0, as libsecp256k1's gej_double: L = 3/2 X^2, S = Y^2, T = X S, X3 = L^2 - 2T,
   Y3 = L (T - X3) - S^2, Z3 = Y Z; 3M + 4S and few additions, all in place on r. r may be p.
   p must not be at infinity; the result is not either, as secp256k1 has prime order and so no point with
   y = 0. glv_init sets (p + 1) / 2 first. */
static void jdouble0(jpoint *r, const jpoint *p, const mont_ctx *f)
{
    if (r != p)
        *r = *p;
    ec_scratch *k = ec_scratch_base();
    u256d *s = &k->s, *l = &k->l;
    APART(s, &r->x);
    APART(s, &r->y);
    APART(s, &r->z);
    APART(l, &r->x);
    APART(l, &r->y);
    APART(l, &r->z);
    MUL(&r->z, &r->z, &r->y);
    SQR(s, &r->y);

    /* x / 2 mod p is x >> 1, plus (p + 1) / 2 when x is odd; it stays below p. */
    uint32_t odd = r->x.w[0] & 1;
    u256_op(l, &r->x, U256_MEMCOPY);
    u256_op(l, &k->bit255, U256_MUL_HIGH);
    if (odd)
        u256_op(l, &k->half_p1, U256_ADD);
    ADD(l, l, &r->x);
    MUL(l, l, &r->x);

    MUL(&r->y, &r->x, s);
    SQR(&r->x, l);
    SUB(&r->x, &r->x, &r->y);
    SUB(&r->x, &r->x, &r->y);
    SUB(&r->y, &r->y, &r->x);
    MUL(&r->y, &r->y, l);
    SQR(s, s);
    SUB(&r->y, &r->y, s);
}

/* r += q for r not at infinity and q affine, as libsecp256k1's gej_add_ge_var: 8M + 3S, in place. With zinv, q
   is the Jacobian point (q.x, q.y, 1 / zinv), at one multiplication more (gej_add_zinv_var). With zr, the ratio
   of the new z to the old one is stored there. Returns whether the sum is at infinity (q = -r). Inlined into one
   function per variant below, so each runs without the tests of the options it does not take. */
static inline __attribute__((always_inline)) int jadd_affine(jpoint *r, const apoint *q, const u256d *zinv, u256d *zr,
                                                             const mont_ctx *f)
{
    ec_scratch *k = ec_scratch_base();
    u256d *z12 = &k->z12, *h = &k->h, *rr = &k->rr, *h2 = &k->h2, *h3 = &k->h3;
    /* The scratch, the context's included, is none of r's or q's words, and q (a table entry) none of r's. Spelled out
       per word: through a loop over the coordinates, the compiler keeps some of the tests the hints should drop. */
#define APART_R(p) \
    do \
    { \
        APART((p), &r->x); \
        APART((p), &r->y); \
        APART((p), &r->z); \
    } while (0)
    APART_R(z12);
    APART_R(h);
    APART_R(rr);
    APART_R(h2);
    APART_R(h3);
    APART_R(&k->az);
    APART_R(&q->x);
    APART_R(&q->y);
    APART_R(&f->t);
    APART_R(&f->hi);
    APART(&f->t, &q->x);
    APART(&f->t, &q->y);
    APART(&f->hi, &q->x);
    APART(&f->hi, &q->y);
    if (zinv)
    {
        APART_R(zinv);
        APART(&f->t, zinv);
        APART(&f->hi, zinv);
    }
#undef APART_R
    APART(h, &q->x);
    APART(rr, &q->y);
    APART(h3, &q->y);
    const u256d *z = &r->z;
    if (zinv)
    {
        MUL(&k->az, &r->z, zinv);
        z = &k->az;
    }
    SQR(z12, z);
    MUL(h, &q->x, z12);
    MUL(rr, &q->y, z12);
    MUL(rr, rr, z);
    SUB(h, h, &r->x);
    SUB(rr, rr, &r->y);
    /* EQ leaves h as it is: one delegation where a test of eight words takes sixteen instructions. */
    if (u256_op(h, &k->zero, U256_EQ))
    {
        if (is_zero(rr))
        {
            jdouble0(r, r, f);
            return 0;
        }
        r->z = (u256d){{0}};
        return 1;
    }
    if (zr)
        *zr = *h;
    MUL(&r->z, &r->z, h);
    SQR(h2, h);
    MUL(h3, h2, h);
    /* t = x h^2 replaces x, which nothing else reads. */
    MUL(&r->x, &r->x, h2);
    /* x3 = rr^2 - h^3 - 2t, formed in h2. */
    SQR(h2, rr);
    SUB(h2, h2, h3);
    SUB(h2, h2, &r->x);
    SUB(h2, h2, &r->x);
    /* y3 = rr (t - x3) - y h^3. */
    SUB(&r->x, &r->x, h2);
    MUL(&r->x, &r->x, rr);
    MUL(h3, h3, &r->y);
    SUB(&r->y, &r->x, h3);
    u256_op(&r->x, h2, U256_MEMCOPY);
    return 0;
}

static __attribute__((noinline)) int jadd_ge(jpoint *r, const apoint *q, const mont_ctx *f)
{
    return jadd_affine(r, q, NULL, NULL, f);
}

static __attribute__((noinline)) int jadd_zinv(jpoint *r, const apoint *q, const u256d *zinv, const mont_ctx *f)
{
    return jadd_affine(r, q, zinv, NULL, f);
}

static __attribute__((noinline)) int jadd_zr(jpoint *r, const apoint *q, u256d *zr, const mont_ctx *f)
{
    return jadd_affine(r, q, NULL, zr, f);
}

/* r += q for Jacobian r and q, either at infinity, as libsecp256k1's gej_add_var: 12M + 4S, in place on r and through
   the scratch, where jadd takes copies and compares words. q must not be r. */
static __attribute__((noinline)) void jadd_jacobian(jpoint *r, const jpoint *q, const mont_ctx *f)
{
    if (is_zero(&q->z))
        return;
    if (is_zero(&r->z))
    {
        *r = *q;
        return;
    }
    ec_scratch *k = ec_scratch_base();
    u256d *z22 = &k->s, *z12 = &k->z12, *h = &k->h, *rr = &k->rr, *h2 = &k->h2, *h3 = &k->h3;
    SQR(z22, &q->z);
    SQR(z12, &r->z);
    /* u1 and s1 replace x and y: (u1, s1, z1 z2) is the same point as r. */
    MUL(&r->x, &r->x, z22);
    MUL(h, &q->x, z12);
    MUL(&r->y, &r->y, z22);
    MUL(&r->y, &r->y, &q->z);
    MUL(rr, &q->y, z12);
    MUL(rr, rr, &r->z);
    MUL(&r->z, &r->z, &q->z);
    SUB(h, h, &r->x);
    SUB(rr, rr, &r->y);
    if (u256_op(h, &k->zero, U256_EQ))
    {
        if (is_zero(rr))
            jdouble0(r, r, f);
        else
            r->z = (u256d){{0}};
        return;
    }
    MUL(&r->z, &r->z, h);
    SQR(h2, h);
    MUL(h3, h2, h);
    /* t = u1 h^2 replaces x. */
    MUL(&r->x, &r->x, h2);
    /* x3 = rr^2 - h^3 - 2t, formed in h2. */
    SQR(h2, rr);
    SUB(h2, h2, h3);
    SUB(h2, h2, &r->x);
    SUB(h2, h2, &r->x);
    /* y3 = rr (t - x3) - s1 h^3. */
    SUB(&r->x, &r->x, h2);
    MUL(&r->x, &r->x, rr);
    MUL(h3, h3, &r->y);
    SUB(&r->y, &r->x, h3);
    u256_op(&r->x, h2, U256_MEMCOPY);
}

/* r = a^(2^k). */
static void sqr_n(u256d *r, const u256d *a, int k, const mont_ctx *f)
{
    if (r != a)
        *r = *a;
    for (; k > 0; k--)
        SQR(r, r);
}

/* x223 = a^(2^223 - 1), x22 and x2 alongside: the common prefix of libsecp256k1's field chains. */
static void chain_x223(u256d *x223, u256d *x22, u256d *x2, const u256d *a, const mont_ctx *f)
{
    u256d x3, x6, x9, x11, x44, x88, x176, x220;
    SQR(x2, a);
    MUL(x2, x2, a);
    SQR(&x3, x2);
    MUL(&x3, &x3, a);
    sqr_n(&x6, &x3, 3, f);
    MUL(&x6, &x6, &x3);
    sqr_n(&x9, &x6, 3, f);
    MUL(&x9, &x9, &x3);
    sqr_n(&x11, &x9, 2, f);
    MUL(&x11, &x11, x2);
    sqr_n(x22, &x11, 11, f);
    MUL(x22, x22, &x11);
    sqr_n(&x44, x22, 22, f);
    MUL(&x44, &x44, x22);
    sqr_n(&x88, &x44, 44, f);
    MUL(&x88, &x88, &x44);
    sqr_n(&x176, &x88, 88, f);
    MUL(&x176, &x176, &x88);
    sqr_n(&x220, &x176, 44, f);
    MUL(&x220, &x220, &x44);
    sqr_n(x223, &x220, 3, f);
    MUL(x223, x223, &x3);
}

/* r = a^((p+1)/4), a square root of a when one exists. */
static void field_sqrt(u256d *r, const u256d *a, const mont_ctx *f)
{
    u256d x223, x22, x2;
    chain_x223(&x223, &x22, &x2, a, f);
    sqr_n(r, &x223, 23, f);
    MUL(r, r, &x22);
    sqr_n(r, r, 6, f);
    MUL(r, r, &x2);
    sqr_n(r, r, 2, f);
}

/* r = a^(p-2) = a^-1. */
static void field_inverse(u256d *r, const u256d *a, const mont_ctx *f)
{
    u256d x223, x22, x2;
    chain_x223(&x223, &x22, &x2, a, f);
    sqr_n(r, &x223, 23, f);
    MUL(r, r, &x22);
    sqr_n(r, r, 5, f);
    MUL(r, r, a);
    sqr_n(r, r, 3, f);
    MUL(r, r, &x2);
    sqr_n(r, r, 2, f);
    MUL(r, r, a);
}

/* The split's constants, beta and the doubling's (p + 1) / 2: all that split_lambda and the point operations need,
   without the tables, which only recovery reads. */
static void glv_init_constants(const curve *cv)
{
    if (Glv.constants_ready)
        return;
    const mont_ctx *f = &cv->p;
    const mont_ctx *n = &cv->n;
    u256d u;

    load_words(&Glv.g1, GlvG1);
    load_words(&Glv.g2, GlvG2);
    load_words(&Glv.half_n, HalfN);
    load_words(&u, MinusB1);
    mont_to(&Glv.minus_b1, &u, n);
    load_words(&u, MinusB2);
    mont_to(&Glv.minus_b2, &u, n);
    load_words(&u, MinusLambda);
    mont_to(&Glv.minus_lambda, &u, n);
    load_words(&u, Beta);
    mont_to(&Glv.beta, &u, f);

    EcScratch.half_p1 = f->n;
    u256_op(&EcScratch.half_p1, &EcScratch.bit255, U256_MUL_HIGH);
    EcScratch.half_p1.w[0] += 1; /* p is odd: (p >> 1) + 1 = (p + 1) / 2, with no carry out of the low word */
    Glv.constants_ready = 1;
}

/* The odd multiples of G (1G, 3G, ..., (2 EntriesG - 1)G) in affine form, by one inversion. */
static void glv_init(const curve *cv)
{
    const mont_ctx *f = &cv->p;
    static jpoint pts[EntriesG];
    static u256d prefix[EntriesG];
    u256d inv, zinv, zinv2, zinv3;
    jpoint twice;

    glv_init_constants(cv);
    pts[0].x = cv->gx;
    pts[0].y = cv->gy;
    pts[0].z = f->one;
    jdouble0(&twice, &pts[0], f);
    for (int i = 1; i < EntriesG; i++)
        jadd(&pts[i], &pts[i - 1], &twice, cv);

    prefix[0] = pts[0].z;
    for (int i = 1; i < EntriesG; i++)
        MUL(&prefix[i], &prefix[i - 1], &pts[i].z);
    field_inverse(&inv, &prefix[EntriesG - 1], f);
    for (int i = EntriesG - 1; i >= 0; i--)
    {
        if (i > 0)
        {
            MUL(&zinv, &inv, &prefix[i - 1]);
            MUL(&inv, &inv, &pts[i].z);
        }
        else
            zinv = inv;
        SQR(&zinv2, &zinv);
        MUL(&zinv3, &zinv2, &zinv);
        MUL(&Glv.g[i].x, &pts[i].x, &zinv2);
        MUL(&Glv.g[i].y, &pts[i].y, &zinv3);
        MUL(&Glv.lambda_g[i].x, &Glv.g[i].x, &Glv.beta);
        Glv.lambda_g[i].y = Glv.g[i].y;
        Glv.neg_g[i].x = Glv.g[i].x;
        Glv.neg_lambda_g[i].x = Glv.lambda_g[i].x;
        u256d zero = {{0}};
        SUB(&Glv.neg_g[i].y, &zero, &Glv.g[i].y);
        Glv.neg_lambda_g[i].y = Glv.neg_g[i].y;
    }
    Glv.ready = 1;
}

/* r = round(a * b / 2^384), the GLV rounding step. */
static void mul_shift_384(u256d *r, const u256d *a, const u256d *b)
{
    static u256d hi;
    u256_op(&hi, a, U256_MEMCOPY);
    u256_op(&hi, b, U256_MUL_HIGH);
    uint64_t carry = hi.w[3] >> 31;
    for (int i = 0; i < 8; i++)
    {
        carry += i < 4 ? hi.w[i + 4] : 0;
        r->w[i] = (uint32_t)carry;
        carry >>= 32;
    }
}

/* k = k1 + k2 * lambda (mod n), each part returned as a magnitude below 2^129 and a sign. */
static void split_lambda(u256d *k1, int *neg1, u256d *k2, int *neg2, const u256d *k, const mont_ctx *n)
{
    u256d c1, c2, t;
    mul_shift_384(&c1, k, &Glv.g1);
    mul_shift_384(&c2, k, &Glv.g2);
    mont_mul(&c1, &c1, &Glv.minus_b1, n);
    mont_mul(&c2, &c2, &Glv.minus_b2, n);
    mont_add(k2, &c1, &c2, n);
    mont_mul(k1, k2, &Glv.minus_lambda, n);
    mont_add(k1, k1, k, n);

    *neg1 = less(&Glv.half_n, k1);
    if (*neg1)
    {
        t = n->n;
        u256_op(&t, k1, U256_SUB);
        *k1 = t;
    }
    *neg2 = less(&Glv.half_n, k2);
    if (*neg2)
    {
        t = n->n;
        u256_op(&t, k2, U256_SUB);
        *k2 = t;
    }
}

/* The width-w NAF of s: odd digits in (-2^(w-1), 2^(w-1)), at least w - 1 zeros between two. */
static void wnaf(int8_t digits[MaxDigits], const u256d *s, int w)
{
    memset(digits, 0, MaxDigits);
    int bit = 0;
    uint32_t carry = 0;
    while (bit < MaxDigits)
    {
        if (((s->w[bit >> 5] >> (bit & 31)) & 1) == carry)
        {
            bit++;
            continue;
        }
        int now = MaxDigits - bit < w ? MaxDigits - bit : w;
        int limb = bit >> 5;
        int offset = bit & 31;
        uint32_t bits = s->w[limb] >> offset;
        if (offset + now > 32)
            bits |= s->w[limb + 1] << (32 - offset);
        /* The window's low bit differs from the carry, so adding the carry only sets that bit: the window is odd. */
        int32_t word = (int32_t)((bits & ((1u << now) - 1)) >> 1) * 2 + 1;
        if (word >= 1 << (w - 1))
        {
            word -= 1 << w;
            carry = 1;
        }
        else
            carry = 0;
        digits[bit] = (int8_t)word;
        bit += now;
    }
}

/* acc += the table entry of digit (negated when the signs disagree); *inf tracks acc at infinity. */
/* acc += the table entry of digit, from the negated table when the signs disagree; *inf tracks acc at infinity.
   The entries are read in place: the tables carry both signs. */
static void add_affine_term(jpoint *acc, int *inf, const apoint *table, const apoint *negated, int digit, int negate,
                            const u256d *zinv, const mont_ctx *f)
{
    if (digit < 0)
    {
        digit = -digit;
        negate = !negate;
    }
    const apoint *q = negate ? &negated[digit >> 1] : &table[digit >> 1];
    if (*inf)
    {
        if (zinv)
        {
            u256d zinv2, zinv3;
            SQR(&zinv2, zinv);
            MUL(&zinv3, &zinv2, zinv);
            MUL(&acc->x, &q->x, &zinv2);
            MUL(&acc->y, &q->y, &zinv3);
        }
        else
        {
            acc->x = q->x;
            acc->y = q->y;
        }
        acc->z = f->one;
        *inf = 0;
        return;
    }
    *inf = zinv ? jadd_zinv(acc, q, zinv, f) : jadd_ge(acc, q, f);
}

/* u1*G + u2*R for plain scalars below n and R affine (z = 1). */
static void glv_double_mul(jpoint *r, const u256d *u1, const u256d *u2, const jpoint *rp, const curve *cv)
{
    const mont_ctx *f = &cv->p;
    if (!Glv.ready)
        glv_init(cv);

    u256d a1, a2, b1, b2;
    int na1, na2, nb1, nb2;
    split_lambda(&a1, &na1, &a2, &na2, u1, &cv->n);
    split_lambda(&b1, &nb1, &b2, &nb2, u2, &cv->n);
    int8_t d[4][MaxDigits];
    wnaf(d[0], &a1, WindowG);
    wnaf(d[1], &a2, WindowG);
    wnaf(d[2], &b1, WindowR);
    wnaf(d[3], &b2, WindowR);

    /* R's odd multiples, affine on the isomorphic curve y^2 = x^3 + 7 Z^6 (libsecp256k1's
       ecmult_odd_multiples_table and ge_table_set_globalz): the accumulator lives on that curve, so each
       of R's terms is a mixed addition; G's enter through zinv = Z, and the result's z is scaled by Z. */
    apoint tr[EntriesR], tlr[EntriesR], ntr[EntriesR], ntlr[EntriesR];
    u256d zr[EntriesR], global_z, c2, c3;
    jpoint twice, ai;
    jdouble0(&twice, rp, f);
    apoint d_ge = {twice.x, twice.y};
    SQR(&c2, &twice.z);
    MUL(&c3, &c2, &twice.z);
    MUL(&tr[0].x, &rp->x, &c2);
    MUL(&tr[0].y, &rp->y, &c3);
    ai.x = tr[0].x;
    ai.y = tr[0].y;
    ai.z = f->one;
    for (int i = 1; i < EntriesR; i++)
    {
        jadd_zr(&ai, &d_ge, &zr[i], f);
        tr[i].x = ai.x;
        tr[i].y = ai.y;
    }
    MUL(&global_z, &ai.z, &twice.z);
    u256d zs = zr[EntriesR - 1], zs2, zs3;
    for (int i = EntriesR - 2; i >= 0; i--)
    {
        if (i < EntriesR - 2)
            MUL(&zs, &zs, &zr[i + 1]);
        SQR(&zs2, &zs);
        MUL(&zs3, &zs2, &zs);
        MUL(&tr[i].x, &tr[i].x, &zs2);
        MUL(&tr[i].y, &tr[i].y, &zs3);
    }
    for (int i = 0; i < EntriesR; i++)
    {
        MUL(&tlr[i].x, &tr[i].x, &Glv.beta);
        tlr[i].y = tr[i].y;
        ntr[i].x = tr[i].x;
        u256d zero = {{0}};
        SUB(&ntr[i].y, &zero, &tr[i].y);
        ntlr[i].x = tlr[i].x;
        ntlr[i].y = ntr[i].y;
    }

    int top = MaxDigits - 1;
    while (top >= 0 && !d[0][top] && !d[1][top] && !d[2][top] && !d[3][top])
        top--;
    /* Zeros under inf, which the additions overwrite: no analysis follows which states have inf set. */
    jpoint acc;
    memset(&acc, 0, sizeof(acc));
    int inf = 1;
    for (int i = top; i >= 0; i--)
    {
        if (!inf)
            jdouble0(&acc, &acc, f);
        if (d[0][i])
            add_affine_term(&acc, &inf, Glv.g, Glv.neg_g, d[0][i], na1, &global_z, f);
        if (d[1][i])
            add_affine_term(&acc, &inf, Glv.lambda_g, Glv.neg_lambda_g, d[1][i], na2, &global_z, f);
        if (d[2][i])
            add_affine_term(&acc, &inf, tr, ntr, d[2][i], nb1, NULL, f);
        if (d[3][i])
            add_affine_term(&acc, &inf, tlr, ntlr, d[3][i], nb2, NULL, f);
    }
    if (inf)
        acc.z = (u256d){{0}};
    else
        MUL(&acc.z, &acc.z, &global_z);
    *r = acc;
}

/* One signature through recover_all: R, then Q = r^-1 (s R - e G), then Q with its z inverted. */
typedef struct
{
    jpoint p;
    u256d rm, sm, e; /* r, s and the message scalar mod n, in Montgomery form; rm becomes r^-1 */
    u256d pre;       /* a prefix product of batch_invert */
    int valid;
} recovery;

/* Parses the signature and finds R from r and the recovery id; y^2 = x^3 + 7, and p = 3 mod 4, so a root is
   alpha^((p+1)/4). Clears `valid` for a signature that yields no key. */
static void recover_r(recovery *it, const uint8_t msg[32], const uint8_t sig[64], uint8_t recid, const curve *cv)
{
    const mont_ctx *f = &cv->p;
    const mont_ctx *n = &cv->n;
    it->valid = 0;

    u256d r, s;
    from_be(&r, sig);
    from_be(&s, sig + 32);
    if (recid > 3 || !in_scalar_range(&r, cv) || !in_scalar_range(&s, cv))
        return;

    u256d x = r;
    if (recid & 2)
    {
        u256d nn = n->n;
        if (u256_op(&x, &nn, U256_ADD))
            return;
    }
    if (!less(&x, &f->n))
        return;

    u256d xm, alpha, beta, check;
    mont_to(&xm, &x, f);
    SQR(&alpha, &xm);
    MUL(&alpha, &alpha, &xm);
    ADD(&alpha, &alpha, &cv->b);
    field_sqrt(&beta, &alpha, f);
    SQR(&check, &beta);
    if (!equal(&check, &alpha))
        return;
    u256d plain;
    mont_from(&plain, &beta, f);
    if ((plain.w[0] & 1) != (recid & 1))
    {
        u256d zero = {{0}};
        SUB(&beta, &zero, &beta);
    }

    it->p.x = xm;
    it->p.y = beta;
    it->p.z = f->one;
    hash_to_scalar(&it->e, msg, cv);
    mont_to(&it->rm, &r, n);
    mont_to(&it->sm, &s, n);
    it->valid = 1;
}

/* Inverts the word at `offset` in every valid item, by Montgomery's trick: one inverse and three products each.
   A lone valid item is inverted directly. */
static void batch_invert(recovery *items, uint32_t count, size_t offset, const mont_ctx *m, int field)
{
    uint32_t valid = 0, last = 0;
    u256d acc = m->one, inv, t;
    for (uint32_t i = 0; i < count; i++)
    {
        if (!items[i].valid)
            continue;
        u256d *v = (u256d *)((uint8_t *)&items[i] + offset);
        items[i].pre = acc;
        mont_mul(&acc, &acc, v, m);
        valid++;
        last = i;
    }
    if (valid == 0)
        return;
    if (valid == 1)
        acc = *(u256d *)((uint8_t *)&items[last] + offset);
    if (field)
        field_inverse(&inv, &acc, m);
    else
        inverse(&inv, &acc, m);
    if (valid == 1)
    {
        *(u256d *)((uint8_t *)&items[last] + offset) = inv;
        return;
    }
    for (uint32_t i = count; i-- > 0;)
    {
        if (!items[i].valid)
            continue;
        u256d *v = (u256d *)((uint8_t *)&items[i] + offset);
        mont_mul(&t, &inv, &items[i].pre, m);
        mont_mul(&inv, &inv, v, m);
        *v = t;
    }
}

/* Q = r^-1 (s R - e G) = u1 G + u2 R with u1 = -e/r and u2 = s/r, rm holding r^-1. */
static void recover_q(recovery *it, const curve *cv)
{
    const mont_ctx *n = &cv->n;
    u256d u1, u2, zero = {{0}};
    mont_sub(&u1, &zero, &it->e, n);
    mont_mul(&u1, &u1, &it->rm, n);
    mont_mul(&u2, &it->sm, &it->rm, n);
    mont_from(&u1, &u1, n);
    mont_from(&u2, &u2, n);

    jpoint q;
    glv_double_mul(&q, &u1, &u2, &it->p, cv);
    if (is_zero(&q.z))
    {
        it->valid = 0;
        return;
    }
    it->p = q;
}

/* Q's affine coordinates, big-endian, z holding 1/z. */
static void recover_output(const recovery *it, uint8_t output[64], const curve *cv)
{
    const mont_ctx *f = &cv->p;
    u256d qx, qy, zinv2, zinv3;
    SQR(&zinv2, &it->p.z);
    MUL(&zinv3, &zinv2, &it->p.z);
    MUL(&qx, &it->p.x, &zinv2);
    MUL(&qy, &it->p.y, &zinv3);
    mont_from(&qx, &qx, f);
    mont_from(&qy, &qy, f);
    to_be(output, &qx);
    to_be(output + 32, &qy);
}

/* Recovers count keys with the r and z inverses of all of them taken together. */
static void recover_all(recovery *items, const uint8_t *msgs, const uint8_t *sigs, const uint8_t *recids,
                        uint8_t *outputs, uint8_t *ok, uint32_t count)
{
    const curve *cv = get_curve(&CurveK1, &CurveK1Ready, &K1);
    for (uint32_t i = 0; i < count; i++)
        recover_r(&items[i], msgs + 32 * i, sigs + 64 * i, recids[i], cv);
    batch_invert(items, count, __builtin_offsetof(recovery, rm), &cv->n, 0);
    for (uint32_t i = 0; i < count; i++)
        if (items[i].valid)
            recover_q(&items[i], cv);
    batch_invert(items, count, __builtin_offsetof(recovery, p) + __builtin_offsetof(jpoint, z), &cv->p, 1);
    for (uint32_t i = 0; i < count; i++)
    {
        ok[i] = (uint8_t)items[i].valid;
        if (items[i].valid)
            recover_output(&items[i], outputs + 64 * i, cv);
    }
}

zkvm_status zkvm_secp256k1_ecrecover(const uint8_t msg[32], const uint8_t sig[64], uint8_t recid,
                                     uint8_t output[64])
{
    static recovery one;
    uint8_t ok;
    recover_all(&one, msg, sig, &recid, output, &ok, 1);
    return ok ? ZKVM_EOK : ZKVM_EFAIL;
}

enum
{
    RecoveryBatch = 512
};

void airbender_secp256k1_ecrecover_batch(const uint8_t *msgs, const uint8_t *sigs, const uint8_t *recids,
                                         uint8_t *outputs, uint8_t *ok, uint32_t count)
{
    /* In .bss, which costs the image nothing and the run only the words it touches. */
    static recovery items[RecoveryBatch];
    for (uint32_t done = 0; done < count; done += RecoveryBatch)
    {
        uint32_t now = count - done < RecoveryBatch ? count - done : RecoveryBatch;
        recover_all(items, msgs + 32 * done, sigs + 64 * done, recids + done, outputs + 64 * done, ok + done, now);
    }
}

/* ---- secp256k1: batch verification of given keys --------------------------------------------- */
/*
 * Given each signature's key Q and the y of its R, recovery returns Q exactly when s R = e G + r Q. Weighted by
 * 128-bit z drawn after the keys, the checks fold into one sum, z R - (z e / s) G - (z r / s) Q summed over the
 * signatures being the point at infinity, which a false signature passes with probability about 2^-127. Each Q
 * term splits by the endomorphism into two of about 128 bits, as do the G terms once summed, so the sum has
 * 3 count + 2 terms below 2^129, added by Pippenger's buckets: per window, one mixed addition per term and a
 * running sum over the buckets, against two doubling chains and a square root per recovery.
 */

enum
{
    VerifyBatch = 2048,
    /* Without hinted slopes the additions share inversions in batches, tuned for chunks of this many. */
    VerifyBatchUnhinted = 512,
    MsmTerms = 3 * VerifyBatch + 2,
    MsmMinWindow = 4,
    MsmMaxWindow = 10,
    MsmUnhintedWindow = 7,
    /* Digits of a scalar below 2^129, one more for the last carry. */
    MsmMaxDigits = (129 + MsmMinWindow - 1) / MsmMinWindow + 1
};

static apoint MsmBase[MsmTerms];
static u256d MsmScalar[MsmTerms]; /* plain */
static int16_t MsmDigits[MsmMaxDigits][MsmTerms];
/* The buckets of all windows at once, affine, with Jacobian spill buckets beside them. With MsmMaxWindow the largest
   window, its count of buckets bounds every smaller window's. */
enum
{
    MsmWindowsAtMax = (129 + MsmMaxWindow - 1) / MsmMaxWindow + 1,
    MsmMaxBuckets = MsmWindowsAtMax << (MsmMaxWindow - 1),
    MsmUnhintedBuckets = ((129 + MsmUnhintedWindow - 1) / MsmUnhintedWindow + 1) << (MsmUnhintedWindow - 1),
    /* Additions that share an inversion: an inversion costs about 60 additions' savings. */
    MsmBatchSize = 256
};
static apoint MsmBucket[MsmMaxBuckets];
static jpoint MsmSpill[MsmUnhintedBuckets];
static uint8_t MsmFilled[MsmMaxBuckets];
static uint16_t MsmStamp[MsmUnhintedBuckets];
/* The term and bucket of each addition of a batch, and whether the term's digit is negative: arrays of their own, which
   Eva follows element by element where it would mix the fields of an array of structures. */
static uint16_t MsmBatchTerm[MsmBatchSize], MsmBatchBucket[MsmBatchSize];
static uint8_t MsmBatchNegative[MsmBatchSize];
_Static_assert(MsmTerms <= 0xffff && MsmMaxBuckets <= 0xffff, "a batch entry holds any term and bucket");
static u256d MsmDen[MsmBatchSize], MsmPrefix[MsmBatchSize];
static u256d VerifyS[VerifyBatch], VerifyPrefix[VerifyBatch];

/* The c-bit window of k at bit `at`; k has 256 bits, at + c stays below them. */
static uint32_t window_bits(const u256d *k, int at, int c)
{
    int limb = at >> 5, offset = at & 31;
    uint32_t bits = k->w[limb] >> offset;
    if (offset + c > 32)
        bits |= k->w[limb + 1] << (32 - offset);
    return bits & ((1u << c) - 1);
}

/* (x, y) = 2 (x, y) for an affine point; secp256k1 has no point with y = 0. Rare: the bucket fill below needs it
   only when a term meets its own multiple. */
static void affine_double(apoint *p, const mont_ctx *f)
{
    jpoint t = {p->x, p->y, f->one};
    u256d zi, zi2;
    jdouble0(&t, &t, f);
    field_inverse(&zi, &t.z, f);
    SQR(&zi2, &zi);
    MUL(&p->x, &t.x, &zi2);
    MUL(&zi2, &zi2, &zi);
    MUL(&p->y, &t.y, &zi2);
}

/* The y of term i, negated for a negative digit: the base's own or, negated, in *t. */
static inline __attribute__((always_inline)) const u256d *msm_y(uint32_t i, int negative, u256d *t, const mont_ctx *f)
{
    if (!negative)
        return &MsmBase[i].y;
    u256d zero = {{0}};
    SUB(t, &zero, &MsmBase[i].y);
    return t;
}

/* Adds the batch's terms into their affine buckets. acc is the product of the denominators; walking back, acc times
   the product of those before k is 1 / den_k. */
static void msm_flush(uint32_t batch, const u256d *product, const mont_ctx *f)
{
    u256d acc;
    field_inverse(&acc, product, f);
    for (uint32_t left = batch; left > 0; left--)
    {
        uint32_t k = left - 1, i = MsmBatchTerm[k], b = MsmBatchBucket[k];
        /* For Eva: each bucket on its own, as in msm_fill. */
        /*@ split b; */
        apoint *a = &MsmBucket[b];
        u256d inv, lambda, x3, t, ny;
        const u256d *y = msm_y(i, MsmBatchNegative[k], &ny, f);
        MUL(&inv, &acc, &MsmPrefix[k]);
        MUL(&acc, &acc, &MsmDen[k]);
        SUB(&lambda, y, &a->y);
        MUL(&lambda, &lambda, &inv);
        SQR(&x3, &lambda);
        SUB(&x3, &x3, &a->x);
        SUB(&x3, &x3, &MsmBase[i].x);
        SUB(&t, &a->x, &x3);
        MUL(&t, &t, &lambda);
        SUB(&a->y, &t, &a->y);
        u256_op(&a->x, &x3, U256_MEMCOPY);
    }
}

/*
 * Adds each term into its bucket of every window. The additions go in batches that share one inversion (Montgomery's
 * trick) into affine buckets: 6 products each where a mixed addition into a Jacobian bucket takes 11. A batch takes at
 * most one addition per bucket, as the next one needs its result; a term whose bucket is already in the batch goes
 * into that bucket's Jacobian spill instead, which the top windows, with few distinct digits, use most.
 */
static void msm_fill(uint32_t terms, int digits, int buckets, const mont_ctx *f)
{
    uint32_t count = (uint32_t)digits * (uint32_t)buckets, batch = 0;
    uint16_t stamp = 1;
    memset(MsmFilled, 0, count);
    memset(MsmStamp, 0, sizeof(MsmStamp[0]) * count);
    for (uint32_t b = 0; b < count; b++)
        MsmSpill[b].z = (u256d){{0}};
    /* ny zero before a negative digit writes it: no analysis follows which of ny and the base msm_y points to. */
    u256d acc = f->one, ny = {{0}};
    for (uint32_t i = 0; i < terms; i++)
        for (int j = 0; j < digits; j++)
        {
            /* The magnitude tested, not d: what bounds the bucket below is that it is not 0. */
            int d = MsmDigits[j][i];
            uint32_t m = (uint32_t)(d < 0 ? -d : d);
            if (!m)
                continue;
            uint32_t b = (uint32_t)j * (uint32_t)buckets + m - 1;
            /* For Eva: each bucket on its own, so that the operations in place on it see one place, not several. */
            /*@ split b; */
            apoint *a = &MsmBucket[b];
            if (!MsmFilled[b])
            {
                u256_op(&a->x, &MsmBase[i].x, U256_MEMCOPY);
                u256_op(&a->y, msm_y(i, d < 0, &ny, f), U256_MEMCOPY);
                MsmFilled[b] = 1;
                continue;
            }
            if (MsmStamp[b] == stamp)
            {
                apoint q;
                u256_op(&q.x, &MsmBase[i].x, U256_MEMCOPY);
                u256_op(&q.y, msm_y(i, d < 0, &ny, f), U256_MEMCOPY);
                jpoint *spill = &MsmSpill[b];
                if (is_zero(&spill->z))
                {
                    spill->x = q.x;
                    spill->y = q.y;
                    spill->z = f->one;
                }
                else
                    jadd_ge(spill, &q, f);
                continue;
            }
            u256d *den = &MsmDen[batch];
            SUB(den, &MsmBase[i].x, &a->x);
            if (is_zero(den))
            {
                /* The term is the bucket's point, or its negative. */
                if (equal(msm_y(i, d < 0, &ny, f), &a->y))
                    affine_double(a, f);
                else
                    MsmFilled[b] = 0;
                continue;
            }
            MsmStamp[b] = stamp;
            u256_op(&MsmPrefix[batch], &acc, U256_MEMCOPY);
            MUL(&acc, &acc, den);
            MsmBatchTerm[batch] = (uint16_t)i;
            MsmBatchBucket[batch] = (uint16_t)b;
            MsmBatchNegative[batch++] = d < 0;
            /* >= for Eva, which then knows the count below MsmBatchSize after it; it never exceeds it. */
            if (batch >= MsmBatchSize)
            {
                msm_flush(batch, &acc, f);
                batch = 0;
                stamp++;
                acc = f->one;
            }
        }
    if (batch)
        msm_flush(batch, &acc, f);
}

field_hints FieldHints;

__attribute__((noinline)) void field_hint_emit(const u256d *v)
{
    (void)v;
    __asm__ volatile("");
}

static __attribute__((noinline)) const u256d *slope_computed(u256d *lambda, const u256d *dy, const u256d *den,
                                                             const mont_ctx *f)
{
    u256d inv;
    /* field_inverse is an addition chain for secp256k1's prime. */
    if (f == &CurveK1.p)
        field_inverse(&inv, den, f);
    else
        inverse(&inv, den, f);
    MUL(lambda, dy, &inv);
    field_hint_emit(lambda);
    return lambda;
}

/* dy / den for den != 0: the tape's next value where it is below p and its product with den is dy, which only the
   quotient is; computed otherwise. */
static inline __attribute__((always_inline)) const u256d *slope(u256d *lambda, const u256d *dy, const u256d *den,
                                                                const mont_ctx *f)
{
    if (FieldHints.next != FieldHints.end)
    {
        const u256d *h = FieldHints.next++;
        if (less(h, &f->n))
        {
            MUL(lambda, h, den);
            if (u256_op(lambda, dy, U256_EQ))
                return h;
        }
    }
    return slope_computed(lambda, dy, den, f);
}

/* Zero in RAM, for the delegation's comparisons. */
static u256d HintZero;

/* Double in place. A vertical tangent gives infinity and leaves p untouched. */
static __attribute__((noinline)) int affine_double_hinted(apoint *p, const mont_ctx *f)
{
    if (u256_op(&p->y, &HintZero, U256_EQ))
        return 0;
    u256d num, den, lam, x3;
    SQR(&num, &p->x);
    ADD(&den, &num, &num);
    ADD(&num, &num, &den);
    ADD(&den, &p->y, &p->y);
    const u256d *l = slope(&lam, &num, &den, f);
    SQR(&x3, l);
    SUB(&x3, &x3, &p->x);
    SUB(&x3, &x3, &p->x);
    SUB(&p->x, &p->x, &x3);
    MUL(&p->x, &p->x, l);
    SUB(&p->x, &p->x, &p->y);
    u256_op(&p->y, &p->x, U256_MEMCOPY);
    u256_op(&p->x, &x3, U256_MEMCOPY);
    return 1;
}

/* a += (qx, qy) for affine points, the chord's slope from the tape: three products. Returns 0 where the sum is the
   point at infinity, with a left as it was. */
static inline __attribute__((always_inline)) int affine_add_hinted(apoint *a, const u256d *qx, const u256d *qy,
                                                                   const mont_ctx *f)
{
    u256d den, dy, lam, x3;
    SUB(&den, qx, &a->x);
    if (u256_op(&den, &HintZero, U256_EQ))
    {
        /* The same point, or its negative. */
        if (!equal(qy, &a->y))
            return 0;
        return affine_double_hinted(a, f);
    }
    SUB(&dy, qy, &a->y);
    const u256d *l = slope(&lam, &dy, &den, f);
    SQR(&x3, l);
    SUB(&x3, &x3, &a->x);
    SUB(&x3, &x3, qx);
    SUB(&a->x, &a->x, &x3);
    MUL(&a->x, &a->x, l);
    SUB(&a->x, &a->x, &a->y);
    u256_op(&a->y, &a->x, U256_MEMCOPY);
    u256_op(&a->x, &x3, U256_MEMCOPY);
    return 1;
}

/* msm_fill with each addition's slope from the hint tape: three products an addition and no inversion to share, so
   every addition goes into its affine bucket at once and no spill bucket is used. */
static void msm_fill_hinted(uint32_t terms, int digits, int buckets, const mont_ctx *f)
{
    uint32_t count = (uint32_t)digits * (uint32_t)buckets;
    memset(MsmFilled, 0, count);
    /* ny zero before the first negative digit writes it, as in msm_fill. */
    u256d ny = {{0}}, zero = {{0}};
    for (uint32_t i = 0; i < terms; i++)
    {
        int negated = 0;
        for (int j = 0; j < digits; j++)
        {
            /* The magnitude tested, not d: what bounds the bucket below is that it is not 0. */
            int d = MsmDigits[j][i];
            uint32_t m = (uint32_t)(d < 0 ? -d : d);
            if (!m)
                continue;
            uint32_t b = (uint32_t)j * (uint32_t)buckets + m - 1;
            /* For Eva: each bucket on its own, so that the operations in place on it see one place, not several. */
            /*@ split b; */
            apoint *a = &MsmBucket[b];
            /* A term's negative digits share one negation. */
            const u256d *y = &MsmBase[i].y;
            if (d < 0)
            {
                if (!negated)
                {
                    SUB(&ny, &zero, y);
                    negated = 1;
                }
                y = &ny;
            }
            if (!MsmFilled[b])
            {
                u256_op(&a->x, &MsmBase[i].x, U256_MEMCOPY);
                u256_op(&a->y, y, U256_MEMCOPY);
                MsmFilled[b] = 1;
                continue;
            }
            if (!affine_add_hinted(a, &MsmBase[i].x, y, f))
                MsmFilled[b] = 0;
        }
    }
}

/* The windows' bucket sums with hinted affine additions: sum b * bucket[b - 1] as a running sum from the top bucket
   down, both sums affine. */
static int msm_sum_hinted(int digits, int buckets, int c, const mont_ctx *f)
{
    /* At infinity, whole: no analysis follows that x and y are read only once z is set. */
    jpoint acc, tj;
    memset(&acc, 0, sizeof(acc));
    /* For Eva: the windows and their buckets taken together, not one by one: they only read the buckets. */
    /*@ loop unroll 0; */
    for (int j = digits - 1; j >= 0; j--)
    {
        if (!is_zero(&acc.z))
            for (int k = 0; k < c; k++)
                jdouble0(&acc, &acc, f);
        /* Zeros until has_running and has_total are set: no analysis follows which states have them set. */
        apoint running, total;
        memset(&running, 0, sizeof(running));
        memset(&total, 0, sizeof(total));
        int has_running = 0, has_total = 0;
        /*@ loop unroll 0; */
        for (int b = buckets - 1; b >= 0; b--)
        {
            const apoint *q = &MsmBucket[j * buckets + b];
            if (MsmFilled[j * buckets + b])
            {
                if (!has_running)
                {
                    u256_op(&running.x, &q->x, U256_MEMCOPY);
                    u256_op(&running.y, &q->y, U256_MEMCOPY);
                    has_running = 1;
                }
                else
                    has_running = affine_add_hinted(&running, &q->x, &q->y, f);
            }
            if (!has_running)
                continue;
            if (!has_total)
            {
                u256_op(&total.x, &running.x, U256_MEMCOPY);
                u256_op(&total.y, &running.y, U256_MEMCOPY);
                has_total = 1;
            }
            else
                has_total = affine_add_hinted(&total, &running.x, &running.y, f);
        }
        if (has_total)
        {
            tj.x = total.x;
            tj.y = total.y;
            tj.z = f->one;
            jadd_jacobian(&acc, &tj, f);
        }
    }
    return is_zero(&acc.z);
}

/*
 * k1 P + k2 phi(P) on y^2 = x^3 + b over the field of f, where phi(x, y) = (beta x, y): Straus over the two
 * width-5 NAFs, least significant digit first, on affine points with every slope from the hint tape. P is
 * (px, py) in Montgomery form, of odd prime order, already negated for a negative k1; neg2 says phi's multiples
 * are to be negated. 1 with the sum in (rx, ry), 0 when it is the point at infinity, -1 if P is no such point.
 */
int ec_hinted_glv_mul(u256d *rx, u256d *ry, const u256d *px, const u256d *py, const u256d *beta, const int8_t *naf1,
                      int len1, const int8_t *naf2, int len2, int neg2, const mont_ctx *f)
{
    enum
    {
        Multiples = 8 /* p, 3p, .. 15p */
    };
    apoint table[2][Multiples], two, acc;
    /* Zeros under infinity, which the first term overwrites, and in ny before a negative digit writes it: no analysis
       follows which states have infinity set, or which of ny and the table qy points to. */
    memset(&acc, 0, sizeof(acc));
    u256d zero = {{0}}, ny = {{0}};
    table[0][0].x = *px;
    table[0][0].y = *py;
    two = table[0][0];
    if (!affine_double_hinted(&two, f))
        return -1;
    for (int i = 1; i < Multiples; i++)
    {
        table[0][i] = table[0][i - 1];
        if (!affine_add_hinted(&table[0][i], &two.x, &two.y, f))
            return -1;
    }
    for (int i = 0; i < Multiples; i++)
    {
        MUL(&table[1][i].x, &table[0][i].x, beta);
        table[1][i].y = table[0][i].y;
        if (neg2)
            SUB(&table[1][i].y, &zero, &table[0][i].y);
    }
    const int8_t *naf[2] = {naf1, naf2};
    int len[2] = {len1, len2}, infinity = 1;
    for (int i = (len1 > len2 ? len1 : len2) - 1; i >= 0; i--)
    {
        if (!infinity)
            infinity = !affine_double_hinted(&acc, f);
        for (int h = 0; h < 2; h++)
        {
            int dg = i < len[h] ? naf[h][i] : 0;
            if (!dg)
                continue;
            const apoint *q = &table[h][(dg < 0 ? -dg : dg) >> 1];
            const u256d *qy = &q->y;
            if (dg < 0)
            {
                SUB(&ny, &zero, &q->y);
                qy = &ny;
            }
            if (infinity)
            {
                acc.x = q->x;
                acc.y = *qy;
                infinity = 0;
            }
            else if (!affine_add_hinted(&acc, &q->x, qy, f))
            {
                infinity = 1;
            }
        }
    }
    if (infinity)
        return 0;
    *rx = acc.x;
    *ry = acc.y;
    return 1;
}
/* Whether the sum of MsmScalar[i] MsmBase[i] over the first `terms` is the point at infinity. */
static int msm_is_infinity(uint32_t terms, const curve *cv)
{
    const mont_ctx *f = &cv->p;
    int c = terms < 32 ? 4 : terms < 128 ? 5 : terms < 512 ? 6 : MsmUnhintedWindow;
    if (FieldHints.active)
    {
        /* A hinted addition costs the same in a bucket and in the sums, so the window is the one with the fewest:
           one per term and digit, two per bucket and digit. */
        uint32_t best = ~0u;
        for (int w = MsmMinWindow; w <= MsmMaxWindow; w++)
        {
            uint32_t d = (uint32_t)((129 + w - 1) / w + 1), cost = d * (terms + (1u << w));
            if (cost < best)
            {
                best = cost;
                c = w;
            }
        }
    }
    int digits = (129 + c - 1) / c + 1;
    int buckets = 1 << (c - 1);

    /* Signed digits in [-2^(c-1), 2^(c-1)]: a window above half its range borrows from the next. */
    for (uint32_t i = 0; i < terms; i++)
    {
        uint32_t carry = 0;
        for (int j = 0; j < digits; j++)
        {
            int32_t v = (int32_t)(window_bits(&MsmScalar[i], j * c, c) + carry);
            carry = 0;
            if (v > buckets)
            {
                v -= 1 << c;
                carry = 1;
            }
            MsmDigits[j][i] = (int16_t)v;
        }
    }
    if (FieldHints.active)
    {
        msm_fill_hinted(terms, digits, buckets, f);
        return msm_sum_hinted(digits, buckets, c, f);
    }
    msm_fill(terms, digits, buckets, f);

    /* At infinity, whole, as the sums below. */
    jpoint acc;
    memset(&acc, 0, sizeof(acc));
    /* For Eva: the windows and their buckets taken together, not one by one: they only read the buckets. */
    /*@ loop unroll 0; */
    for (int j = digits - 1; j >= 0; j--)
    {
        if (!is_zero(&acc.z))
            for (int k = 0; k < c; k++)
                jdouble0(&acc, &acc, f);
        /* sum b * bucket[b - 1] as a running sum from the top bucket down. */
        /* At infinity, whole: no analysis follows that x and y are read only once z is set. */
        jpoint running, total;
        memset(&running, 0, sizeof(running));
        memset(&total, 0, sizeof(total));
        /*@ loop unroll 0; */
        for (int b = buckets - 1; b >= 0; b--)
        {
            const apoint *q = &MsmBucket[j * buckets + b];
            if (MsmFilled[j * buckets + b])
            {
                if (is_zero(&running.z))
                {
                    running.x = q->x;
                    running.y = q->y;
                    running.z = f->one;
                }
                else
                    jadd_ge(&running, q, f);
            }
            jadd_jacobian(&running, &MsmSpill[j * buckets + b], f);
            jadd_jacobian(&total, &running, f);
        }
        jadd_jacobian(&acc, &total, f);
    }
    return is_zero(&acc.z);
}

/* Sets the terms of signature i at MsmBase[3 i]: R, then Q and lambda Q, their scalars filled in later. */
static int verify_parse(uint32_t i, const uint8_t sig[64], uint8_t recid, const uint8_t key[64], const uint8_t ry[32],
                        const curve *cv)
{
    const mont_ctx *f = &cv->p;
    u256d r, s, x, y, qx, qy;
    from_be(&r, sig);
    from_be(&s, sig + 32);
    if (recid > 3 || !in_scalar_range(&r, cv) || !in_scalar_range(&s, cv))
        return 0;
    x = r;
    if (recid & 2)
    {
        u256d nn = cv->n.n;
        if (u256_op(&x, &nn, U256_ADD))
            return 0;
    }
    from_be(&y, ry);
    from_be(&qx, key);
    from_be(&qy, key + 32);
    if (!less(&x, &f->n) || !less(&y, &f->n) || !less(&qx, &f->n) || !less(&qy, &f->n))
        return 0;
    if ((y.w[0] & 1) != (recid & 1u))
        return 0;

    apoint *rp = &MsmBase[3 * i], *q = &MsmBase[3 * i + 1];
    mont_to(&rp->x, &x, f);
    mont_to(&rp->y, &y, f);
    mont_to(&q->x, &qx, f);
    mont_to(&q->y, &qy, f);
    if (!on_curve(&rp->x, &rp->y, cv) || !on_curve(&q->x, &q->y, cv))
        return 0;
    mont_to(&VerifyS[i], &s, &cv->n);
    return 1;
}

static int verify_chunk(const uint8_t *msgs, const uint8_t *sigs, const uint8_t *recids, const uint8_t *keys,
                        const uint8_t *rys, const uint8_t *weights, uint32_t count)
{
    const curve *cv = get_curve(&CurveK1, &CurveK1Ready, &K1);
    const mont_ctx *f = &cv->p;
    const mont_ctx *n = &cv->n;
    glv_init_constants(cv);
    u256d zero = {{0}};

    u256d product = n->one;
    for (uint32_t i = 0; i < count; i++)
    {
        if (!verify_parse(i, sigs + 64 * i, recids[i], keys + 64 * i, rys + 32 * i, cv))
            return 0;
        VerifyPrefix[i] = product;
        mont_mul(&product, &product, &VerifyS[i], n);
    }
    u256d inv;
    inverse(&inv, &product, n);

    u256d gsum = zero;
    for (uint32_t i = count; i-- > 0;)
    {
        u256d w, e, rm, z, zm, t, k;
        mont_mul(&w, &inv, &VerifyPrefix[i], n);
        mont_mul(&inv, &inv, &VerifyS[i], n);

        z = zero;
        for (int b = 0; b < 4; b++)
        {
            const uint8_t *p = weights + 16 * i + 4 * b;
            z.w[b] = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
        }
        /* A zero weight would drop its signature from the sum. */
        z.w[0] |= 1;
        MsmScalar[3 * i] = z;
        mont_to(&zm, &z, n);

        /* G's scalar sums z e / s; Q's is -z r / s. */
        hash_to_scalar(&e, msgs + 32 * i, cv);
        mont_mul(&t, &e, &w, n);
        mont_mul(&t, &t, &zm, n);
        mont_add(&gsum, &gsum, &t, n);
        from_be(&rm, sigs + 64 * i);
        mont_to(&rm, &rm, n);
        mont_mul(&t, &rm, &w, n);
        mont_mul(&t, &t, &zm, n);
        mont_sub(&t, &zero, &t, n);
        mont_from(&k, &t, n);

        apoint *q = &MsmBase[3 * i + 1], *lq = &MsmBase[3 * i + 2];
        int neg1, neg2;
        split_lambda(&MsmScalar[3 * i + 1], &neg1, &MsmScalar[3 * i + 2], &neg2, &k, n);
        MUL(&lq->x, &q->x, &Glv.beta);
        lq->y = q->y;
        if (neg2)
            SUB(&lq->y, &zero, &q->y);
        if (neg1)
            SUB(&q->y, &zero, &q->y);
    }

    /* -sum z e / s against G and lambda G. */
    u256d k;
    mont_sub(&gsum, &zero, &gsum, n);
    mont_from(&k, &gsum, n);
    uint32_t g = 3 * count;
    int neg1, neg2;
    split_lambda(&MsmScalar[g], &neg1, &MsmScalar[g + 1], &neg2, &k, n);
    apoint *gp = &MsmBase[g], *lgp = &MsmBase[g + 1];
    gp->x = cv->gx;
    gp->y = cv->gy;
    MUL(&lgp->x, &gp->x, &Glv.beta);
    lgp->y = gp->y;
    if (neg2)
        SUB(&lgp->y, &zero, &gp->y);
    if (neg1)
        SUB(&gp->y, &zero, &gp->y);

    return msm_is_infinity(3 * count + 2, cv);
}

int airbender_secp256k1_verify_batch(const uint8_t *msgs, const uint8_t *sigs, const uint8_t *recids,
                                     const uint8_t *keys, const uint8_t *rys, const uint8_t *weights, uint32_t count)
{
    uint32_t batch = FieldHints.active ? VerifyBatch : VerifyBatchUnhinted;
    for (uint32_t done = 0; done < count; done += batch)
    {
        uint32_t now = count - done < batch ? count - done : batch;
        if (!verify_chunk(msgs + 32 * done, sigs + 64 * done, recids + done, keys + 64 * done, rys + 32 * done,
                          weights + 16 * done, now))
            return 0;
    }
    return 1;
}

zkvm_status zkvm_secp256r1_verify(const uint8_t msg[32], const uint8_t sig[64], const uint8_t pubkey[64],
                                  bool *verified)
{
    const curve *cv = get_curve(&CurveR1, &CurveR1Ready, &R1);
    const mont_ctx *n = &cv->n;
    *verified = false;

    u256d r, s, qx, qy;
    from_be(&r, sig);
    from_be(&s, sig + 32);
    from_be(&qx, pubkey);
    from_be(&qy, pubkey + 32);
    if (!in_scalar_range(&r, cv) || !in_scalar_range(&s, cv))
        return ZKVM_EOK;
    if (!less(&qx, &cv->p.n) || !less(&qy, &cv->p.n) || (is_zero(&qx) && is_zero(&qy)))
        return ZKVM_EOK;

    jpoint q;
    mont_to(&q.x, &qx, &cv->p);
    mont_to(&q.y, &qy, &cv->p);
    q.z = cv->p.one;
    if (!on_curve(&q.x, &q.y, cv))
        return ZKVM_EOK;

    u256d e, rm, sm, w, u1, u2;
    hash_to_scalar(&e, msg, cv);
    mont_to(&rm, &r, n);
    mont_to(&sm, &s, n);
    inverse(&w, &sm, n);
    mont_mul(&u1, &e, &w, n);
    mont_mul(&u2, &rm, &w, n);
    mont_from(&u1, &u1, n);
    mont_from(&u2, &u2, n);

    jpoint rp;
    double_mul(&rp, &u1, &u2, &q, cv);
    if (is_zero(&rp.z))
        return ZKVM_EOK;

    u256d x, y;
    to_affine(&x, &y, &rp, cv);
    if (!less(&x, &n->n))
        u256_op(&x, &n->n, U256_SUB);
    *verified = equal(&x, &r);
    return ZKVM_EOK;
}
