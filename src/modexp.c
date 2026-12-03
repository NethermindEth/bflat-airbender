/*
 * MODEXP (EIP-198) on 32-bit limbs: left-to-right square-and-multiply, each product reduced
 * with Knuth's algorithm D.
 *
 * Operands are capped at 1024 bytes, the EIP-7823 bound from Osaka on, which keeps every
 * buffer static: the runtime has no allocator to lend. Larger operands fail.
 */

#include "mont.h"
#include "zkvm.h"

enum
{
    MaxBytes = 1024,
    MaxLimbs = MaxBytes / 4
};

/*@ // Bit facts the provers do not find. verify/cbmc/modexp_bits.c proves each for every value, and verify/modexp.opts
    // leaves them out of the WP run.
    lemma or_lower_bound: \forall integer a, b; 0 <= a <= 0xffffffffffffffff && 0 <= b <= 0xffffffffffffffff ==>
        (a | b) >= a && (a | b) >= b;
    // divisor >> 16 != 0, as WP states it.
    lemma top_half_nonzero: \forall integer d; 0x80000000 <= d <= 0xffffffff ==> (0xffff0000 & d) != 0;
    lemma asr32_sign: \forall integer t; -0x100000000 <= t <= 0xffffffff ==> (t >> 32) == (t < 0 ? -1 : 0);
*/

static uint32_t ModLimbs[MaxLimbs];
static uint32_t Acc[MaxLimbs];
static uint32_t Base[MaxLimbs];
static uint32_t Product[2 * MaxLimbs + 1];
static uint32_t NormMod[MaxLimbs];

/* Limb arrays cleared and copied as limbs: clang makes the loops memset and memcpy again, and the proof sees the
   limbs it writes. */
/*@ requires \valid(r + (0 .. n - 1));
    assigns r[0 .. n - 1];
    ensures \forall integer i; 0 <= i < n ==> r[i] == 0; */
static inline void limbs_zero(uint32_t *r, size_t n)
{
    /*@ loop invariant 0 <= i <= n;
        loop invariant \forall integer j; 0 <= j < i ==> r[j] == 0;
        loop assigns i, r[0 .. n - 1];
        loop variant n - i; */
    for (size_t i = 0; i < n; i++)
        r[i] = 0;
}

/*@ requires \valid(r + (0 .. n - 1)) && \valid_read(a + (0 .. n - 1)) && \separated(r + (0 .. n - 1), a + (0 .. n - 1));
    assigns r[0 .. n - 1]; */
static inline void limbs_copy(uint32_t *r, const uint32_t *a, size_t n)
{
    /*@ loop invariant 0 <= i <= n;
        loop assigns i, r[0 .. n - 1];
        loop variant n - i; */
    for (size_t i = 0; i < n; i++)
        r[i] = a[i];
}

/*@ // The head of a tape of hints that is not empty can be read, and is apart from what the tape is apart from.
    lemma tape_head_valid{L}:
        \forall u256d *next, *end; field_tape_ok(next, end) && next != end ==> \valid_read(next);
    lemma tape_head_apart{L}:
        \forall u256d *next, *end, *x; field_tape_ok(next, end) && next != end && field_tape_apart(next, end, x) ==>
            \separated(x, next);
*/

/* Big-endian bytes to little-endian limbs; returns the limb count without leading zero limbs. */
/*@ requires 0 < cap <= 2 * MaxLimbs + 1 && len <= MaxBytes && len <= 4 * cap;
    requires \valid(r + (0 .. cap - 1)) && \valid_read(in + (0 .. len - 1));
    requires \separated(r + (0 .. cap - 1), in + (0 .. len - 1));
    assigns r[0 .. cap - 1];
    ensures 0 <= \result <= cap && \result <= MaxLimbs;
    ensures \result > 0 ==> r[\result - 1] != 0; */
static size_t load(uint32_t *r, size_t cap, const uint8_t *in, size_t len)
{
    limbs_zero(r, cap);
    /*@ loop invariant 0 <= i <= len;
        loop assigns i, r[0 .. cap - 1];
        loop variant len - i; */
    for (size_t i = 0; i < len; i++)
    {
        size_t bit = (len - 1 - i) * 8;
        r[bit / 32] |= (uint32_t)in[i] << (bit % 32);
    }
    size_t n = (len + 3) / 4;
    /*@ loop invariant 0 <= n <= (len + 3) / 4;
        loop assigns n;
        loop variant n; */
    while (n > 0 && r[n - 1] == 0)
        n--;
    return n;
}

/* The shift that moves the top set bit of x to bit 31. */
/*@ requires x != 0;
    assigns \result \from x;
    ensures 0 <= \result <= 31;
    ensures normalized: (uint32_t)(x << \result) >= 0x80000000; */
static inline unsigned norm_shift(uint32_t x)
{
    return (unsigned)__builtin_clz(x);
}

/* high:low / divisor, for a divisor with its top bit set and above high; the remainder in *remainder.
   Hacker's Delight divlu: two 32-bit divisions by the divisor's top half, each corrected at most twice. */
/*@ requires divisor >= 0x80000000 && \valid(remainder);
    assigns *remainder; */
static uint32_t divide_normalized(uint32_t high, uint32_t low, uint32_t divisor, uint32_t *remainder)
{
    const uint32_t base = 1u << 16;
    uint32_t vn1 = divisor >> 16, vn0 = divisor & 0xFFFF;
    uint32_t un1 = low >> 16, un0 = low & 0xFFFF;

    uint32_t q1 = high / vn1;
    uint32_t rhat = high - q1 * vn1;
    /*@ loop assigns q1, rhat;
        loop variant q1; */
    while (q1 >= base || q1 * vn0 > ((rhat << 16) | un1))
    {
        q1--;
        rhat += vn1;
        if (rhat >= base)
            break;
    }

    uint32_t un21 = (high << 16) + un1 - q1 * divisor;
    uint32_t q0 = un21 / vn1;
    rhat = un21 - q0 * vn1;
    /*@ loop assigns q0, rhat;
        loop variant q0; */
    while (q0 >= base || q0 * vn0 > ((rhat << 16) | un0))
    {
        q0--;
        rhat += vn1;
        if (rhat >= base)
            break;
    }

    *remainder = (un21 << 16) + un0 - q0 * divisor;
    return (q1 << 16) | q0;
}

/* r = num mod m, num has numLen limbs and is destroyed; m has mLen > 0 limbs, top limb non-zero. */
/*@ requires 0 < mLen <= MaxLimbs && numLen <= 2 * MaxLimbs;
    requires \valid(r + (0 .. mLen - 1)) && \valid(num + (0 .. numLen)) && \valid_read(m + (0 .. mLen - 1));
    requires m[mLen - 1] != 0;
    requires \separated(r + (0 .. mLen - 1), num + (0 .. numLen), NormMod + (0 .. MaxLimbs - 1));
    requires \separated(num + (0 .. numLen), m + (0 .. mLen - 1), NormMod + (0 .. MaxLimbs - 1));
    requires \separated(m + (0 .. mLen - 1), NormMod + (0 .. MaxLimbs - 1));
    assigns r[0 .. mLen - 1], num[0 .. numLen], NormMod[0 .. mLen - 1]; */
static void reduce(uint32_t *r, uint32_t *num, size_t numLen, const uint32_t *m, size_t mLen)
{
    if (numLen < mLen)
    {
        limbs_zero(r, mLen);
        limbs_copy(r, num, numLen);
        return;
    }

    if (mLen == 1)
    {
        uint64_t rem = 0;
        /*@ loop invariant 0 <= i <= numLen;
            loop assigns i, rem;
            loop variant i; */
        for (size_t i = numLen; i-- > 0;)
            rem = ((rem << 32) | num[i]) % m[0];
        r[0] = (uint32_t)rem;
        return;
    }

    /* D1: normalise so the divisor's top bit is set. */
    unsigned shift = norm_shift(m[mLen - 1]);
    /*@ loop invariant 0 <= i <= mLen;
        loop invariant i < mLen ==> NormMod[mLen - 1] >= 0x80000000;
        loop assigns i, NormMod[0 .. mLen - 1];
        loop variant i; */
    for (size_t i = mLen; i-- > 0;)
    {
        NormMod[i] = (m[i] << shift) | (shift && i > 0 ? m[i - 1] >> (32 - shift) : 0);
        //@ assert i == mLen - 1 ==> NormMod[i] >= 0x80000000;
    }
    num[numLen] = shift ? num[numLen - 1] >> (32 - shift) : 0;
    /*@ loop invariant 0 <= i <= numLen;
        loop assigns i, num[0 .. numLen - 1];
        loop variant i; */
    for (size_t i = numLen; i-- > 0;)
        num[i] = (num[i] << shift) | (shift && i > 0 ? num[i - 1] >> (32 - shift) : 0);

    /*@ loop invariant 0 <= j <= numLen - mLen + 1;
        loop assigns j, num[0 .. numLen];
        loop variant j; */
    for (size_t j = numLen - mLen + 1; j-- > 0;)
    {
        /* D3: estimate the quotient digit from the top two limbs. The top limb is at most the divisor's, so the
           estimate fits a limb once capped, and comes from two 32-bit divisions rather than a 64-bit one. */
        uint32_t qhat;
        uint64_t rhat;
        if (num[j + mLen] >= NormMod[mLen - 1])
        {
            qhat = UINT32_MAX;
            rhat = (uint64_t)num[j + mLen - 1] + NormMod[mLen - 1];
        }
        else
        {
            uint32_t r;
            qhat = divide_normalized(num[j + mLen], num[j + mLen - 1], NormMod[mLen - 1], &r);
            rhat = r;
        }
        /*@ loop assigns qhat, rhat;
            loop variant qhat; */
        while (!(rhat >> 32) && (uint64_t)qhat * NormMod[mLen - 2] > ((rhat << 32) | num[j + mLen - 2]))
        {
            //@ assert qhat > 0;
            qhat--;
            rhat += NormMod[mLen - 1];
        }

        /* D4: multiply and subtract. */
        int64_t borrow = 0;
        uint64_t carry = 0;
        /*@ loop invariant 0 <= i <= mLen;
            loop invariant -1 <= borrow <= 0;
            loop invariant carry < 0x100000000;
            loop assigns i, borrow, carry, num[j .. j + mLen - 1];
            loop variant mLen - i; */
        for (size_t i = 0; i < mLen; i++)
        {
            uint64_t p = (uint64_t)qhat * NormMod[i] + carry;
            carry = p >> 32;
            int64_t t = (int64_t)num[i + j] - (int64_t)(uint32_t)p + borrow;
            num[i + j] = (uint32_t)t;
            //@ assert -0x100000000 <= t <= 0xffffffff;
            borrow = t >> 32;
            //@ assert borrow == (t < 0 ? -1 : 0);
        }
        int64_t t = (int64_t)num[j + mLen] - (int64_t)carry + borrow;
        num[j + mLen] = (uint32_t)t;

        /* D6: add back when the estimate was one too large. */
        if (t < 0)
        {
            uint64_t c = 0;
            /*@ loop invariant 0 <= i <= mLen;
                loop invariant c <= 1;
                loop assigns i, c, num[j .. j + mLen - 1];
                loop variant mLen - i; */
            for (size_t i = 0; i < mLen; i++)
            {
                c += (uint64_t)num[i + j] + NormMod[i];
                num[i + j] = (uint32_t)c;
                c >>= 32;
            }
            num[j + mLen] += (uint32_t)c;
        }
    }

    /* D8: unnormalise the remainder. */
    /*@ loop invariant 0 <= i <= mLen;
        loop assigns i, r[0 .. mLen - 1];
        loop variant mLen - i; */
    for (size_t i = 0; i < mLen; i++)
        r[i] = (num[i] >> shift) | (shift && i + 1 < mLen + 1 ? (uint32_t)((uint64_t)num[i + 1] << (32 - shift)) : 0);
}

/*@ requires 0 < mLen <= MaxLimbs;
    requires \valid(r + (0 .. mLen - 1)) && \valid_read(a + (0 .. mLen - 1)) && \valid_read(b + (0 .. mLen - 1));
    requires \valid_read(m + (0 .. mLen - 1)) && m[mLen - 1] != 0;
    requires \separated(r + (0 .. mLen - 1), Product + (0 .. 2 * MaxLimbs), NormMod + (0 .. MaxLimbs - 1));
    requires \separated(a + (0 .. mLen - 1), Product + (0 .. 2 * MaxLimbs));
    requires \separated(b + (0 .. mLen - 1), Product + (0 .. 2 * MaxLimbs));
    requires \separated(m + (0 .. mLen - 1), Product + (0 .. 2 * MaxLimbs), NormMod + (0 .. MaxLimbs - 1));
    assigns r[0 .. mLen - 1], Product[0 .. 2 * mLen], NormMod[0 .. mLen - 1]; */
static void mul_mod(uint32_t *r, const uint32_t *a, const uint32_t *b, const uint32_t *m, size_t mLen)
{
    limbs_zero(Product, 2 * mLen + 1);
    /*@ loop invariant 0 <= i <= mLen;
        loop assigns i, Product[0 .. 2 * mLen];
        loop variant mLen - i; */
    for (size_t i = 0; i < mLen; i++)
    {
        uint64_t carry = 0;
        /*@ loop invariant 0 <= j <= mLen;
            loop invariant carry < 0x100000000;
            loop assigns j, carry, Product[i .. i + mLen - 1];
            loop variant mLen - j; */
        for (size_t j = 0; j < mLen; j++)
        {
            carry += (uint64_t)a[i] * b[j] + Product[i + j];
            Product[i + j] = (uint32_t)carry;
            carry >>= 32;
        }
        Product[i + mLen] = (uint32_t)carry;
    }
    reduce(r, Product, 2 * mLen, m, mLen);
}

/*
 * An odd modulus of at most 1024 bits: Montgomery exponentiation on the u256 delegation, R = 2^(256 k)
 * for k 256-bit digits, by 4-bit windows. A product accumulates digit by digit in T, 2k + 1 digits, and
 * every row adds the multiple of the modulus that clears its lowest digit (CIOS on 256-bit words). R mod m
 * and R^2 mod m come from the division above.
 */
enum
{
    MaxDigits = 4
};

static mont_ctx MontSingle;
static u256d MontN[MaxDigits], MontNPrime, MontZero2, MontX, MontM2, MontT[2 * MaxDigits + 1], MontD[MaxDigits + 1];
static u256d MontTable[16][MaxDigits], MontValue[MaxDigits], MontR2[MaxDigits], MontOne[MaxDigits];
/* Scratch of mont_pow_windows (MontUnit), mont_inverse (MontInvT, MontInvTwo), inverse_hinted (MontHint*) and
   zkvm_modexp (MontComputed): in RAM, as the delegation needs, and named, so that their contracts can. */
static u256d MontUnit[MaxDigits], MontInvT, MontInvTwo, MontHintValue, MontHintY, MontHintProduct, MontHintUnit,
    MontComputed;

/* T[d..] += *v. The carry stops within T, which holds the whole product: the bound on d only states it. */
/*@ requires 0 <= d <= 2 * MaxDigits && \valid_read(v) && \separated(v, MontT + (0 .. 2 * MaxDigits));
    assigns MontT[d .. 2 * MaxDigits]; */
static void accumulate_digit(int d, const u256d *v)
{
    uint32_t carry = u256_op(&MontT[d], v, U256_ADD);
    /*@ loop invariant \at(d, Pre) <= d <= 2 * MaxDigits;
        loop assigns d, carry, MontT[\at(d, Pre) .. 2 * MaxDigits];
        loop variant 2 * MaxDigits - d; */
    while (carry && d < 2 * MaxDigits)
        carry = u256_op(&MontT[++d], &MontZero2, U256_ADD | U256_CARRY);
}

/*@ requires 0 < k <= MaxDigits;
    requires \valid(r + (0 .. k - 1)) && \valid_read(a + (0 .. k - 1)) && \valid_read(b + (0 .. k - 1));
    requires \separated(r + (0 .. k - 1), MontT + (0 .. 2 * MaxDigits), MontD + (0 .. MaxDigits), &MontX, &MontM2,
                         &MontZero2, &MontNPrime, MontN + (0 .. MaxDigits - 1));
    requires \separated(a + (0 .. k - 1), MontT + (0 .. 2 * MaxDigits), &MontX, &MontM2);
    requires \separated(b + (0 .. k - 1), MontT + (0 .. 2 * MaxDigits), &MontX, &MontM2);
    assigns r[0 .. k - 1], MontT[0 .. 2 * MaxDigits], MontD[0 .. MaxDigits], MontX, MontM2; */
static void mont_mul_multi(u256d *r, const u256d *a, const u256d *b, int k)
{
    /*@ loop invariant 0 <= d <= 2 * k + 1;
        loop assigns d, MontT[0 .. 2 * MaxDigits];
        loop variant 2 * k - d; */
    for (int d = 0; d <= 2 * k; d++)
        u256_op(&MontT[d], &MontZero2, U256_MEMCOPY);
    /*@ loop invariant 0 <= i <= k;
        loop assigns i, MontT[0 .. 2 * MaxDigits], MontX, MontM2;
        loop variant k - i; */
    for (int i = 0; i < k; i++)
    {
        /*@ loop invariant 0 <= j <= k;
            loop assigns j, MontT[0 .. 2 * MaxDigits], MontX;
            loop variant k - j; */
        for (int j = 0; j < k; j++)
        {
            u256_op(&MontX, &a[j], U256_MEMCOPY);
            u256_op(&MontX, &b[i], U256_MUL_LOW);
            accumulate_digit(i + j, &MontX);
            u256_op(&MontX, &a[j], U256_MEMCOPY);
            u256_op(&MontX, &b[i], U256_MUL_HIGH);
            accumulate_digit(i + j + 1, &MontX);
        }
        u256_op(&MontM2, &MontT[i], U256_MEMCOPY);
        u256_op(&MontM2, &MontNPrime, U256_MUL_LOW);
        /*@ loop invariant 0 <= j <= k;
            loop assigns j, MontT[0 .. 2 * MaxDigits], MontX;
            loop variant k - j; */
        for (int j = 0; j < k; j++)
        {
            u256_op(&MontX, &MontM2, U256_MEMCOPY);
            u256_op(&MontX, &MontN[j], U256_MUL_LOW);
            accumulate_digit(i + j, &MontX);
            u256_op(&MontX, &MontM2, U256_MEMCOPY);
            u256_op(&MontX, &MontN[j], U256_MUL_HIGH);
            accumulate_digit(i + j + 1, &MontX);
        }
    }

    /* The result, T[k..2k], is below 2N: subtract N once when that does not borrow. */
    uint32_t borrow = 0;
    /*@ loop invariant 0 <= d <= k && (borrow == 0 || borrow == 1);
        loop assigns d, borrow, MontD[0 .. MaxDigits];
        loop variant k - d; */
    for (int d = 0; d < k; d++)
    {
        u256_op(&MontD[d], &MontT[k + d], U256_MEMCOPY);
        borrow = u256_op(&MontD[d], &MontN[d], U256_SUB | (borrow ? U256_CARRY : 0));
    }
    const u256d *src = (borrow && u256_op(&MontT[2 * k], &MontZero2, U256_EQ)) ? &MontT[k] : MontD;
    /*@ loop invariant 0 <= d <= k;
        loop assigns d, r[0 .. k - 1];
        loop variant k - d; */
    for (int d = 0; d < k; d++)
        u256_op(&r[d], &src[d], U256_MEMCOPY);
}

/* Inline so mont_mul can resolve operand aliasing at each square or multiply. */
/*@ requires 0 < k <= MaxDigits;
    requires \valid(r + (0 .. k - 1)) && \valid_read(a + (0 .. k - 1)) && \valid_read(b + (0 .. k - 1));
    requires (r == a || \separated(r + (0 .. k - 1), a + (0 .. k - 1)));
    requires (r == b || \separated(r + (0 .. k - 1), b + (0 .. k - 1)));
    requires (a == b || \separated(a + (0 .. k - 1), b + (0 .. k - 1)));
    requires \separated(r + (0 .. k - 1), &MontSingle, MontT + (0 .. 2 * MaxDigits), MontD + (0 .. MaxDigits), &MontX,
                         &MontM2, &MontZero2, &MontNPrime, MontN + (0 .. MaxDigits - 1));
    requires \separated(a + (0 .. k - 1), &MontSingle, MontT + (0 .. 2 * MaxDigits), &MontX, &MontM2);
    requires \separated(b + (0 .. k - 1), &MontSingle, MontT + (0 .. 2 * MaxDigits), &MontX, &MontM2);
    assigns r[0 .. k - 1], MontSingle.t, MontSingle.hi, MontT[0 .. 2 * MaxDigits], MontD[0 .. MaxDigits], MontX, MontM2; */
MONT_INLINE void mont_mul_k(u256d *r, const u256d *a, const u256d *b, int k)
{
    if (k == 1)
        mont_mul(r, a, b, &MontSingle);
    else
        mont_mul_multi(r, a, b, k);
}

/*@ requires 0 < k <= MaxDigits && len <= 8 * k;
    requires \valid(r + (0 .. k - 1)) && \valid_read(limbs + (0 .. len - 1));
    assigns r[0 .. k - 1]; */
static void load_digits(u256d *r, const uint32_t *limbs, size_t len, int k)
{
    /*@ loop invariant 0 <= d <= k;
        loop assigns d, r[0 .. k - 1];
        loop variant k - d; */
    for (int d = 0; d < k; d++)
        /*@ loop invariant 0 <= w <= 8;
            loop assigns w, r[d].w[0 .. 7];
            loop variant 8 - w; */
        for (int w = 0; w < 8; w++)
        {
            size_t i = (size_t)(8 * d + w);
            r[d].w[w] = i < len ? limbs[i] : 0;
        }
}

/* One digit: load_digits with k = 1, for a digit that is a field of a struct, which WP does not see as an array. */
/*@ requires len <= 8 && \valid(r) && \valid_read(limbs + (0 .. len - 1));
    assigns *r; */
static inline void load_digit(u256d *r, const uint32_t *limbs, size_t len)
{
    load_digits(r, limbs, len, 1);
}

/*@ requires 0 < k <= MaxDigits && exp_len <= MaxBytes && \valid_read(exp + (0 .. exp_len - 1));
    requires \separated(exp + (0 .. exp_len - 1), MontValue + (0 .. MaxDigits - 1));
    assigns MontTable[..][..], MontValue[0 .. MaxDigits - 1], MontUnit[0 .. MaxDigits - 1],
            MontSingle.t, MontSingle.hi, MontT[0 .. 2 * MaxDigits], MontD[0 .. MaxDigits], MontX, MontM2; */
MONT_INLINE void mont_pow_windows(const uint8_t *exp, size_t exp_len, int k)
{
    /*@ loop invariant 0 <= d <= k;
        loop assigns d, MontTable[0][..];
        loop variant k - d; */
    for (int d = 0; d < k; d++)
        MontTable[0][d] = MontOne[d];
    mont_mul_k(MontTable[1], MontValue, MontR2, k);
    /*@ loop invariant 2 <= i <= 16;
        loop assigns i, MontTable[..][..], MontSingle.t, MontSingle.hi,
                     MontT[0 .. 2 * MaxDigits], MontD[0 .. MaxDigits], MontX, MontM2;
        loop variant 16 - i; */
    for (int i = 2; i < 16; i++)
        mont_mul_k(MontTable[i], MontTable[i - 1], MontTable[1], k);

    /*@ loop invariant 0 <= d <= k;
        loop assigns d, MontValue[0 .. MaxDigits - 1];
        loop variant k - d; */
    for (int d = 0; d < k; d++)
        MontValue[d] = MontOne[d];
    int started = 0;
    /*@ loop invariant 0 <= i <= exp_len;
        loop assigns i, started, MontValue[0 .. MaxDigits - 1], MontSingle.t, MontSingle.hi,
                     MontT[0 .. 2 * MaxDigits], MontD[0 .. MaxDigits], MontX, MontM2;
        loop variant exp_len - i; */
    for (size_t i = 0; i < exp_len; i++)
    {
        /*@ loop invariant -1 <= half <= 1;
            loop assigns half, started, MontValue[0 .. MaxDigits - 1], MontSingle.t, MontSingle.hi,
                         MontT[0 .. 2 * MaxDigits], MontD[0 .. MaxDigits], MontX, MontM2;
            loop variant half + 1; */
        for (int half = 1; half >= 0; half--)
        {
            uint32_t bits = (exp[i] >> (4 * half)) & 15;
            //@ assert 0 <= bits <= 15;
            if (started)
            {
                /*@ loop invariant 0 <= s <= 4;
                    loop assigns s, MontValue[0 .. MaxDigits - 1], MontSingle.t, MontSingle.hi,
                                 MontT[0 .. 2 * MaxDigits], MontD[0 .. MaxDigits], MontX, MontM2;
                    loop variant 4 - s; */
                for (int s = 0; s < 4; s++)
                    mont_mul_k(MontValue, MontValue, MontValue, k);
            }
            if (bits)
            {
                mont_mul_k(MontValue, MontValue, MontTable[bits], k);
                started = 1;
            }
        }
    }

    /* Out of the domain: times 1. */
    /*@ loop invariant 0 <= d <= k;
        loop assigns d, MontUnit[0 .. MaxDigits - 1];
        loop variant k - d; */
    for (int d = 0; d < k; d++)
        MontUnit[d] = (u256d){{d == 0 ? 1u : 0u}};
    mont_mul_k(MontValue, MontValue, MontUnit, k);
}

/* MontSingle.ninv = n^-1 mod 2^256 for the low digit n of the modulus, by Newton: n is its own inverse mod 8, and each
   step doubles the bits. */
/*@ requires \valid_read(n) && \separated(n, &MontSingle.ninv);
    assigns MontSingle.ninv, MontInvT, MontInvTwo; */
static void mont_inverse(const u256d *n)
{
    MontSingle.ninv = *n;
    /*@ loop invariant 0 <= step <= 7;
        loop assigns step, MontInvT, MontInvTwo, MontSingle.ninv;
        loop variant 7 - step; */
    for (int step = 0; step < 7; step++)
    {
        MontInvT = *n;
        u256_op(&MontInvT, &MontSingle.ninv, U256_MUL_LOW);
        MontInvTwo = (u256d){{2}};
        u256_op(&MontInvTwo, &MontInvT, U256_SUB);
        u256_op(&MontSingle.ninv, &MontInvTwo, U256_MUL_LOW);
    }
}

/*@ requires 0 < mLen <= 8 * MaxDigits && ModLimbs[mLen - 1] != 0;
    requires exp_len <= MaxBytes && \valid_read(exp + (0 .. exp_len - 1));
    requires acc == Acc && base == Base;
    requires \separated(exp + (0 .. exp_len - 1), MontValue + (0 .. MaxDigits - 1));
    assigns Acc[0 .. MaxLimbs - 1], Product[0 .. 2 * MaxLimbs], NormMod[0 .. MaxLimbs - 1], MontSingle, MontN[0 .. MaxDigits - 1],
            MontNPrime, MontOne[0 .. MaxDigits - 1], MontR2[0 .. MaxDigits - 1], MontValue[0 .. MaxDigits - 1],
            MontTable[..][..], MontUnit[0 .. MaxDigits - 1], MontInvT, MontInvTwo,
            MontT[0 .. 2 * MaxDigits], MontD[0 .. MaxDigits], MontX, MontM2; */
static void modexp_mont(uint32_t *acc, const uint32_t *base, const uint8_t *exp, size_t exp_len, size_t mLen)
{
    int k = (int)((mLen + 7) / 8);
    u256d *n = k == 1 ? &MontSingle.n : MontN;
    load_digits(n, ModLimbs, mLen, k);

    mont_inverse(&n[0]);
    if (k > 1)
    {
        MontNPrime = (u256d){{0}};
        u256_op(&MontNPrime, &MontSingle.ninv, U256_SUB);
    }

    /* R and R^2 mod N. */
    size_t rLimbs = (size_t)(8 * k);
    limbs_zero(Product, 2 * rLimbs + 1);
    Product[rLimbs] = 1;
    reduce(Acc, Product, rLimbs + 1, ModLimbs, mLen);
    load_digits(MontOne, Acc, mLen, k);
    limbs_zero(Product, 2 * rLimbs + 1);
    Product[2 * rLimbs] = 1;
    reduce(Acc, Product, 2 * rLimbs + 1, ModLimbs, mLen);
    load_digits(MontR2, Acc, mLen, k);

    load_digits(MontValue, base, mLen, k);
    /* Specialize the window loop once so each product uses its known digit path. */
    if (k == 1)
        mont_pow_windows(exp, exp_len, 1);
    else
        mont_pow_windows(exp, exp_len, k);
    /*@ loop invariant 0 <= i <= mLen;
        loop assigns i, Acc[0 .. MaxLimbs - 1];
        loop variant mLen - i; */
    for (size_t i = 0; i < mLen; i++)
        acc[i] = MontValue[i / 8].w[i % 8];
}

/* Primes of at most 256 bits, little-endian limbs, for which x^(m - 2) mod m is the inverse of x (Fermat): BN254's
   scalar and base fields, secp256k1's and P-256's base and scalar fields, BLS12-381's scalar field. SNARK verifiers
   invert modulo the BN254 scalar field this way. */
static const uint32_t InversePrimes[][8] = {
    {0xf0000001, 0x43e1f593, 0x79b97091, 0x2833e848, 0x8181585d, 0xb85045b6, 0xe131a029, 0x30644e72},
    {0xd87cfd47, 0x3c208c16, 0x6871ca8d, 0x97816a91, 0x8181585d, 0xb85045b6, 0xe131a029, 0x30644e72},
    {0xfffffc2f, 0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff},
    {0xd0364141, 0xbfd25e8c, 0xaf48a03b, 0xbaaedce6, 0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff},
    {0xffffffff, 0xffffffff, 0xffffffff, 0x00000000, 0x00000000, 0x00000000, 0x00000001, 0xffffffff},
    {0xfc632551, 0xf3b9cac2, 0xa7179e84, 0xbce6faad, 0xffffffff, 0xffffffff, 0x00000000, 0xffffffff},
    {0x00000001, 0xffffffff, 0xfffe5bfe, 0x53bda402, 0x09a1d805, 0x3339d808, 0x299d7d48, 0x73eda753},
};

enum
{
    InverseNotHinted = -1, /* not an inversion modulo one of InversePrimes, or no hint tape */
    InverseComputed = 0,   /* an inversion whose hint is missing or wrong: the caller computes it and gives it out */
    InverseDone = 1        /* acc holds the result */
};

/*
 * x^(m - 2) mod m, with m in ModLimbs (mLen limbs) one of InversePrimes, is the inverse of x. With a hint tape, the next
 * value y is the result when it is below m and x y = 1 mod m, checked as mont(x, y) = mont(1, 1): two Montgomery
 * products where the exponentiation takes some 340. x = 0 gives 0 and takes no hint.
 */
/*@ requires 0 < mLen <= 8 * MaxDigits;
    requires exp_len <= MaxBytes && \valid_read(exp + (0 .. exp_len - 1));
    requires acc == Acc && base == Base;
    requires FieldHints.active ==> field_tape_ok(FieldHints.next, FieldHints.end);
    requires FieldHints.active ==> field_tape_apart(FieldHints.next, FieldHints.end, &MontHintY);
    assigns Acc[0 .. MaxLimbs - 1], FieldHints.next, MontSingle, MontInvT, MontInvTwo, MontHintValue, MontHintY,
            MontHintProduct, MontHintUnit;
    ensures \result == InverseNotHinted || \result == InverseComputed || \result == InverseDone;
    ensures \result != InverseNotHinted ==> mLen <= 8; */
static int inverse_hinted(uint32_t *acc, const uint32_t *base, const uint8_t *exp, size_t exp_len, size_t mLen)
{
    if (!FieldHints.active || mLen > 8)
        return InverseNotHinted;
    uint32_t m[8] = {0};
    /*@ loop invariant 0 <= i <= mLen;
        loop assigns i, m[0 .. 7];
        loop variant mLen - i; */
    for (size_t i = 0; i < mLen; i++)
        m[i] = ModLimbs[i];
    int known = 0;
    /*@ loop invariant 0 <= p <= 7;
        loop assigns p, known;
        loop variant 7 - p; */
    for (size_t p = 0; p < sizeof(InversePrimes) / sizeof(InversePrimes[0]) && !known; p++)
    {
        uint32_t diff = 0;
        /*@ loop invariant 0 <= i <= 8;
            loop assigns i, diff;
            loop variant 8 - i; */
        for (int i = 0; i < 8; i++)
            diff |= m[i] ^ InversePrimes[p][i];
        known = diff == 0;
    }
    if (!known)
        return InverseNotHinted;

    /* The exponent, big-endian with any number of leading zero bytes, must be m - 2. */
    uint32_t e[8], borrow = 2;
    /*@ loop invariant 0 <= i <= 8;
        loop assigns i, borrow, e[0 .. 7];
        loop variant 8 - i; */
    for (int i = 0; i < 8; i++)
    {
        e[i] = m[i] - borrow;
        borrow = m[i] < borrow;
    }
    /*@ loop invariant 0 <= i <= exp_len;
        loop assigns i;
        loop variant exp_len - i; */
    for (size_t i = 0; i < exp_len; i++)
    {
        size_t bit = (exp_len - 1 - i) * 8;
        if (exp[i] != (bit < 256 ? (uint8_t)(e[bit / 32] >> (bit % 32)) : 0))
            return InverseNotHinted;
    }
    /*@ loop assigns bit;
        loop variant 256 - bit; */
    for (size_t bit = exp_len * 8; bit < 256; bit += 8)
        if ((uint8_t)(e[bit / 32] >> (bit % 32)) != 0)
            return InverseNotHinted;

    uint32_t nonzero = 0;
    /*@ loop invariant 0 <= i <= mLen;
        loop assigns i, nonzero;
        loop variant mLen - i; */
    for (size_t i = 0; i < mLen; i++)
        nonzero |= base[i];
    if (!nonzero)
    {
        limbs_zero(acc, mLen);
        return InverseDone;
    }

    if (FieldHints.next == FieldHints.end)
        return InverseComputed;
    //@ assert \valid_read(FieldHints.next) && \separated(FieldHints.next, &MontHintY);
    const u256d *y = FieldHints.next++;
    int below = 0;
    /*@ loop invariant -1 <= i <= 7;
        loop assigns i, below;
        loop variant i + 1; */
    for (int i = 7; i >= 0; i--)
        if (y->w[i] != m[i])
        {
            below = y->w[i] < m[i];
            break;
        }
    if (!below)
        return InverseComputed;

    load_digit(&MontSingle.n, ModLimbs, mLen);
    mont_inverse(&MontSingle.n);
    load_digit(&MontHintValue, base, mLen);
    u256_op(&MontHintY, y, U256_MEMCOPY);
    mont_mul(&MontHintProduct, &MontHintValue, &MontHintY, &MontSingle);
    MontHintUnit = (u256d){{1}};
    mont_mul(&MontHintUnit, &MontHintUnit, &MontHintUnit, &MontSingle);
    if (!u256_op(&MontHintProduct, &MontHintUnit, U256_EQ))
        return InverseComputed;
    /*@ loop invariant 0 <= i <= mLen;
        loop assigns i, Acc[0 .. MaxLimbs - 1];
        loop variant mLen - i; */
    for (size_t i = 0; i < mLen; i++)
        acc[i] = MontHintY.w[i];
    return InverseDone;
}

/* Any other modulus: square-and-multiply by the bits of the exponent, each product reduced by reduce. */
/*@ requires 0 < mLen <= MaxLimbs && ModLimbs[mLen - 1] != 0;
    requires exp_len <= MaxBytes && \valid_read(exp + (0 .. exp_len - 1));
    assigns Acc[0 .. MaxLimbs - 1], Product[0 .. 2 * MaxLimbs], NormMod[0 .. MaxLimbs - 1]; */
static void modexp_plain(const uint8_t *exp, size_t exp_len, size_t mLen)
{
    /* 1 mod m: zero when m is 1. */
    limbs_zero(Acc, mLen);
    Acc[0] = (mLen == 1 && ModLimbs[0] == 1) ? 0 : 1;

    /*@ loop invariant 0 <= i <= exp_len;
        loop assigns i, Acc[0 .. MaxLimbs - 1], Product[0 .. 2 * MaxLimbs], NormMod[0 .. MaxLimbs - 1];
        loop variant exp_len - i; */
    for (size_t i = 0; i < exp_len; i++)
    {
        /*@ loop invariant -1 <= bit <= 7;
            loop assigns bit, Acc[0 .. MaxLimbs - 1], Product[0 .. 2 * MaxLimbs], NormMod[0 .. MaxLimbs - 1];
            loop variant bit + 1; */
        for (int bit = 7; bit >= 0; bit--)
        {
            mul_mod(Acc, Acc, Acc, ModLimbs, mLen);
            if ((exp[i] >> bit) & 1)
                mul_mod(Acc, Acc, Base, ModLimbs, mLen);
        }
    }
}

/* The result, Acc (mLen limbs), as mod_len big-endian bytes. */
/*@ requires 0 < mLen <= MaxLimbs && mod_len <= MaxBytes && \valid(output + (0 .. mod_len - 1));
    requires \separated(output + (0 .. mod_len - 1), Acc + (0 .. MaxLimbs - 1));
    assigns output[0 .. mod_len - 1]; */
static void store(uint8_t *output, size_t mod_len, size_t mLen)
{
    /*@ loop invariant 0 <= i <= mod_len;
        loop assigns i, output[0 .. mod_len - 1];
        loop variant mod_len - i; */
    for (size_t i = 0; i < mod_len; i++)
    {
        size_t bit = (mod_len - 1 - i) * 8;
        output[i] = bit / 32 < mLen ? (uint8_t)(Acc[bit / 32] >> (bit % 32)) : 0;
    }
}

/*@ requires \valid_read(base + (0 .. base_len - 1)) && \valid_read(exp + (0 .. exp_len - 1));
    requires \valid_read(modulus + (0 .. mod_len - 1)) && \valid(output + (0 .. mod_len - 1));
    requires FieldHints.active ==> field_tape_ok(FieldHints.next, FieldHints.end);
    requires FieldHints.active ==> field_tape_apart(FieldHints.next, FieldHints.end, &MontHintY);
    // The operands are the caller's, apart from this file's buffers.
    requires \separated(output + (0 .. mod_len - 1), base + (0 .. base_len - 1), exp + (0 .. exp_len - 1),
                         modulus + (0 .. mod_len - 1));
    requires \separated(exp + (0 .. exp_len - 1), MontValue + (0 .. MaxDigits - 1));
    requires \separated(modulus + (0 .. mod_len - 1), ModLimbs + (0 .. MaxLimbs - 1));
    requires \separated(base + (0 .. base_len - 1), Product + (0 .. 2 * MaxLimbs));
    requires \separated(output + (0 .. mod_len - 1), Acc + (0 .. MaxLimbs - 1), ModLimbs + (0 .. MaxLimbs - 1));
*/
zkvm_status zkvm_modexp(const uint8_t *base, size_t base_len, const uint8_t *exp, size_t exp_len,
                        const uint8_t *modulus, size_t mod_len, uint8_t *output)
{
    if (base_len > MaxBytes || exp_len > MaxBytes || mod_len > MaxBytes)
        return ZKVM_EFAIL;

    memset(output, 0, mod_len);
    size_t mLen = load(ModLimbs, MaxLimbs, modulus, mod_len);
    if (mLen == 0)
        return ZKVM_EOK;

    size_t baseLen = load(Product, 2 * MaxLimbs + 1, base, base_len);
    reduce(Base, Product, baseLen, ModLimbs, mLen);

    if (mLen <= 8 * MaxDigits && (ModLimbs[0] & 1) && !(mLen == 1 && ModLimbs[0] == 1))
    {
        int inverse = inverse_hinted(Acc, Base, exp, exp_len, mLen);
        if (inverse != InverseDone)
            modexp_mont(Acc, Base, exp, exp_len, mLen);
        if (inverse == InverseComputed)
        {
            load_digit(&MontComputed, Acc, mLen);
            field_hint_emit(&MontComputed);
        }
    }
    else
    {
        modexp_plain(exp, exp_len, mLen);
    }

    store(output, mod_len, mLen);
    return ZKVM_EOK;
}
