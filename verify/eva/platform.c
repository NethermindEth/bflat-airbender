/*
 * Eva harness of src/platform_airbender.c, the platform the guest links, and the tries of src/mpt.c it includes.
 *
 * The byte buffers lie at fixed addresses in RAM (run_eva.sh gives Eva the range as valid memory with
 * -absolute-valid-range), so that Eva knows their alignment, which the copies and the sponges test: a buffer at an
 * address of its own, as a variable, would be of unknown alignment to Eva. A source may be read to the end of its last
 * aligned word, which the sources say; the harness puts its buffers' ends anywhere, up to the end of the range, which
 * is word aligned, so a read past the last word of a buffer is a read past the range, and an alarm.
 *
 * Lengths and alignments are split, each analysed on its own: a copy or a hash relates its length, its alignment and
 * its addresses, which Eva follows per value but not across an interval of them.
 */
#include "../../src/platform_airbender.c"
#include "__fc_builtin.h"

uint32_t airbender_output[16];
field_hints FieldHints;

enum
{
    Ram = 0x4000000,       /* the start of RAM: RamStart of the source */
    RamSize = 0x10000,     /* the range run_eva.sh makes valid, from Ram */
    Low = Ram + 64,        /* buffers start past the first 64 bytes, as copy_long asks of a delegated source */
    MaxHash = 300,         /* more than two rate blocks */
    Out = Ram + RamSize - 64
};

/* An address in [lo, hi - len] that is `align` modulo 4 (or 32 for wide), and so a buffer of len bytes that ends by
   hi at the latest. */
static uintptr_t place(uintptr_t lo, uintptr_t hi, size_t len, uint32_t align, uint32_t modulus)
{
    uintptr_t at = lo + modulus * Frama_C_unsigned_int_interval(0, (uint32_t)((hi - len - lo - align) / modulus)) + align;
    return at;
}

/* Keccak-256 of up to MaxHash bytes at any address and alignment into an output at any alignment. */
void eva_keccak256(void)
{
    size_t len = Frama_C_unsigned_int_interval(0, MaxHash);
    uint32_t a = Frama_C_unsigned_int_interval(0, 3), o = Frama_C_unsigned_int_interval(0, 3);
    /*@ split len; */
    /*@ split a; */
    /*@ split o; */
    const uint8_t *data = (const uint8_t *)place(Low, Out, len, a, 4);
    uint8_t *out = (uint8_t *)(Out + o);
    airbender_keccak256(data, len, out);
}

/* The same over input laid out as EVM memory, which starts on an aligned word. */
void eva_keccak256_laid_out(void)
{
    size_t len = Frama_C_unsigned_int_interval(0, MaxHash);
    uint32_t o = Frama_C_unsigned_int_interval(0, 3);
    /*@ split len; */
    /*@ split o; */
    const uint8_t *data = (const uint8_t *)place(Low, Out, (len + 3) & ~(size_t)3, 0, 4);
    airbender_keccak256_laid_out(data, len, (uint8_t *)(Out + o));
}

/* The permutation, through a copy and in place. */
static uint64_t Lanes[32];
void eva_keccak_f1600(void)
{
    for (int i = 0; i < 32; i++)
        Lanes[i] = Frama_C_unsigned_long_long_interval(0, 0xffffffffffffffffull);
    keccak_f1600(Lanes);
    airbender_keccak_f1600_in_place(Lanes);
}

/* The bloom of any 20- or 32-byte input, with or without a master bloom, any number of times (its memo persists). */
static uint8_t Bloom[256], Master[256];
void eva_bloom(void)
{
    do
    {
        uint32_t len = Frama_C_nondet(0, 1) ? 20 : 32, a = Frama_C_unsigned_int_interval(0, 3);
        /*@ split len; */
        /*@ split a; */
        uint8_t *data = (uint8_t *)place(Low, Out, len, a, 4);
        for (uint32_t i = 0; i < len; i++)
            data[i] = Frama_C_unsigned_char_interval(0, 255);
        airbender_bloom_set(Bloom, Frama_C_nondet(0, 1) ? Master : 0, data, len);
    } while (Frama_C_nondet(0, 1));
}

/* The public output: up to 32 bytes; more fails. */
static uint8_t Output[33];
void eva_output(void)
{
    for (int i = 0; i < 33; i++)
        Output[i] = Frama_C_unsigned_char_interval(0, 255);
    write_output(Output, Frama_C_unsigned_int_interval(0, 33));
    sys_write(1, Output, Frama_C_unsigned_int_interval(0, 33));
}

/* The u256 delegation for managed code. */
static u256d A, B;
void eva_u256(void)
{
    airbender_u256_op(&A, &B, U256_ADD);
}

/* Copies of any length up to MaxCopy between disjoint buffers at any alignment, by memcpy and by memmove: short ones
   with each length and word alignment on its own, long ones (copy_long and the delegation's blocks) with each block
   alignment of both. A buffer starts at a fixed place, or ends at the end of its area, which is word aligned: a read
   past the last word of the source would be past the area, and an alarm. */
enum
{
    MaxShort = 127,
    MaxCopy = 200,
    Src = Low,
    Dst = Ram + RamSize / 2
};
/* The address of a buffer of len bytes that is `align` modulo `modulus`: from lo, or with at_end ending by hi. */
static uintptr_t fixed(uintptr_t lo, uintptr_t hi, size_t len, uint32_t align, uint32_t modulus, int at_end)
{
    if (!at_end)
        return lo + align;
    return ((hi - len - align) & ~(uintptr_t)(modulus - 1)) + align;
}
static void copy(size_t n, uint32_t a, uint32_t b, uint32_t modulus)
{
    int s_end = Frama_C_nondet(0, 1), d_end = Frama_C_nondet(0, 1);
    /*@ split s_end; */
    /*@ split d_end; */
    const uint8_t *s = (const uint8_t *)fixed(Src, Dst, n, a, modulus, s_end);
    uint8_t *d = (uint8_t *)fixed(Dst, Out, n, b, modulus, d_end);
    if (Frama_C_nondet(0, 1))
        __wrap_memcpy(d, s, n);
    else
        __wrap_memmove(d, s, n);
}
void eva_memcpy_short(void)
{
    size_t n = Frama_C_unsigned_int_interval(0, MaxShort);
    uint32_t a = Frama_C_unsigned_int_interval(0, 3), b = Frama_C_unsigned_int_interval(0, 3);
    /*@ split n; */
    /*@ split a; */
    /*@ split b; */
    copy(n, a, b, 4);
}
/* Long copies: every block alignment of the source and of the destination, at lengths that take one to six blocks
   of the delegation with each kind of tail (none, a byte, some words and bytes, a block less a byte). */
static const size_t LongLengths[] = {128, 129, 131, 159, 160, 200};
void eva_memcpy_long(void)
{
    size_t n = LongLengths[Frama_C_unsigned_int_interval(0, sizeof LongLengths / sizeof LongLengths[0] - 1)];
    uint32_t a = Frama_C_unsigned_int_interval(0, 31), b = Frama_C_unsigned_int_interval(0, 31);
    /*@ split n; */
    /*@ split a; */
    /*@ split b; */
    copy(n, a, b, 32);
}
/* memmove between overlapping places, the destination before the source or after it: a short copy either way, a long
   one to the libc's. */
void eva_memmove_overlap(void)
{
    size_t n = Frama_C_unsigned_int_interval(0, MaxCopy);
    uint32_t a = Frama_C_unsigned_int_interval(0, 7), b = Frama_C_unsigned_int_interval(0, 7);
    /*@ split n; */
    /*@ split a; */
    /*@ split b; */
    __wrap_memmove((uint8_t *)(Src + a), (const uint8_t *)(Src + b), n);
}

/* The end of a run. */
void eva_exit(void)
{
    airbender_exit(Frama_C_int_interval(-1, 1));
}
