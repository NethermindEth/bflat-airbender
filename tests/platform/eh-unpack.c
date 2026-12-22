/* The unpacker of the unwind tables (platform/eh.c) on the host:
 *   - LZ4 blocks with every kind of sequence, against the bytes they encode,
 *     whole and cut short at every length;
 *   - damaged blocks, which must fail or stop inside the buffer (ASan);
 *   - format 1: tables with both kinds of CIE and FDEs that share a function,
 *     put in the filtered form as patch_elf --pack-eh describes it, must come
 *     back as linked, index included; damaged ones must fail the run. */
#include <assert.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../platform/eh.c"

/* The linker's symbols: eh.c's lookups are not run here. */
const uint8_t __eh_pack_start[12];
uint8_t __eh_ram_start[1];
uint8_t __eh_ram_end[1];

static jmp_buf on_exit_jump;
static long exit_code;

void zkvm_platform_exit(long code)
{
    exit_code = code;
    longjmp(on_exit_jump, 1);
}

static uint32_t rng = 0x9e3779b9u;
static uint32_t next(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return rng;
}

/* An LZ4 block and the bytes it encodes. */
struct block {
    uint8_t *data;
    size_t len, cap;
    uint8_t *out;
    size_t out_len, out_cap;
};

static void put(struct block *b, uint8_t byte)
{
    if (b->len == b->cap) {
        b->cap = b->cap ? 2 * b->cap : 256;
        b->data = realloc(b->data, b->cap);
    }
    b->data[b->len++] = byte;
}

static void emit(struct block *b, uint8_t byte)
{
    if (b->out_len == b->out_cap) {
        b->out_cap = b->out_cap ? 2 * b->out_cap : 256;
        b->out = realloc(b->out, b->out_cap);
    }
    b->out[b->out_len++] = byte;
}

static void put_length(struct block *b, size_t n)
{
    for (; n >= 255; n -= 255)
        put(b, 255);
    put(b, (uint8_t)n);
}

/* One sequence: literals, then a match of match bytes from offset back (none
 * when match is 0, which only the last sequence may be). */
static void sequence(struct block *b, size_t literals, size_t offset, size_t match)
{
    size_t m = match ? match - LZ4_MIN_MATCH : 0;
    put(b, (uint8_t)((literals < 15 ? literals : 15) << 4 | (m < 15 ? m : 15)));
    if (literals >= 15)
        put_length(b, literals - 15);
    for (size_t i = 0; i < literals; i++) {
        uint8_t byte = (uint8_t)next();
        put(b, byte);
        emit(b, byte);
    }
    if (!match)
        return;
    put(b, (uint8_t)offset);
    put(b, (uint8_t)(offset >> 8));
    if (m >= 15)
        put_length(b, m - 15);
    for (size_t i = 0; i < match; i++)
        emit(b, b->out[b->out_len - offset]);
}

/* A random block: short and long literal runs, matches near and far, of
 * every alignment, and overlapping ones (offset < length). */
static void random_block(struct block *b, int sequences)
{
    memset(b, 0, sizeof(*b));
    for (int s = 0; s < sequences; s++) {
        uint32_t r = next();
        size_t literals = r % 8 == 0 ? next() % 600 : next() % 20;
        if (b->out_len + literals == 0)
            literals = 1 + next() % 8;
        size_t before = b->out_len + literals;
        size_t offset;
        switch (next() % 4) {
        case 0: offset = 1 + next() % 8; break;
        case 1: offset = 4 * (1 + next() % 16); break;
        default: offset = 1 + next() % 70000; break;
        }
        if (offset > before)
            offset = before;
        if (offset > 65535)
            offset = 65535;
        size_t match = LZ4_MIN_MATCH + (r % 16 == 1 ? next() % 1000 : next() % 40);
        sequence(b, literals, offset, match);
    }
    sequence(b, 5 + next() % 10, 0, 0);
}

static void free_block(struct block *b)
{
    free(b->data);
    free(b->out);
}

static size_t decode(const struct block *b, size_t cap, uint8_t **dst)
{
    /* The buffer is exactly cap bytes, so ASan catches a write past it. */
    *dst = malloc(cap ? cap : 1);
    return lz4_decode(*dst, cap, b->data, b->len);
}

static void check_blocks(void)
{
    struct block b = { 0 };
    uint8_t *dst;

    /* No sequences: nothing. */
    assert(decode(&b, 16, &dst) == 0);
    free(dst);

    for (int round = 0; round < 400; round++) {
        random_block(&b, 1 + (int)(next() % 60));
        assert(decode(&b, b.out_len, &dst) == b.out_len);
        assert(memcmp(dst, b.out, b.out_len) == 0);
        free(dst);
        /* Asked for a prefix, the decoder stops at it. */
        for (int i = 0; i < 20; i++) {
            size_t cap = next() % (b.out_len + 1);
            assert(decode(&b, cap, &dst) == cap);
            assert(memcmp(dst, b.out, cap) == 0);
            free(dst);
        }
        /* Cut short, the block fails or gives fewer bytes; never more. */
        for (size_t len = 0; len < b.len; len += 1 + len / 16) {
            size_t full = b.len;
            b.len = len;
            size_t n = decode(&b, b.out_len, &dst);
            assert(n == SIZE_MAX || n < b.out_len);
            if (n != SIZE_MAX)
                assert(memcmp(dst, b.out, n) == 0);
            free(dst);
            b.len = full;
        }
        /* Damaged, it stays within its buffers. */
        for (int i = 0; i < 20; i++) {
            size_t at = next() % b.len;
            uint8_t was = b.data[at];
            b.data[at] ^= (uint8_t)(1 + next() % 255);
            size_t n = decode(&b, b.out_len, &dst);
            assert(n == SIZE_MAX || n <= b.out_len);
            free(dst);
            b.data[at] = was;
        }
        free_block(&b);
    }

    /* A match that reaches back past the start of the output. */
    memset(&b, 0, sizeof(b));
    sequence(&b, 3, 3, 8);
    b.data[4] = 4;
    assert(decode(&b, 64, &dst) == SIZE_MAX);
    free(dst);
    /* A match at offset 0. */
    b.data[4] = 0;
    assert(decode(&b, 64, &dst) == SIZE_MAX);
    free(dst);
    free_block(&b);
    printf("eh: LZ4 blocks: passed\n");
}

/* Tables as the linker builds them, at t: .eh_frame_hdr (header and index),
 * .eh_frame (CIEs, then FDEs, which share a function at times), then other
 * bytes, as .dotnet_eh_table. Writes the linked form to linked and the
 * filtered form to filtered; returns their size. */
struct fde {
    uint32_t pc, range, lsda, record_len;
    int cie;
};

static void set32(uint8_t *p, uint32_t v)
{
    memcpy(p, &v, 4);
}

static uint32_t get32(const uint8_t *p)
{
    uint32_t v;
    memcpy(&v, p, 4);
    return v;
}

static size_t build_tables(uint8_t *linked, uint8_t *filtered, size_t cap, int fdes)
{
    /* Both forms are read as if at linked: the addresses in the tables are
     * relative to where they run, and the unpacker restores them in place. */
    uint32_t base = (uint32_t)(uintptr_t)linked;
    struct fde *f = calloc((size_t)fdes, sizeof(*f));
    uint32_t pc = 0x1000 + 4 * (next() % 64);
    uint32_t lsda = 0x40000;
    int distinct = 0;
    for (int i = 0; i < fdes; i++) {
        /* Sorted by function, as the index is; one in eight shares the one
         * before it, and code between functions has no FDE at times. */
        if (i == 0 || next() % 8 != 0) {
            pc += (i ? f[i - 1].range : 0) + (next() % 4 == 0 ? 4 * (next() % 32) : 0);
            distinct++;
        }
        f[i].pc = pc;
        f[i].range = 4 * (1 + next() % 400);
        f[i].cie = (int)(next() % 2);
        if (f[i].cie == 1) {
            lsda += next() % 3 == 0 ? (uint32_t)-(int32_t)(next() % 64) : next() % 200;
            f[i].lsda = lsda;
        }
        /* Instructions after the fields: a multiple of the word. */
        f[i].record_len = (f[i].cie ? 20 : 16) + 4 * (next() % 6);
    }

    size_t index = 12;
    size_t ef = index + 8 * (size_t)distinct;
    ef = (ef + 7) & ~(size_t)7;
    /* The CIEs: zR (pcrel sdata4 addresses) and zLR (and a pcrel sdata4 LSDA
     * pointer), then instructions. */
    static const uint8_t cie_zr[] = { 0, 0, 0, 0, 1, 'z', 'R', 0, 1, 0x7c, 1, 1, 0x1b, 0x0c, 2, 0 };
    static const uint8_t cie_zlr[] = { 0, 0, 0, 0, 1, 'z', 'L', 'R', 0, 1, 0x7c, 1, 2, 0x1b, 0x1b, 0x0c, 2, 0, 0, 0 };
    size_t p = ef;
    size_t cie_at[2];
    for (int c = 0; c < 2; c++) {
        const uint8_t *cie = c ? cie_zlr : cie_zr;
        size_t n = c ? sizeof(cie_zlr) : sizeof(cie_zr);
        cie_at[c] = p;
        set32(linked + p, (uint32_t)n);
        memcpy(linked + p + 4, cie, n);
        p += 4 + n;
    }
    size_t *fde_at = calloc((size_t)fdes, sizeof(*fde_at));
    for (int i = 0; i < fdes; i++) {
        uint32_t n = f[i].record_len;
        assert(p + 4 + n + 64 <= cap);
        fde_at[i] = p;
        set32(linked + p, n);
        set32(linked + p + 4, (uint32_t)(p + 4 - cie_at[f[i].cie]));
        set32(linked + p + 8, f[i].pc - (base + (uint32_t)p + 8));
        set32(linked + p + 12, f[i].range);
        linked[p + 16] = f[i].cie ? 4 : 0;
        size_t q = p + 17;
        if (f[i].cie) {
            uint32_t v = f[i].lsda - (base + (uint32_t)p + 17);
            memcpy(linked + p + 17, &v, 4);
            q += 4;
        }
        for (; q < p + 4 + n; q++)
            linked[q] = (uint8_t)next();
        p += 4 + n;
    }
    set32(linked + p, 0);
    p += 4;
    /* .dotnet_eh_table */
    size_t size = p + 32;
    for (; p < size; p++)
        linked[p] = (uint8_t)next();

    linked[0] = 1;
    linked[1] = 0x1b;
    linked[2] = 0x03;
    linked[3] = 0x3b;
    set32(linked + 4, (uint32_t)ef - 4);
    set32(linked + 8, (uint32_t)distinct);
    int n = 0;
    for (int i = 0; i < fdes; i++) {
        if (i && f[i].pc == f[i - 1].pc)
            continue;
        set32(linked + index + 8 * (size_t)n, f[i].pc - base);
        set32(linked + index + 8 * (size_t)n + 4, (uint32_t)fde_at[i]);
        n++;
    }
    for (size_t i = index + 8 * (size_t)n; i < ef; i++)
        linked[i] = 0;

    /* The filtered form: the index zero; in each FDE the offset of its CIE
     * plus one, the distance from the end of the function before, and the
     * distance from the LSDA before. */
    memcpy(filtered, linked, size);
    memset(filtered + index, 0, 8 * (size_t)distinct);
    uint32_t prev_end = 0, prev_lsda = 0;
    for (int i = 0; i < fdes; i++) {
        size_t at = fde_at[i];
        set32(filtered + at + 4, (uint32_t)(cie_at[f[i].cie] - ef + 1));
        set32(filtered + at + 8, f[i].pc - prev_end);
        prev_end = f[i].pc + f[i].range;
        if (f[i].cie) {
            uint32_t v = f[i].lsda - prev_lsda;
            memcpy(filtered + at + 17, &v, 4);
            prev_lsda = f[i].lsda;
        }
    }
    free(f);
    free(fde_at);
    return size;
}

static int unfilter_fails(uint8_t *t, size_t size)
{
    exit_code = 0;
    if (setjmp(on_exit_jump))
        return exit_code == 3;
    eh_unfilter(t, size);
    return 0;
}

static void check_format1(void)
{
    size_t cap = 1 << 20;
    uint8_t *linked = aligned_alloc(16, cap);
    uint8_t *filtered = aligned_alloc(16, cap);
    uint8_t *expected = aligned_alloc(16, cap);
    for (int round = 0; round < 200; round++) {
        int fdes = 1 + (int)(next() % 2000);
        /* Restored in place, as the guest does: at the address the tables
         * were linked for. */
        size_t size = build_tables(linked, filtered, cap, fdes);
        memcpy(expected, linked, size);
        memcpy(linked, filtered, size);
        assert(!unfilter_fails(linked, size));
        assert(memcmp(linked, expected, size) == 0);

        /* A count that is not the number of functions fails the run. */
        memcpy(linked, filtered, size);
        set32(linked + 8, get32(linked + 8) + 1);
        assert(unfilter_fails(linked, size));
        memcpy(linked, filtered, size);
        set32(linked + 8, get32(linked + 8) - 1);
        assert(unfilter_fails(linked, size));
        /* So does a record that runs past the tables, and an FDE whose CIE
         * is not before it (the second CIE, made an FDE). */
        size_t ef = 4 + get32(filtered + 4);
        size_t second_cie = ef + 4 + get32(filtered + ef);
        memcpy(linked, filtered, size);
        set32(linked + second_cie, 0x7ffffff0u);
        assert(unfilter_fails(linked, size));
        memcpy(linked, filtered, size);
        set32(linked + second_cie + 4, 0x40000);
        assert(unfilter_fails(linked, size));
    }
    free(linked);
    free(filtered);
    free(expected);
    printf("eh: format 1 tables: passed\n");
}

int main(void)
{
    check_blocks();
    check_format1();
    return 0;
}
