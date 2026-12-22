/**
 * @file
 * @brief The unwind tables of an Airbender guest, unpacked on first use
 *
 * The tables (.eh_frame_hdr, .eh_frame, .dotnet_eh_table) are what the
 * runtime reads to dispatch an exception, and nothing else of a guest reads
 * them. airbender.ld links them to run from RAM, and bflat's post-link step
 * (patch_elf --pack-eh) packs them into .eh_pack, at the end of the ROM:
 *
 *     u32 packed size | u32 unpacked size | u32 format | LZ4 block
 *
 * Format 0 is the tables as linked. Format 1 is what packs best (patch_elf's
 * eh_filter): .eh_frame holds its CIEs, then its FDEs in the order of the
 * index; in each FDE the CIE pointer, the function's address and the LSDA
 * pointer are distances that repeat from one FDE to the next; and the index
 * of .eh_frame_hdr, a table that LZ4 cannot shrink, is left out. After the
 * LZ4 block, one walk of .eh_frame restores the three fields and writes the
 * index. patch_elf checks, on the guest's own tables, that this walk gives
 * the unwinder the same FDE for every function, before it packs them so.
 *
 * Unpacking them takes a few cycles per byte, so it waits until the runtime
 * needs them, which a guest that throws nothing never does:
 *
 *   - At start-up, _start unpacks the 12-byte header of .eh_frame_hdr. The
 *     runtime registers its code once, at start-up, and libunwind then reads
 *     only that header (decodeEHHdr): where .eh_frame starts, the number of
 *     FDEs and their encodings.
 *   - The rest is unpacked by the first call of a runtime function that looks
 *     a frame up: the platform manifest wraps them (--wrap). Each is what the
 *     managed code calls (the runtime's code manager and libunwind are one
 *     object, so its own calls cannot be wrapped):
 *       RhpSfiInit, the start of every walk of the stack: exception dispatch
 *         (EH.DispatchEx) and stack traces (RhpCalculateStackTraceWorker);
 *       RhFindMethodStartAddress (StackFrame);
 *       RhGetTargetOfUnboxingAndInstantiatingStub (the type loader).
 *     The other paths to the tables are those of a garbage collector that
 *     scans the stack, of thread suspension, of hardware exceptions and of
 *     EventPipe, none of which an Airbender guest has.
 *
 * The LZ4 block is the format of lz4's LZ4_compress_default: sequences of a
 * token, literals, a 16-bit offset and a match length, the last one literals
 * only. Every length, offset and record is checked against the buffers, so a
 * corrupt pack fails the run rather than writing outside the tables.
 *
 * Copyright (C) 2026 Demerzel Solutions Limited (Nethermind)
 */
#include <stddef.h>
#include <stdint.h>

/* From airbender.ld. */
extern const uint8_t __eh_pack_start[];
extern uint8_t __eh_ram_start[];
extern uint8_t __eh_ram_end[];

/* entry.S: a nonzero code writes the cycle CSR, which no circuit satisfies. */
extern void zkvm_platform_exit(long code) __attribute__((noreturn));

#define EH_PACK_HEADER 12u
/* What libunwind reads of .eh_frame_hdr when the runtime registers its code:
 * version, three encodings, eh_frame_ptr and fde_count. */
#define EH_HDR_HEADER 12u
#define EH_FORMAT_LINKED 0u
#define EH_FORMAT_FILTERED 1u

/* Set once the tables are unpacked. In .bss, so zero at start-up. */
static uint32_t airbender_eh_unpacked;

#define LZ4_MIN_MATCH 4u

static __attribute__((noreturn)) void eh_corrupt(void)
{
    zkvm_platform_exit(3);
}

/* A word of the tables, or of a match: .eh_frame_hdr and .eh_frame are
 * word-aligned, and so is every record of .eh_frame and every field but the
 * LSDA pointer. */
typedef uint32_t __attribute__((may_alias)) eh_word;

/* Copies n bytes forward, a byte at a time: a match may overlap the bytes it
 * produces (src < dst), and the literals come from ROM, word-aligned or not. */
static void copy_forward(uint8_t *dst, const uint8_t *src, size_t n)
{
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        dst[i] = src[i];
        dst[i + 1] = src[i + 1];
        dst[i + 2] = src[i + 2];
        dst[i + 3] = src[i + 3];
    }
    for (; i < n; i++)
        dst[i] = src[i];
}

/* Copies a match of n bytes from offset bytes back. One whose offset is a
 * multiple of four goes a word at a time once dst is aligned, as src then is:
 * a word it reads was written at least four bytes before. Most of the
 * tables' matches are (patch_elf's format 1 keeps their words aligned). */
static void copy_match(uint8_t *dst, size_t offset, size_t n)
{
    const uint8_t *src = dst - offset;
    size_t i = 0;
    if (offset % 4 == 0) {
        for (; i < n && (uintptr_t)(dst + i) % 4 != 0; i++)
            dst[i] = src[i];
        for (; i + 4 <= n; i += 4)
            *(eh_word *)(dst + i) = *(const eh_word *)(src + i);
    }
    copy_forward(dst + i, src + i, n - i);
}

/* A length that continues in bytes of 255: adds them to *n. Returns the new
 * input position, or len when the block ends inside it. */
static size_t lz4_length(const uint8_t *src, size_t len, size_t ip, size_t *n)
{
    uint32_t b;
    do {
        if (ip == len)
            return len;
        b = src[ip++];
        *n += b;
    } while (b == 255);
    return ip;
}

/*
 * Decodes the LZ4 block src[0 .. len) into dst, stopping once cap bytes are
 * written. Returns the number written, or SIZE_MAX for a block that reads
 * past its end, refers back past the start of dst or ends inside a sequence.
 */
static size_t lz4_decode(uint8_t *dst, size_t cap, const uint8_t *src, size_t len)
{
    size_t ip = 0;
    size_t op = 0;

    while (ip < len) {
        uint32_t token = src[ip++];
        size_t literals = token >> 4;
        if (literals == 15) {
            ip = lz4_length(src, len, ip, &literals);
            if (ip == len)
                return SIZE_MAX;
        }
        if (literals > len - ip)
            return SIZE_MAX;
        if (literals >= cap - op) {
            copy_forward(dst + op, src + ip, cap - op);
            return cap;
        }
        copy_forward(dst + op, src + ip, literals);
        op += literals;
        ip += literals;
        /* The last sequence has literals only. */
        if (ip == len)
            break;

        if (len - ip < 2)
            return SIZE_MAX;
        size_t offset = (size_t)src[ip] | (size_t)src[ip + 1] << 8;
        ip += 2;
        if (offset == 0 || offset > op)
            return SIZE_MAX;
        size_t match = token & 15;
        /* A match that reaches the end of the prefix at its shortest: its
         * length need not be read. The prefix _start unpacks, the header of
         * .eh_frame_hdr, ends in the zeros where the index goes, whose
         * length is a few hundred bytes of 255. */
        if (match + LZ4_MIN_MATCH >= cap - op) {
            copy_match(dst + op, offset, cap - op);
            return cap;
        }
        if (match == 15) {
            ip = lz4_length(src, len, ip, &match);
            if (ip == len)
                return SIZE_MAX;
        }
        match += LZ4_MIN_MATCH;
        if (match >= cap - op) {
            copy_match(dst + op, offset, cap - op);
            return cap;
        }
        copy_match(dst + op, offset, match);
        op += match;
    }
    return op;
}

static uint32_t word_at(const uint8_t *t, size_t at)
{
    return *(const eh_word *)(t + at);
}

static void set_word_at(uint8_t *t, size_t at, uint32_t v)
{
    *(eh_word *)(t + at) = v;
}

/* The LSDA pointer follows the byte of the augmentation data length: it is
 * read and written a byte at a time, as Airbender traps a misaligned access. */
static uint32_t load32(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void store32(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16);
    p[3] = (uint8_t)(v >> 24);
}

/*
 * Format 1, after the LZ4 block: restores each FDE's CIE pointer, function
 * address and LSDA pointer, and writes the index entry of each function's
 * first FDE (patch_elf's eh_unfilter, which checked this on these tables).
 * The tables are t[0 .. size), linked at t: .eh_frame_hdr first.
 */
static void eh_unfilter(uint8_t *t, size_t size)
{
    uintptr_t base = (uintptr_t)t;
    /* eh_frame_ptr: pcrel sdata4, from its own field. */
    size_t ef = (size_t)(4u + word_at(t, 4));
    uint32_t count = word_at(t, 8);
    if (ef >= size || ef < EH_HDR_HEADER || ef % 4 != 0 || count > (ef - EH_HDR_HEADER) / 8u)
        eh_corrupt();

    uint32_t prev_end = 0;
    uint32_t prev_lsda = 0;
    uint32_t last_pc = 0;
    uint32_t n = 0;
    size_t p = ef;
    for (;;) {
        if (size - p < 4)
            eh_corrupt();
        uint32_t length = word_at(t, p);
        if (length == 0)
            break;
        if (length % 4 != 0 || length > size - p - 4)
            eh_corrupt();
        uint32_t field = word_at(t, p + 4);
        if (field != 0) {
            /* An FDE: the offset of its CIE in .eh_frame, plus one. */
            size_t cie = ef + field - 1u;
            /* The FDE has its CIE pointer, address and range; the CIE its
             * augmentation, zR or zLR (patch_elf takes no other). */
            if (field - 1u >= p - ef || length < 12 || size - cie < 11)
                eh_corrupt();
            set_word_at(t, p + 4, (uint32_t)(p + 4 - cie));
            uint32_t pc = prev_end + word_at(t, p + 8);
            set_word_at(t, p + 8, pc - (uint32_t)(base + p + 8));
            prev_end = pc + word_at(t, p + 12);
            if (t[cie + 10] == 'L') {
                /* Its augmentation data: a length byte, then the LSDA pointer. */
                if (length < 17)
                    eh_corrupt();
                uint32_t lsda = prev_lsda + load32(t + p + 17);
                store32(t + p + 17, lsda - (uint32_t)(base + p + 17));
                prev_lsda = lsda;
            }
            if (n == 0 || pc != last_pc) {
                if (n == count)
                    eh_corrupt();
                set_word_at(t, EH_HDR_HEADER + 8u * n, pc - (uint32_t)base);
                set_word_at(t, EH_HDR_HEADER + 8u * n + 4, (uint32_t)p);
                n++;
                last_pc = pc;
            }
        }
        p += 4u + length;
    }
    if (n != count)
        eh_corrupt();
}

/* Unpacks the first want bytes of the tables, or all of them and, for format
 * 1, the fields and the index; fails the run if the pack is not the tables
 * airbender.ld reserved. Does nothing when the image has none. */
static void airbender_eh_unpack_tables(size_t want)
{
    const uint32_t *header = (const uint32_t *)__eh_pack_start;
    uint32_t packed = header[0];
    uint32_t size = header[1];
    uint32_t format = header[2];
    size_t room = (size_t)(__eh_ram_end - __eh_ram_start);

    if (packed == 0 && size == 0)
        return;
    if (size != room || size < EH_HDR_HEADER || format > EH_FORMAT_FILTERED)
        eh_corrupt();
    if (want > size)
        want = size;
    if (lz4_decode(__eh_ram_start, want, __eh_pack_start + EH_PACK_HEADER, packed) != want)
        eh_corrupt();
    if (want == size && format == EH_FORMAT_FILTERED)
        eh_unfilter(__eh_ram_start, size);
}

/* _start, before the runtime starts: the header of .eh_frame_hdr. */
void airbender_eh_init(void)
{
    airbender_eh_unpack_tables(EH_HDR_HEADER);
}

/* The first lookup of a frame: all of the tables. */
__attribute__((noinline)) static void airbender_eh_unpack(void)
{
    airbender_eh_unpack_tables((size_t)(__eh_ram_end - __eh_ram_start));
    airbender_eh_unpacked = 1;
}

/*
 * The wrapped lookups. Each takes and returns machine words: the wrapper
 * hands its argument registers to the real function unchanged, whatever their
 * C types (a CLR_BOOL in a register is zero-extended either way). The real
 * functions are weak: a build that keeps no tables wraps nothing, and then
 * nothing calls these.
 */
extern uintptr_t __real_RhpSfiInit(uintptr_t, uintptr_t, uintptr_t, uintptr_t) __attribute__((weak));
extern uintptr_t __real_RhFindMethodStartAddress(uintptr_t) __attribute__((weak));
extern uintptr_t __real_RhGetTargetOfUnboxingAndInstantiatingStub(uintptr_t) __attribute__((weak));

uintptr_t __wrap_RhpSfiInit(uintptr_t a, uintptr_t b, uintptr_t c, uintptr_t d)
{
    if (!airbender_eh_unpacked)
        airbender_eh_unpack();
    return __real_RhpSfiInit(a, b, c, d);
}

uintptr_t __wrap_RhFindMethodStartAddress(uintptr_t a)
{
    if (!airbender_eh_unpacked)
        airbender_eh_unpack();
    return __real_RhFindMethodStartAddress(a);
}

uintptr_t __wrap_RhGetTargetOfUnboxingAndInstantiatingStub(uintptr_t a)
{
    if (!airbender_eh_unpacked)
        airbender_eh_unpack();
    return __real_RhGetTargetOfUnboxingAndInstantiatingStub(a);
}
