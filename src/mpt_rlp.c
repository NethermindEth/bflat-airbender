/*
 * The checks and the decoding of the RLP encodings of mpt.c: the witness nodes and the accounts of the trusted input,
 * whose content the guest does not trust, and the RLP of a number.
 *
 * Included by mpt.c; on its own, a translation unit that verify/run_wp.sh proves (verify/files.txt). Its functions
 * read only the bytes they are given, within the bounds their contracts state.
 */

#include <stddef.h>
#include <stdint.h>

enum
{
    MptFullBranch = 532
};

/*@ // The lengths the checks take: an RLP length field adds at most 0xffff to a position, which must stay an int.
    predicate mpt_length_ok(integer length) = 0 <= length <= 0x7fffffff - 0x10002;
*/

/* ---- the check of a witness node ----------------------------------------------------------------- */

/*@ requires 0 <= pos < end && mpt_length_ok(end) && \valid_read(n + (0 .. end - 1));
    decreases 2 * (end - pos);
    assigns \nothing;
    ensures \result == -1 || (pos < \result <= end && \result <= pos + 0x10002); */
static int mpt_item_end(const uint8_t *n, int pos, int end);

/* Whether the bytes from pos to end are canonical RLP items, one after the other. */
/*@ requires 0 <= pos <= end && mpt_length_ok(end) && \valid_read(n + (0 .. end - 1));
    decreases 2 * (end - pos) + 1;
    assigns \nothing;
    ensures \result == 0 || \result == 1; */
static int mpt_are_items(const uint8_t *n, int pos, int end)
{
    /*@ loop invariant \at(pos, Pre) <= pos <= end;
        loop assigns pos;
        loop variant end - pos; */
    while (pos < end)
    {
        pos = mpt_item_end(n, pos, end);
        if (pos < 0)
            return 0;
    }
    return 1;
}

/* Where the canonical RLP item at pos, below end, ends, or -1. */
static int mpt_item_end(const uint8_t *n, int pos, int end)
{
    int prefix = n[pos];
    if (prefix < 0x80)
        return pos + 1;
    int is_list = prefix >= 0xc0;
    int sl = prefix % 64;
    int cs = pos + 1, ce;
    if (sl < 56)
    {
        ce = cs + sl;
        if (ce > end || (sl == 1 && !is_list && n[cs] < 0x80))
            return -1;
    }
    else
    {
        int ll = sl - 55;
        if (ll > 2 || cs + ll > end)
            return -1;
        int length = n[cs];
        if (length == 0)
            return -1;
        if (ll == 2)
            length = length * 256 + n[cs + 1];
        cs += ll;
        ce = cs + length;
        if (length < 56 || ce > end)
            return -1;
    }
    return is_list && !mpt_are_items(n, cs, ce) ? -1 : ce;
}

/*@ requires 0 <= prefix <= 0xff;
    assigns \nothing;
    ensures \result == (0xc0 <= prefix < 0xc0 + 31 ? 1 : 0); */
static inline int mpt_is_embedded(int prefix)
{
    return (unsigned)(prefix - 0xc0) < 31;
}

/* Past the hash or the empty item at *pos, counting a hash in *children; 0, with nothing moved, if there is none.
   The hash is not checked to fit: the caller checks where the items end. */
/*@ requires mpt_length_ok(length) && 0 <= *pos && \valid_read(n + (0 .. length - 1));
    requires \valid(pos) && \valid(children) && \separated(pos, children) && 0 <= *children < 16;
    assigns *pos, *children;
    ensures \result == 0 || \result == 1;
    ensures \result == 0 ==> *pos == \old(*pos) && *children == \old(*children);
    ensures \result == 1 ==> \old(*pos) < length && \old(*pos) < *pos <= \old(*pos) + 33;
    ensures \old(*children) <= *children <= \old(*children) + 1; */
static inline int mpt_skip_hash_or_empty(const uint8_t *n, int *pos, int length, int *children)
{
    if (*pos >= length)
        return 0;
    int prefix = n[*pos];
    if (prefix == 0x80)
    {
        (*pos)++;
        return 1;
    }
    if (prefix != 0xa0)
        return 0;
    (*children)++;
    *pos += 33;
    return 1;
}

/*@ requires \valid_read(node + (0 .. MptFullBranch - 1));
    assigns \nothing;
    ensures \result == 0 || \result == 1; */
static inline __attribute__((always_inline)) int mpt_is_full_branch(const uint8_t *node)
{
    uint32_t bad = (node[0] ^ 0xf9) | (node[1] ^ 0x02) | (node[2] ^ 0x11) | (node[MptFullBranch - 1] ^ 0x80);
    /*@ loop invariant 0 <= i <= 16;
        loop assigns i, bad;
        loop variant 16 - i; */
#ifndef __FRAMAC__
#pragma clang loop unroll(full)
#endif
    for (int i = 0; i < 16; i++)
        bad |= node[3 + 33 * i] ^ 0xa0;
    return bad == 0;
}

/* Past the slot of a plain branch at *at, counting a hash in *children; 0 if it is neither a hash nor empty. */
/*@ requires \valid(at) && \valid_read(*at) && \valid(children) && \separated(at, children);
    assigns *at, *children;
    ensures \result == 0 || \result == 1;
    ensures \base_addr(*at) == \base_addr(\old(*at));
    ensures \result == 1 ==> \old(*at) < *at <= \old(*at) + 33; */
static inline __attribute__((always_inline)) int mpt_plain_slot(const uint8_t **at, uint32_t *children)
{
    uint32_t prefix = (*at)[0];
    if (prefix == 0xa0)
    {
        *at += 33;
        (*children)++;
        return 1;
    }
    if (prefix == 0x80)
    {
        (*at)++;
        return 1;
    }
    return 0;
}

/* Whether node is a branch whose children are hashes and empty slots only, two or more, and that holds no value:
   most of the nodes that are not full branches. Anything else is left to mpt_validate. */
/*@ requires \valid_read(node + (0 .. len - 1)) && len <= 0x7fffffff;
    assigns \nothing;
    ensures \result == 0 || \result == 1; */
static inline __attribute__((always_inline)) int mpt_is_plain_branch(const uint8_t *node, uint32_t len)
{
    if (len < 58)
        return 0;
    uint32_t header = node[0], items;
    if (header == 0xf8)
    {
        if (node[1] != len - 2)
            return 0;
        items = 2;
    }
    else if (header == 0xf9)
    {
        if (len < 259 || (uint32_t)(node[1] << 8 | node[2]) != len - 3)
            return 0;
        items = 3;
    }
    else
    {
        return 0;
    }
    const uint8_t *at = node + items, *end = node + len;
    uint32_t children = 0;
    /*@ loop invariant 0 <= i <= 16 && \base_addr(at) == \base_addr(node) && node + items <= at;
        loop assigns i, at, children;
        loop variant 16 - i; */
#ifndef __FRAMAC__
#pragma clang loop unroll(full)
#endif
    for (int i = 0; i < 16; i++)
        if (at >= end || !mpt_plain_slot(&at, &children))
            return 0;
    if (at >= end)
        return 0;
    return at + 1 == end && at[0] == 0x80 && children >= 2;
}

/* Where the items of node start, if node is one list exactly length bytes long; -1 otherwise. */
/*@ requires mpt_length_ok(length) && 1 <= length && \valid_read(node + (0 .. length - 1));
    assigns \nothing;
    ensures \result == -1 || 1 <= \result < length; */
static inline __attribute__((always_inline)) int mpt_list_items(const uint8_t *node, int length)
{
    int header = node[0];
    int items_start = header <= 0xf7 ? 1 : header - 0xf6;
    int list_end;
    if (header < 0xc0)
        list_end = -1;
    else if (header <= 0xf7)
        list_end = 1 + header - 0xc0;
    else if (header == 0xf8 && length > 1 && node[1] >= 56)
        list_end = 2 + node[1];
    else if (header == 0xf9 && length > 2 && node[1] != 0)
        list_end = 3 + (node[1] * 256 + node[2]);
    else
        list_end = -1;
    return list_end != length || items_start >= length ? -1 : items_start;
}

/* The children of the branch whose items start at items_start, or -1 if node is not a branch. */
/*@ requires mpt_length_ok(length) && 1 <= items_start < length && \valid_read(node + (0 .. length - 1));
    assigns \nothing;
    ensures -1 <= \result <= 16; */
static inline __attribute__((always_inline)) int mpt_branch_children(const uint8_t *node, int length, int items_start)
{
    int pos = items_start, children = 0, slot = 0;
    /*@ loop invariant 0 <= slot <= 16 && 0 <= children <= slot;
        loop invariant items_start <= pos <= items_start + 33 * slot;
        loop assigns slot, pos, children;
        loop variant 16 - slot; */
    while (slot < 16 && mpt_skip_hash_or_empty(node, &pos, length, &children))
        slot++;
    if (slot == 16 && pos + 1 == length && node[pos] == 0x80)
        return children;
    /* Not a branch of hashes: a branch with an embedded child, a leaf or an extension. */
    int mismatch = pos;
    int may_be_branch = mismatch < length && mpt_is_embedded(node[mismatch]);
    pos = items_start;
    children = 0;
    slot = 0;
    /*@ loop invariant 0 <= slot <= 16 && 0 <= children <= slot;
        loop invariant 0 <= pos <= length + 33;
        loop assigns slot, pos, children;
        loop variant 16 - slot; */
    while (may_be_branch && slot < 16 && pos < length)
    {
        if (!mpt_skip_hash_or_empty(node, &pos, length, &children))
        {
            int prefix = node[pos];
            pos = mpt_is_embedded(prefix) ? mpt_item_end(node, pos, length) : -1;
            if (pos < 0)
                break;
            children++;
        }
        slot++;
    }
    return slot == 16 && pos + 1 == length && node[pos] == 0x80 ? children : -1;
}

/* items_start if the leaf or the extension whose items start there may sit `remaining` nibbles above the end of a
   key; -1 otherwise. */
/*@ requires mpt_length_ok(length) && 1 <= items_start < length && \valid_read(node + (0 .. length - 1));
    assigns \nothing;
    ensures \result == -1 || \result == items_start; */
static inline __attribute__((always_inline)) int mpt_leaf_or_extension(const uint8_t *node, int length, int items_start,
                                                                       int remaining)
{
    int pp = node[items_start];
    if (pp == 0x80 || pp > 0xb7)
        return -1;
    int second = mpt_item_end(node, items_start, length);
    if (second < 0 || second >= length || node[second] >= 0xc0 + 31 || mpt_item_end(node, second, length) != length)
        return -1;
    int path_bytes = second - items_start - (pp < 0x80 ? 0 : 1);
    int flags = node[second - path_bytes];
    int nibbles = 2 * path_bytes - 2 + flags / 16 % 2;
    int child = node[second];
    int ok = (flags & 0x20) ? (nibbles == remaining && child < 0xc0)
                            : (nibbles > 0 && nibbles < remaining && (child == 0xa0 || mpt_is_embedded(child)));
    return ok ? items_start : -1;
}

/* -1 unless the node may sit `remaining` nibbles above the end of a key; then 0 for a branch, and for a leaf or an
   extension where its items start. hashed is whether a hash refers to it below the root. */
/*@ requires mpt_length_ok(length) && \valid_read(node + (0 .. length - 1));
    assigns \nothing;
    ensures \result == -1 || 0 <= \result < length; */
static int mpt_validate(const uint8_t *node, int length, int remaining, int hashed)
{
    if (length == MptFullBranch && mpt_is_full_branch(node))
        return remaining <= 0 ? -1 : 0;
    if (length < (hashed ? 32 : 1))
        return -1;
    int items_start = mpt_list_items(node, length);
    if (items_start < 0)
        return -1;
    int children = mpt_branch_children(node, length, items_start);
    if (children >= 0)
        return remaining <= 0 || children < 2 ? -1 : 0;
    return mpt_leaf_or_extension(node, length, items_start, remaining);
}

/* The big-endian bytes of a string item of at most `max` bytes at *at, as little-endian words in out, which
   holds max / 4 of them; *at moves past the item. 0 if it is not such an item. */
/*@ requires \valid(at) && \base_addr(*at) == \base_addr(end) && *at <= end && \valid_read(*at + (0 .. end - *at - 1));
    requires 4 <= max <= 32 && max % 4 == 0 && \valid(out + (0 .. max / 4 - 1));
    requires \separated(at, out + (0 .. max / 4 - 1));
    assigns *at, out[0 .. max / 4 - 1];
    ensures \result == 0 || \result == 1;
    ensures \base_addr(*at) == \base_addr(end);
    ensures \result == 1 ==> \old(*at) < *at <= end;
    ensures \result == 0 ==> *at == \old(*at); */
static inline int mpt_take_number(const uint8_t **at, const uint8_t *end, uint32_t *out, uint32_t max)
{
    const uint8_t *p = *at;
    /*@ loop invariant 0 <= i <= max / 4;
        loop assigns i, out[0 .. max / 4 - 1];
        loop variant max / 4 - i; */
    for (uint32_t i = 0; i < max / 4; i++)
        out[i] = 0;
    if (p >= end)
        return 0;
    uint32_t v = p[0], count;
    if (v < 0x80)
    {
        out[0] = v;
        *at = p + 1;
        return 1;
    }
    count = v - 0x80;
    if (count > max || count >= (size_t)(end - p) || (count == 1 && p[1] < 0x80))
        return 0;
    p++;
    /*@ loop invariant 0 <= i <= count;
        loop assigns i, out[0 .. max / 4 - 1];
        loop variant count - i; */
    for (uint32_t i = 0; i < count; i++)
    {
        uint32_t to = count - 1 - i;
        out[to / 4] |= (uint32_t)p[i] << (8 * (to % 4));
    }
    *at = p + count;
    return 1;
}

/* The two hash items of a four-field account, after decoding its nonce and balance into numbers. */
/*@ requires \valid_read(value + (0 .. len - 1)) && \valid(numbers + (0 .. 9));
    requires \separated(numbers + (0 .. 9), value + (0 .. len - 1));
    assigns numbers[0 .. 9];
    ensures \result == \null || (\result == value + (len - 66) && len >= 70); */
static inline const uint8_t *mpt_account_hashes(const uint8_t *value, uint32_t len, uint32_t numbers[10])
{
    const uint8_t *at = value, *end = at + len;
    if (len < 70 || at[0] != 0xf8 || (uint32_t)at[1] + 2 != len)
        return 0;
    at += 2;
    if (!mpt_take_number(&at, end, numbers, 8) || !mpt_take_number(&at, end, numbers + 2, 32))
        return 0;
    if (end - at != 66 || at[0] != 0xa0 || at[33] != 0xa0)
        return 0;
    return at;
}

/* The RLP of the number in the count little-endian words at words, at `at`; returns its end. */
/*@ requires 1 <= count <= 8 && \valid_read(words + (0 .. count - 1)) && \valid(at + (0 .. 4 * count));
    requires \separated(at + (0 .. 4 * count), words + (0 .. count - 1));
    assigns at[0 .. 4 * count];
    ensures at < \result <= at + 4 * count + 1; */
static inline uint8_t *mpt_put_number(uint8_t *at, const uint32_t *words, int count)
{
    int top = count - 1;
    /*@ loop invariant -1 <= top <= count - 1;
        loop assigns top;
        loop variant top; */
    while (top >= 0 && words[top] == 0)
        top--;
    if (top < 0)
    {
        *at = 0x80;
        return at + 1;
    }
    uint32_t w = words[top];
    uint32_t bytes = (uint32_t)top * 4 + (w >> 24 ? 4 : w >> 16 ? 3 : w >> 8 ? 2 : 1);
    if (!(bytes == 1 && w < 0x80))
        *at++ = (uint8_t)(0x80 + bytes);
    /*@ loop invariant 0 <= i <= bytes;
        loop assigns i, at[0 .. bytes - 1];
        loop variant bytes - i; */
    for (uint32_t i = 0; i < bytes; i++)
    {
        uint32_t from = bytes - 1 - i;
        at[i] = (uint8_t)(words[from / 4] >> (8 * (from % 4)));
    }
    return at + bytes;
}
