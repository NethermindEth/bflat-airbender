/*
 * Eva harness of src/blake2s.c: the two entry points, which WP skips (verify/blake2s.opts), on every message length
 * from 0 to MaxLen bytes, at every alignment of the message and of the digest, with any bytes. Eva must report no
 * alarm. MaxLen covers a partial and a whole last block after several whole ones; beyond them the loop of
 * airbender_blake2s256 repeats the same steps.
 */
#include "../../src/blake2s.c"
#include "__fc_builtin.h"

enum
{
    MaxLen = 4 * BlockBytes + 1
};

static uint8_t Message[MaxLen + 3];
static uint8_t Digest[32 + 3];
static uint32_t Chaining[8];

int main(void)
{
    for (unsigned i = 0; i < sizeof Message; i++)
        Message[i] = Frama_C_unsigned_char_interval(0, 255);
    for (unsigned i = 0; i < 8; i++)
        Chaining[i] = Frama_C_unsigned_int_interval(0, 0xffffffffu);
    unsigned in = Frama_C_unsigned_int_interval(0, 3);
    unsigned out = Frama_C_unsigned_int_interval(0, 3);
    uint32_t len = Frama_C_unsigned_int_interval(0, MaxLen);
    airbender_blake2s256(Message + in, len, Digest + out);
    airbender_blake2s_compress(Chaining, Message + in, Frama_C_unsigned_int_interval(0, 0xffffffffu),
                               Frama_C_unsigned_int_interval(0, 1));
    return 0;
}
