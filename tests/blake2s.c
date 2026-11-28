#include <assert.h>
#include <string.h>

#include "../src/zkvm.h"

int main(void)
{
    /* The sanitizer must see the actual object bounds at the end of the partial word. */
    _Alignas(4) const uint8_t abc[3] = {'a', 'b', 'c'};
    uint8_t digest[32];
    airbender_blake2s256(abc, sizeof(abc), digest);
    assert(memcmp(digest, "\x50\x8c\x5e\x8c\x32\x7c\x14\xe2\xe1\xa7\x2b\xa3\x4e\xeb\x45\x2f"
                          "\x37\x45\x8b\x20\x9e\xd6\x3a\x29\x4d\x99\x9b\x4c\x86\x67\x59\x82", 32) == 0);
    airbender_blake2s256(NULL, 0, digest);
    assert(memcmp(digest, "\x69\x21\x7a\x30\x79\x90\x80\x94\xe1\x11\x21\xd0\x42\x35\x4a\x7c"
                          "\x1f\x55\xb6\x48\x2c\xa1\xa5\x1e\x1b\x25\x0d\xfd\x1e\xd0\xee\xf9", 32) == 0);
}
