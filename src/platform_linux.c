/*
 * The I/O half for running a guest as a Linux process (qemu-riscv32, or natively for tests):
 * the input is stdin, the public output is printed as hex, and a failure is an exit status.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

#include "zkvm.h"

void read_input(const uint8_t **buf_ptr, size_t *buf_size)
{
    size_t cap = 1 << 20, len = 0;
    uint8_t *buf = malloc(cap);
    for (;;)
    {
        if (buf && len == cap)
        {
            uint8_t *grown = cap <= SIZE_MAX / 2 ? realloc(buf, cap * 2) : NULL;
            if (grown)
                cap *= 2;
            else
                free(buf);
            buf = grown;
        }
        if (!buf)
        {
            fprintf(stderr, "read_input: out of memory\n");
            _exit(100);
        }
        ssize_t got = read(0, buf + len, cap - len);
        if (got <= 0)
            break;
        len += (size_t)got;
    }
    *buf_ptr = buf;
    *buf_size = len;
}

void write_output(const uint8_t *output, size_t size)
{
    printf("output: ");
    for (size_t i = 0; i < size; i++)
        printf("%02x", output[i]);
    printf("\n");
    fflush(stdout);
}

void sys_write(uint32_t fd, const uint8_t *ptr, size_t len)
{
    (void)write((int)fd, ptr, len);
}

void keccak_f1600(uint64_t state[25])
{
    keccak_f1600_soft(state);
}

void airbender_fail(uint32_t code)
{
    fprintf(stderr, "airbender_fail 0x%x\n", code);
    _exit(100);
}
