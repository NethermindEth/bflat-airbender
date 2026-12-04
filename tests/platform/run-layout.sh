#!/usr/bin/env bash
# The memory map gives the code and the data Airbender's two spaces: the code
# alone in <output>.text, and in <output>.bin, from address 0, .rodata and the
# load copy of the RAM block, initialized TLS (.tdata) included, so that
# _start copies its initial values in, and the copy of the exit sequence at
# its address in the code, from which Airbender takes the PC a finished run
# ends on, and .eh_frame_hdr above the code, where its index stays sorted by
# address. Both images are made the way the platform manifest makes them, and
# each stays within 4 MiB. Needs clang,
# ld.lld, llvm-objcopy and python3; BFLAT_LD and BFLAT_OBJCOPY override the
# linker and objcopy.
set -euo pipefail
test_dir="$(cd "$(dirname "$0")" && pwd)"
platform_dir="$test_dir/../../platform"
work_dir="$(mktemp -d)"
trap 'rm -rf "$work_dir"' EXIT

for source in "$test_dir/airbender-layout.S" "$platform_dir/entry.S"; do
    clang --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -mno-relax \
        -c "$source" -o "$work_dir/$(basename "$source" .S).o"
done
"${BFLAT_LD:-ld.lld}" -static --no-relax --fatal-warnings --no-check-sections \
    --eh-frame-hdr --defsym=AIRBENDER_ROM_EH=1 -T "$platform_dir/airbender.ld" \
    "$work_dir/airbender-layout.o" "$work_dir/entry.o" -o "$work_dir/guest"
# The sections of each flat image, as the manifest's flat_image steps name them.
sections() {
    python3 - "$platform_dir/airbender.bflat.manifest" "$1" <<'PY'
import json, sys
manifest, suffix = json.load(open(sys.argv[1])), sys.argv[2]
for step in manifest['postlink']:
    args = [a['value'] if isinstance(a, dict) else a for a in step['args']]
    if step['tool'] == 'flat_image' and args[args.index('--suffix') + 1] == suffix:
        print(' '.join(f'-j {args[i + 1]}' for i, a in enumerate(args) if a == '--section'))
PY
}
# shellcheck disable=SC2046
"${BFLAT_OBJCOPY:-llvm-objcopy}" -O binary $(sections .bin) "$work_dir/guest" "$work_dir/guest.bin"
# shellcheck disable=SC2046
"${BFLAT_OBJCOPY:-llvm-objcopy}" -O binary $(sections .text) "$work_dir/guest" "$work_dir/guest.text"
python3 - "$work_dir/guest" "$work_dir/guest.bin" "$work_dir/guest.text" <<'PY'
import struct, sys
elf, image, text = (open(path, 'rb').read() for path in sys.argv[1:])
phoff, = struct.unpack_from('<I', elf, 28)
entsize, count = struct.unpack_from('<HH', elf, 42)
headers = [struct.unpack_from('<8I', elf, phoff + i * entsize) for i in range(count)]
tls, = [h for h in headers if h[0] == 7]
load, = [h for h in headers if h[0] == 1 and h[2] <= tls[2] < h[2] + h[4]]
assert tls[3] == load[3] + tls[2] - load[2], 'TLS is outside the ROM copy'
assert len(image) <= 4 * 1024 * 1024, 'data image exceeds ROM'
assert len(text) <= 4 * 1024 * 1024, 'code exceeds ROM'
assert struct.unpack_from('<I', image, 0)[0] == 0, 'data space does not start with zeros'
assert struct.unpack_from('<I', image, tls[3])[0] == 0xabcdef12, 'TLS initializer lost'
assert struct.unpack_from('<I', image, load[3])[0] == 0x12345678, 'RAM block lost'
def symbol(name):
    shoff, = struct.unpack_from('<I', elf, 32)
    shentsize, shnum = struct.unpack_from('<HH', elf, 46)
    sections = [struct.unpack_from('<10I', elf, shoff + i * shentsize) for i in range(shnum)]
    symtab, = [h for h in sections if h[1] == 2]
    strtab = sections[symtab[6]]
    for p in range(symtab[4], symtab[4] + symtab[5], 16):
        st_name, st_value = struct.unpack_from('<II', elf, p)
        start = strtab[4] + st_name
        if elf[start:elf.index(b'\0', start)] == name.encode():
            return st_value
    raise AssertionError(f'no symbol {name}')
# The code reads the .rodata word at the address lui/lw form.
main = symbol('noos_start_main')
lui, lw = struct.unpack_from('<2I', text, main)
hi, lo = lui & 0xfffff000, ((lw >> 20) ^ 0x800) - 0x800
assert struct.unpack_from('<I', image, (hi + lo) & 0xffffffff)[0] == 0x11223344, '.rodata is not where the code reads it'
# Airbender's EXIT_SEQUENCE (riscv_common/src/lib.rs): the image has it once,
# at its address in the code, which is the code's own.
exit_sequence = struct.pack('<17I', *[0x000d2503 + (i << 22) + (i << 7) for i in range(16)], 0x6f)
exit_pc = symbol('airbender_exit_sequence')
assert image.count(exit_sequence) == 1, 'the image does not hold one exit sequence'
assert image.find(exit_sequence) == exit_pc, 'the exit sequence of the image is not where the code has it'
assert text[exit_pc:exit_pc + len(exit_sequence)] == exit_sequence, 'the code has no exit sequence there'
# libunwind binary-searches the index of .eh_frame_hdr by address.
hdr = symbol('__eh_frame_hdr_start')
version, _, count_enc, table_enc = image[hdr:hdr + 4]
assert (version, count_enc, table_enc) == (1, 0x03, 0x3b), 'unexpected .eh_frame_hdr encoding'
count, = struct.unpack_from('<I', image, hdr + 8)
pcs = [(hdr + struct.unpack_from('<i', image, hdr + 12 + 8 * i)[0]) & 0xffffffff for i in range(count)]
assert count and pcs == sorted(pcs), 'the .eh_frame_hdr index is not sorted by address'
assert symbol('_start') in pcs, 'the .eh_frame_hdr index misses _start'
print('Airbender layout: passed')
PY
