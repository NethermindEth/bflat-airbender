# bflat-airbender

The ZKsync Airbender platform of bflat, and the zkVM runtime library of its
guests, for RV32IM with the ilp32 ABI
(`bflat build --arch riscv32 --libc airbender`).

The platform (`platform/`, see the manifest format in bflat-riscv64's
`docs/manifest.md`) is what bflat links every Airbender guest with:

- `airbender_entry.o` (`entry.S`, `eh.c`): `_start`, which copies the
  initialized data from ROM to RAM and enters the runtime, the unpacker of
  the unwind tables (see below), and the platform interface of
  bflat's pal: `zkvm_platform_exit` (success publishes the 16 output words in
  x10-x25 through the EXIT_SEQUENCE the Airbender tooling looks for; failure
  writes the cycle CSR, which no circuit satisfies) and `zkvm_platform_write`
  (the quasi-UART of the non-determinism CSR).
- `airbender.ld`: the memory map. The ROM at address 0 holds the image, 4 MiB
  in v3: the code and the read-only data, then the load copy of the RAM
  block, then the packed unwind tables. The link fails if the image without
  the tables does not fit, and bflat's post-link step if it does not with
  them.
- `airbender.bflat.manifest`: the platform manifest. The modules of bflat it
  requires, the ISA (no C, A, F or D), the RyuJIT options (unsigned RV32M only,
  no unaligned access, the zkVM tuning measured on the Nethermind guest), the
  post-link steps (the FENCE and signed RV32M rewrites of the native code,
  the packing of the unwind tables, or their removal under `--remove-eh`,
  and the flat images `<output>.bin` and `<output>.text` that Airbender
  loads), and the ISA checks of the linked image, which fail the build on an
  F, D, C or A instruction. The checks need a bflat that reads ELF32 images
  (bflat-riscv64 #69), and the packing one whose patch_elf takes
  `--pack-eh`.

The image keeps its unwind tables, so a `throw` is dispatched to its `catch`
and `finally` blocks. Only a `throw` reads them, so the ROM holds them
packed, and the guest unpacks them into RAM the first time the runtime
looks a frame up:

- `airbender.ld` links `.eh_frame_hdr`, `.eh_frame` and `.dotnet_eh_table`
  to run from RAM, after `.bss`, and reserves `.eh_pack` at the end of the
  ROM. bflat's `patch_elf --pack-eh` packs them there and keeps them out of
  the flat image: `.eh_frame` with its FDEs in the order of the index and
  their addresses as distances, the index left for the guest to rebuild,
  all of it LZ4. It checks on the guest's own tables that the guest's
  unpacker gives the unwinder the same FDE for every function. The
  Nethermind guest's 329 KB take 56 KB of the ROM.
- `_start` unpacks the 12-byte header of `.eh_frame_hdr`, all the runtime
  reads of the tables when it registers its code. The first call of
  `RhpSfiInit` (every walk of the stack: exception dispatch and stack
  traces), `RhFindMethodStartAddress` or
  `RhGetTargetOfUnboxingAndInstantiatingStub` unpacks the rest: the manifest
  wraps them (`--wrap`). A guest that throws nothing never unpacks them; one
  that does pays about 7.5 cycles a byte of the tables once, 2.4M cycles on
  the Nethermind guest.

Build a guest with `--remove-eh` to drop the tables, and a `throw` then goes
to the guest's `ZkvmThrow` handler or exits the guest.

`libairbender.a`, with its manifest `libairbender.bflat.manifest`, supplies
what the guest reaches through `__Internal` P/Invokes
(Nethermind.Zkvm.Abstractions, and the `airbender_` calls of the Nethermind
guest):

- Input and output over Airbender's non-determinism CSR (0x7c0): the input
  words and the output words (`read_input`, `write_output`), and the console
  through the platform.
- The precompiles in C: Keccak-256, SHA-256, RIPEMD-160, BLAKE2 F,
  secp256k1 and P-256 signatures, modexp, BN254, BLS12-381 and KZG point
  evaluation. The field arithmetic runs on Airbender's u256 delegation
  (CSR 0x7ca), Keccak on its Keccak-f delegation.
- BLAKE2s-256 for ZKsync OS guests (`airbender_blake2s256`, `airbender_blake2s_compress`) on the
  BLAKE2s round-function delegation (CSR 0x7c7), ten rounds per compression.

- Guests opt in to witness prehashing by calling `airbender_read_prehashed_input`
  with the same arguments as `read_input`. It hashes witness nodes and code
  while reading the Trusted input and exposes their digests through
  `airbender_prehashed_nodes` and `airbender_prehashed_code`.
- A trie engine over those nodes (`src/mpt.c`, the `airbender_mpt_` calls):
  account and storage reads and writes, and the root. It builds each node
  once, checks the full branches the way the guest's
  `SecuredTrieNodeValidator` does, and hashes a changed branch from the bytes
  of its witness node.
- Hints: values after the trusted input that the library or the guest
  checks where computing them costs more. The division hints
  (`airbender_division_hints`) are checked by the guest. The field hint tape
  holds the slopes of affine additions (secp256k1 batch verification, BN254
  and BLS12-381 additions) and the witnesses that replace the final
  exponentiation of a pairing check. An input without these sections runs
  the same code as before, and a wrong or missing hint only costs the
  computation.
- The log bloom (`airbender_bloom_set`) and the 64-bit division of
  compiler-rt (`__udivdi3`, `__umoddi3`, wrapped by the manifest).

A guest that uses no accelerator links with the platform alone.

The Keccak-f delegation that libairbender calls (CSRs 0x7cc, 0x7cd and
0x7ce) is the one of the zksync-airbender branch
`mb/keccak-03-read-ts-packed-memory-borrows` (7a147da32e0c); the `dev`
branch and v3 have the older `keccak_special5` (0x7cb) only, and their
transpiler rejects an image with the newer CSRs. Run and prove a guest that
calls `zkvm_keccak256`, `keccak_f1600` or `airbender_keccak*` with that
revision. The rest of the platform and libairbender run on `dev` too.

## Build

```bash
build/ci.sh
```

builds both platforms in the image of the `Dockerfile`, runs the gates, and
then the tests under `qemu-riscv32` (`QEMU` names another). The image is the
x64 cross-build container of the .NET runtime that dotnet-riscv and uGC build
in, so clang, lld and the LLVM tools are those of the riscv32 runtime; the rv32im
musl sysroot and the gates come from dotnet-riscv at `DOTNET_RISCV_REF`.
In the image, or with clang, ld.lld and the LLVM tools at hand:

```bash
build/build.sh airbender   # output/airbender: the platform, libairbender.a and libairbender.bflat.manifest
build/build.sh linux       # output/linux/libairbender.a and harness, for tests under qemu-riscv32
build/check.sh airbender linux
```

`SYSROOT` names the rv32 musl sysroot, with the compiler-rt builtins, that the
linux platform compiles and links against. The airbender platform is
freestanding: bflat links it with musl's memory functions and the builtins,
and the build fails if it needs anything else. bflat takes the library with
`--extlib output/airbender/libairbender.bflat.manifest`: it reads every
`.bflat.manifest` of the directory, the platform among them.
`platform/build.sh <dir>` builds the platform alone, with clang and ld.lld only.

The archive holds one object, in which only the entry points are global: the
`zkvm_` accelerators, the I/O of Nethermind.Zkvm.Abstractions (`read_input`,
`write_output`, `sys_write`), the `airbender_` calls of bflat and of the guest,
and the `__wrap_` targets of the manifest. The helpers stay local, so that
their names cannot clash with those of the guest's other native code.

`build/check.sh` fails if an object is not RV32 ilp32 without the C extension
(`check_ilp32.sh` of dotnet-riscv) or carries a compressed, atomic or fence
instruction (`tools/isa_scan.py`), as Airbender decodes RV32IM only.

## Test

`tests/run.py <harness-command...>` checks the precompiles against
pure-Python references, through `tests/harness.c` built against the linux
library and run under qemu-riscv32 (`python3 tests/run.py qemu-riscv32
output/linux/harness`). That build has no u256 delegation, so `u256_soft.c`
computes its results. It fails if the harness answers fewer cases than it was
given.

`tests/mpt/run.sh [rounds] [seed]` builds the trie engine for the host with
the address and undefined-behaviour sanitizers and compares its reads, writes
and roots with a trie built from scratch.

`tests/platform/run-tls.sh` checks that the memory map keeps the initialized
TLS in the ROM copy of the RAM block.

## Verification

The sources in `verify/files.txt` carry ACSL contracts, which Frama-C checks
on both platforms (`-DAIRBENDER` and the linux build), for the rv32im/ilp32
target of `verify/machdep_rv32.yaml`:

| Script | What it proves |
|--------|----------------|
| `verify/check_acsl.py` | Every file parses under Frama-C, and every function it defines, the static inline ones of its headers included, has a contract |
| `verify/run_wp.sh` | WP with RTE guards proves every goal of every file: the contracts, the loop invariants, and the absence of out-of-bounds accesses, signed overflows, bad shifts and other undefined behaviour |
| `verify/run_eva.sh` | Eva runs the harnesses of `verify/eva/` with no alarm, reaching every statement, for the code WP cannot follow |
| `verify/run_cbmc.sh` | CBMC proves, for every value, the bit facts that the WP proofs take as given (`verify/cbmc/`) |

The files are the hashes (`sha256`, `keccak`, `ripemd160`, `blake2f`,
`blake2s`), the Montgomery arithmetic (`mont`), `u256_soft`, MODEXP
(`modexp`), the checks of the witness encodings of the tries
(`mpt_rlp`, which `mpt.c` includes) and the 64-bit division the manifest
wraps `__udivdi3` and `__umoddi3` onto (`udivdi3`): free of undefined
behaviour, with loops that end; `tests/platform/division.c` checks its
quotients against the compiler's.

`modexp` is proved for every operand length up to its 1024-byte cap: the
division of Knuth's algorithm D, the square-and-multiply of any modulus, the
Montgomery exponentiation on the delegation for an odd one, and the check of a
hinted inverse, whose reads of the hint tape stay within it
(`field_tape_ok` in `u256.h`). `mpt_rlp` is proved for any bytes of any length
an int holds: the check of a witness node, of a full or plain branch, and the
decoding of an account and of a slot, read only the bytes they are given.

The elliptic-curve code (`ec.c`, `bn254.c`, `bls12.c` and `ecc.c`) reads a
field element as limbs and as the operands of the delegation alike, which the
typed model of WP cannot follow, so Eva covers it instead
(`verify/eva/ec.c`): every entry point on any input bytes, with no hint tape
or with any, with up to five pairs or items where it takes a count (two
signatures for the batch verification), and called any number of times in a
row, so that what it keeps from one call to the next (the lines of the last
G2 points, the tables of G) is in every state earlier calls can leave. Each
entry point is an analysis of its own. None may report an alarm, which
includes a call of the delegation with operands or an operation its contract
does not allow; on linux too, the analysis takes `u256_op` by that contract,
which `u256_soft.c` is proved to meet. Together they must reach every
statement: `verify/eva/unreached`, a Frama-C plug-in that `run_eva.sh`
builds, lists the statements each analysis reaches. The exceptions are the
lines in `verify/eva/ec.unreached`, each with its reason: the MSM paths that
only batches of more signatures than the two of the harness take, and a case
of `mont_mul` that only `modexp.c` uses. The `split` annotations in the
sources keep apart states that Eva would otherwise merge: a count of pairs,
an MSM bucket, a slope taken from the tape or computed. They are comments to
the compiler.

Where Airbender runs a delegation, an inline asm block, Frama-C sees a
declaration instead, and its contract states what the delegation reads and
writes. The proofs assume that contract. The contract of `u256_op` in
`u256.h` asks for two distinct operands and an operation the delegation
knows, and gives a flag of 0 or 1. So WP checks that no caller passes one
operand twice (which `mont_add` and `mont_mul` copy around) and that a borrow
used as the next operation is `U256_ADD`. On linux, `u256_soft.c` proves the
same contract.

`memcpy` and `memset` have the contracts of the runtime's, in `zkvm.h`: with
a length of 0 they touch no memory. The libc of Frama-C asks for valid
pointers even then, as C11 does, but the hashes pass a pointer just past the
message when it is a whole number of blocks.

A file can give WP more options in `verify/<file>.opts`, with the reason:

- `blake2s.opts`: the two entry points write a message's bytes into the words
  of the delegation's buffers, which the typed memory model of WP cannot
  follow. Eva covers them instead (`verify/eva/blake2s.c`), for every length
  up to four blocks and one byte, at every alignment.
- `udivdi3.opts`: the bit facts of the normalization of a divisor, which
  `verify/cbmc/udivdi3_bits.c` proves for every value.
- `mont.opts`: the `+cast` model, for the comparisons of a `u256d *` with a
  `const u256d *`.
- `modexp.opts`: the `+cast` model, as for `mont`, and the bit facts of the
  lemmas at the top of `modexp.c` and of `norm_shift`, which WP's provers do
  not relate to magnitude: `verify/cbmc/modexp_bits.c` proves them instead,
  for every value.

Not proved: that the operands of the delegation are in RAM and 32-byte
aligned, which the contract cannot state, and that the loop of `mont_init`
that finds R mod n ends, which takes the arithmetic of the delegation
(`terminates \false`).

The platform (`platform_airbender.c`) has an Eva harness of its own
(`verify/eva/platform.c`): the Keccak sponges, of up to two and a half rate
blocks at every alignment, the permutation, the log bloom, the output and the
`memcpy` and `memmove` it wraps, short copies of every length below 128 bytes
and every word alignment of both ends, long ones of six lengths at every
32-byte alignment of both. Its buffers lie at fixed addresses in RAM, so that
Eva knows their alignment, with their ends anywhere up to the end of the
valid range: a source read past its last aligned word, which the code allows
itself, is an alarm there. The Keccak delegation is a call with a contract,
as `u256_op` is.

Not verified, and listed so in `verify/eva/platform.unreached`: the tries of
`mpt.c` built over the checked nodes, whose safety rests on what the checks
establish about each node, which the tests of `tests/mpt/` exercise; and the
reader of the input of `platform_airbender.c`, which `tests/platform/input.c`
exercises. Neither Eva nor WP follows them as they are written (offsets from
the input through several functions, nodes in one arena behind tagged
integers, an allocation aligned through an integer), and CBMC does not finish
on them within hours, even for small inputs. Nor is `platform_linux.c`, the
test platform under qemu, which the guest never links.

The Verify job of CI runs the Frama-C scripts in the `framac/frama-c:30.0`
image, and the CBMC one with the `cbmc` of Ubuntu 26.04. Locally:

```bash
docker run --rm -v "$PWD":/w -w /w framac/frama-c:30.0 \
    sh -c 'python3 verify/check_acsl.py && verify/run_wp.sh && verify/run_eva.sh'
docker run --rm -v "$PWD":/w -w /w ubuntu:26.04 \
    sh -c 'apt-get update -qq && apt-get install -y -qq cbmc gcc libc6-dev > /dev/null && verify/run_cbmc.sh'
```

## Release

The Release workflow (run by hand, with the major.minor version) builds and
tests as CI does and releases `v<version>.<run>`: the platform
(`airbender_entry.o`, `airbender.ld`, `airbender.bflat.manifest`),
`libairbender.a` and `libairbender.bflat.manifest`, and
`libairbender-riscv32.tar.gz` with all of them.
Two more assets are `bflat-signature.sha256`, the SHA-256 of each other
asset, and `bflat-signature.sha256.sig`, its signature. The sign job, the
reusable workflow `sign.yml` of bflat-riscv64, signs the list with the secret
`BFLAT_SIGNING_KEY`; it is the only job that has the key, and it runs no
build. The release job checks the assets against the list and the signature
(`tools/sign_package.py check-files`, with the variable
`BFLAT_SIGNING_PUBLIC_KEY`) before it makes the release.
`tools/sign_package.py` is a copy of the script in bflat-riscv64; keep it the
same.

## Runner

`runner/Dockerfile` is the Airbender CLI at the zksync-airbender commit that
the platform targets, with the cycles of a run printed on stderr. The Release
Airbender runner workflow (run by hand) publishes it as
`nethermindeth/airbender-runner:<commit>`, so that what runs an Airbender guest
pulls it instead of building zksync-airbender:

```bash
docker run --rm -v "$PWD:/n" nethermindeth/airbender-runner:<commit> run \
    --bin /n/nethermind.bin --text /n/nethermind.text \
    --input-file /n/input.hex --cycles 12000000000
```

A pull request that changes the runner builds it without a push.
