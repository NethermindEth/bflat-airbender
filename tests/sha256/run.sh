#!/bin/bash
# airbender_sha256_tree and the SHA-256 schedule of src/sha256.c on the host, with the address and undefined-behaviour
# sanitizers. Usage: tests/sha256/run.sh
set -euo pipefail

TOP="$(cd "$(dirname "$0")/../.." && pwd -P)"
out="$TOP/output/host"
mkdir -p "$out"
${CC:-cc} -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined -I "$TOP/src" \
    -o "$out/sha256_tree" "$TOP/tests/sha256/tree.c"
ASAN_OPTIONS=detect_leaks=0 "$out/sha256_tree"
