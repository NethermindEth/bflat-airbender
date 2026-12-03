#!/usr/bin/env bash
# CBMC proofs of the bit facts the WP proofs take as given: the lemmas and ensures that verify/<file>.opts leave out of
# WP (-wp-prop=-...), each proved for every value by a harness of verify/cbmc/.
#
# Usage: verify/run_cbmc.sh
#   CBMC=<cbmc binary>  (default: cbmc)
#
# Locally (needs docker):
#   docker run --rm -v "$PWD":/w -w /w ubuntu:26.04 sh -c 'apt-get update -qq && apt-get install -y -qq cbmc gcc libc6-dev > /dev/null && verify/run_cbmc.sh'

set -uo pipefail

TOP="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "${TOP}"

CBMC="${CBMC:-cbmc}"
command -v "${CBMC}" > /dev/null 2>&1 || {
	echo "error: cbmc not found (apt install cbmc)" >&2
	exit 1
}

# <file in verify/cbmc/>:<harness>
PROOFS="
modexp_bits.c:harness_or_lower_bound
modexp_bits.c:harness_top_half_nonzero
modexp_bits.c:harness_asr32_sign
modexp_bits.c:harness_normalized
udivdi3_bits.c:harness_leading_zeros
udivdi3_bits.c:harness_top_normalized
udivdi3_bits.c:harness_divisor_top
udivdi3_bits.c:harness_low_word
"

fail=0
printf "%-40s  %s\n" harness status
for p in ${PROOFS} ; do
	file=${p%%:*}
	fn=${p##*:}
	# Captured, not piped: a pipe would hide the exit code of cbmc.
	out=$("${CBMC}" "verify/cbmc/${file}" --function "${fn}" --signed-overflow-check --undefined-shift-check 2>&1)
	if [ $? -eq 0 ] && echo "${out}" | grep -q "VERIFICATION SUCCESSFUL" ; then
		printf "%-40s  ok\n" "${file}:${fn}"
	else
		printf "%-40s  FAILED\n" "${file}:${fn}"
		echo "${out}" | grep -E "FAILURE|VERIFICATION|error" | head -10 | sed 's/^/    /'
		fail=1
	fi
done

exit "${fail}"
