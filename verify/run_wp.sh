#!/usr/bin/env bash
# Deductive proof of the ACSL contracts of the sources in verify/files.txt (Frama-C WP).
#
# Each file goes through WP with RTE guards, as a whole translation unit, once for each platform it is built for:
# airbender (-DAIRBENDER, as build/build.sh compiles the guest library) and linux (the library under qemu). The run
# fails unless every goal of every file is proved on every platform. The target is rv32im/ilp32
# (machdep_rv32.yaml). Where Airbender runs a delegation (an inline asm block), Frama-C sees a declaration whose
# contract states what the delegation reads and writes: that contract is assumed, and on linux the C code that
# computes the same result proves it (u256_soft.c for the u256 delegation).
#
# A file can give WP extra options in verify/<file>.opts (one option per line, # comments).
#
# Usage: verify/run_wp.sh [file...]
#   FRAMAC=<frama-c binary>        (default: frama-c)
#   WP_TIMEOUT=<seconds per goal>  (default: 30)
#
# Locally (needs docker):
#   docker run --rm -v "$PWD":/w -w /w framac/frama-c:30.0 verify/run_wp.sh

set -uo pipefail

TOP="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "${TOP}"

FRAMAC="${FRAMAC:-frama-c}"
WP_TIMEOUT="${WP_TIMEOUT:-30}"
NPROC="$(nproc 2>/dev/null || echo 4)"

command -v "${FRAMAC}" > /dev/null 2>&1 || {
	echo "error: frama-c not found (use the framac/frama-c docker image)" >&2
	exit 1
}

# Z3 joins Alt-Ergo where the image has it: why3 must find it first, or WP skips it without a word.
PROVERS=alt-ergo
if command -v why3 > /dev/null 2>&1 && command -v z3 > /dev/null 2>&1 ; then
	why3 config detect > /dev/null 2>&1 && PROVERS=alt-ergo,z3
fi

fail=0
printf "%-12s %-10s %10s  %s\n" file platform proved status
while read -r f platforms ; do
	case "${f}" in ''|'#'*) continue ;; esac
	if [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "${f}" ; then
		continue
	fi
	opts=""
	if [ -f "verify/${f}.opts" ] ; then
		opts=$(grep -v '^[[:space:]]*#' "verify/${f}.opts" | tr '\n' ' ')
	fi
	for p in ${platforms//,/ } ; do
		case "${p}" in
			airbender) def=-DAIRBENDER ;;
			linux) def=-DLINUX ;;
		esac
		# -CC keeps the annotations inside macro bodies; bitrange settles the bounds of masked indices
		# (x & 15), which the provers alone do not find.
		# shellcheck disable=SC2086 # the options are words on purpose
		out=$("${FRAMAC}" -machdep verify/machdep_rv32.yaml -cpp-extra-args="-CC ${def} -Isrc" \
			-wp -wp-rte -wp-timeout "${WP_TIMEOUT}" -wp-par "${NPROC}" -wp-no-warn-memory-model -wp-prover "${PROVERS}" \
			-wp-auto wp:bitrange,wp:bitshift,wp:range,wp:split ${opts} "src/${f}.c" 2>&1)
		rc=$?

		proved=$(echo "${out}" \
			| sed -n 's/.*Proved goals:[[:space:]]*\([0-9][0-9]*\)[[:space:]]*\/[[:space:]]*\([0-9][0-9]*\).*/\1 \2/p' \
			| tail -1)
		ok=${proved%% *}
		total=${proved##* }

		if [ "${rc}" -ne 0 ] || [ -z "${proved}" ] || [ "${ok}" != "${total}" ] || [ "${total}" = "0" ] ; then
			printf "%-12s %-10s %10s  FAILED\n" "${f}" "${p}" "${ok:-?}/${total:-?}"
			echo "${out}" | grep -E "\[(Timeout|Unknown|Failed)\]|[Ee]rror|aborted" | head -20 | sed 's/^/    /'
			fail=1
		else
			printf "%-12s %-10s %10s  ok\n" "${f}" "${p}" "${ok}/${total}"
		fi
	done
done < verify/files.txt

exit "${fail}"
