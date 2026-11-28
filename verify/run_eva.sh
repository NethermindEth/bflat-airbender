#!/usr/bin/env bash
# Abstract interpretation (Frama-C Eva) of the harnesses in verify/eva/, for the functions WP cannot follow (see the
# .opts files that name them). Each harness includes its source file and calls its entry points on every input in
# a range; the run fails unless Eva reaches every statement and reports no alarm and no unproved annotation, on
# every platform the source is built for.
#
# Usage: verify/run_eva.sh [harness...]
#   FRAMAC=<frama-c binary>  (default: frama-c)
#
# Locally (needs docker):
#   docker run --rm -v "$PWD":/w -w /w framac/frama-c:30.0 verify/run_eva.sh

set -uo pipefail

TOP="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "${TOP}"

FRAMAC="${FRAMAC:-frama-c}"

# <harness in verify/eva/> <platforms>
HARNESSES="
blake2s airbender,linux
"

command -v "${FRAMAC}" > /dev/null 2>&1 || {
	echo "error: frama-c not found (use the framac/frama-c docker image)" >&2
	exit 1
}

fail=0
printf "%-12s %-10s  %s\n" harness platform status
while read -r h platforms ; do
	[ -n "${h}" ] || continue
	if [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "${h}" ; then
		continue
	fi
	for p in ${platforms//,/ } ; do
		case "${p}" in
			airbender) def=-DAIRBENDER ;;
			linux) def=-DLINUX ;;
		esac
		# The precision lets Eva follow each message length on its own.
		out=$("${FRAMAC}" -machdep verify/machdep_rv32.yaml -cpp-extra-args="-CC ${def} -Isrc" \
			-eva -eva-precision 3 -eva-split-limit 300 "verify/eva/${h}.c" 2>&1)
		rc=$?
		if [ "${rc}" -ne 0 ] || ! echo "${out}" | grep -q "^  0 alarms generated" || \
		   ! echo "${out}" | grep -qE "statements reached \(out of [0-9]+\): 100% coverage" || \
		   echo "${out}" | grep -qE "status (unknown|invalid)|degeneration" ; then
			printf "%-12s %-10s  FAILED\n" "${h}" "${p}"
			echo "${out}" | grep -E "eva:alarm|alarms generated|coverage|status (unknown|invalid)|degeneration|[Ee]rror" \
				| head -20 | sed 's/^/    /'
			fail=1
		else
			printf "%-12s %-10s  ok\n" "${h}" "${p}"
		fi
	done
done <<< "${HARNESSES}"

exit "${fail}"
