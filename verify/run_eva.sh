#!/usr/bin/env bash
# Abstract interpretation (Frama-C Eva) of the harnesses in verify/eva/, for the code WP cannot follow (see the .opts
# files that name it, and the elliptic-curve sources, whose field elements are read as words and as delegation
# operands alike). A harness calls its entry points on every input in a range. The run fails unless Eva reports no
# alarm and no unproved annotation, on every platform the sources are built for, and reaches every statement.
#
# A harness with several entry points (functions eva_*) has an analysis per entry point, run in parallel: each must
# report no alarm, and every statement must be reached by one of them (verify/eva/unreached, a Frama-C plug-in,
# lists the places each analysis reaches), but for the lines verify/eva/<harness>.unreached names, as
# "<file>: <the line, trimmed>" or "<file>: function <name>", each with the reason in a comment above it.
#
# Usage: verify/run_eva.sh [harness...]
#   FRAMAC=<frama-c binary>  (default: frama-c)
#   JOBS=<parallel analyses> (default: the processor count)
#   ENTRIES=<regex>          only the entry points it matches, and no check of coverage (to look into one)
#   PLATFORMS=<list>         only these platforms, comma-separated
#
# Locally (needs docker):
#   docker run --rm -v "$PWD":/w -w /w framac/frama-c:30.0 verify/run_eva.sh

set -uo pipefail

TOP="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "${TOP}"

FRAMAC="${FRAMAC:-frama-c}"
JOBS="${JOBS:-$(nproc 2> /dev/null || echo 2)}"

# <harness in verify/eva/> <platforms>
HARNESSES="
blake2s airbender,linux
ec airbender,linux
platform airbender
"

# The sources besides the harness and the options of its analyses.
harness_setup() {
	local h=$1 p=$2
	case "${h}" in
		blake2s)
			# blake2s.c includes its source. The precision lets Eva follow each message length on its own.
			sources=()
			options=(-eva-precision 3 -eva-split-limit 300)
			;;
		platform)
			# The buffers of the harness at fixed addresses in RAM (verify/eva/platform.c), and a state per length and
			# alignment it splits.
			sources=()
			options=(-eva-precision 1 -absolute-valid-range 0x4000000-0x400ffff -eva-split-limit 2000
				-eva-auto-loop-unroll 64 -eva-split-return auto)
			;;
		ec)
			# u256_op by its contract on linux too: run_wp.sh proves that u256_soft.c meets it, and the analysis of
			# its body at each of the many thousand calls would take hours.
			sources=(src/ec.c src/bn254.c src/bls12.c src/ecc.c src/mont.c)
			# Every loop of a constant count of at most 300 unrolled (the digits of a scalar, the steps of a Miller
			# loop, the tables of multiples), and the states of a call kept apart by its result (a hint taken or
			# not), so that what one iteration or one outcome writes is known whole where it is read. The split
			# annotations of the sources keep up to a state per bucket of an MSM apart.
			options=(-eva-precision 1 -eva-auto-loop-unroll 300 -eva-split-return auto -eva-split-limit 1000)
			;;
	esac
}

# Options of one entry point, after those of its harness.
entry_options() {
	case "$1" in
		# The MSM's loops over its terms and windows run to some hundred steps each, and a state per bucket
		# (the split annotations of ecc.c) is enough there: unrolled further, the analysis takes hours.
		eva_secp256k1_verify_batch) echo -eva-auto-loop-unroll 64 ;;
	esac
}
export -f entry_options

command -v "${FRAMAC}" > /dev/null 2>&1 || {
	echo "error: frama-c not found (use the framac/frama-c docker image)" >&2
	exit 1
}

work=$(mktemp -d)
trap 'rm -rf "${work}"' EXIT

# The plug-in, built where the sources are left untouched.
plugin=""
build_plugin() {
	[ -n "${plugin}" ] && return 0
	cp -r verify/eva/unreached "${work}/unreached"
	if ! (cd "${work}/unreached" && dune build ./unreached.cmxs 2>&1) ; then
		echo "error: cannot build verify/eva/unreached" >&2
		return 1
	fi
	plugin="${work}/unreached/_build/default/unreached.cmxs"
}

# Runs one analysis into <log>; <main> is the entry point, or "" for main.
analyse() {
	local log=$1 main=$2 def=$3 h=$4
	shift 4
	local args=(-machdep verify/machdep_rv32.yaml -cpp-extra-args="-CC ${def} -Isrc" -eva "$@")
	[ -n "${main}" ] && args+=(-main "${main}" -load-module "${plugin}" $(entry_options "${main}"))
	"${FRAMAC}" "${args[@]}" "verify/eva/${h}.c" > "${log}" 2>&1
	echo $? > "${log}.rc"
}
export -f analyse
export FRAMAC

# Whether the analysis of <log> passed: no error, alarm, unproved annotation or degeneration. With <coverage>, also
# every statement reached.
passed() {
	local log=$1 coverage=$2
	[ "$(cat "${log}.rc")" -eq 0 ] && grep -q "^  0 alarms generated" "${log}" &&
		! grep -qE "status (unknown|invalid)|degeneration" "${log}" &&
		{ [ -z "${coverage}" ] || grep -qE "statements reached \(out of [0-9]+\): 100% coverage" "${log}"; }
}

report() {
	grep -E "eva:alarm|alarms generated|coverage|status (unknown|invalid)|degeneration|[Ee]rror" "$1" |
		head -20 | sed 's/^/    /'
}

# One analysis: of entry point <main> ("" for main) of harness <h> on platform <p>, into <log>.
job() {
	local log=$1 h=$2 p=$3 main=$4 def
	case "${p}" in
		airbender) def=-DAIRBENDER ;;
		linux) def=-DLINUX ;;
	esac
	harness_setup "${h}" "${p}"
	analyse "${log}" "${main}" "${def}" "${h}" "${options[@]}" "${sources[@]}"
}
export -f job harness_setup

# The harnesses and platforms asked for, each with its entry points.
runs=()
while read -r h platforms ; do
	[ -n "${h}" ] || continue
	if [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "${h}" ; then
		continue
	fi
	entries=$(grep -oE "^void eva_[a-z0-9_]+\(void\)" "verify/eva/${h}.c" | sed 's/^void //; s/(void)$//')
	if [ -n "${ENTRIES:-}" ] ; then
		[ -n "${entries}" ] || continue
		entries=$(echo "${entries}" | grep -E "${ENTRIES}") || continue
	fi
	for p in ${platforms//,/ } ; do
		if [ -n "${PLATFORMS:-}" ] && ! echo ",${PLATFORMS}," | grep -q ",${p}," ; then
			continue
		fi
		runs+=("${h} ${p} $(echo ${entries})")
	done
done <<< "${HARNESSES}"

# Every analysis of every run at once, JOBS at a time, the longest (an MSM, the pairings) first.
fail=0
for r in "${runs[@]}" ; do
	set -- ${r}
	[ $# -gt 2 ] && { build_plugin || exit 1; }
done
export plugin
for r in "${runs[@]}" ; do
	set -- ${r}
	h=$1 p=$2
	shift 2
	mkdir -p "${work}/${h}.${p}"
	if [ $# -eq 0 ] ; then
		printf '%s %s %s %s\n' 1 "${work}/${h}.${p}/main.log" "${h}" "${p}"
	fi
	for e in "$@" ; do
		case "${e}" in
			*verify_batch*|*pairing*|*kzg*) w=0 ;;
			*) w=1 ;;
		esac
		printf '%s %s %s %s %s\n' "${w}" "${work}/${h}.${p}/${e}.log" "${h}" "${p}" "${e}"
	done
done | sort -s -k1,1 | cut -d' ' -f2- |
	xargs -P "${JOBS}" -L 1 bash -c 'job "$0" "$1" "$2" "${3:-}"' 2> /dev/null

printf "%-12s %-10s %-32s %s\n" harness platform entry status
for r in "${runs[@]}" ; do
	set -- ${r}
	h=$1 p=$2
	shift 2
	if [ $# -eq 0 ] ; then
		log="${work}/${h}.${p}/main.log"
		if passed "${log}" coverage ; then
			printf "%-12s %-10s %-32s ok\n" "${h}" "${p}" main
		else
			printf "%-12s %-10s %-32s FAILED\n" "${h}" "${p}" main
			report "${log}"
			fail=1
		fi
		continue
	fi
	for e in "$@" ; do
		log="${work}/${h}.${p}/${e}.log"
		if passed "${log}" "" ; then
			printf "%-12s %-10s %-32s ok\n" "${h}" "${p}" "${e}"
		else
			printf "%-12s %-10s %-32s FAILED\n" "${h}" "${p}" "${e}"
			report "${log}"
			fail=1
		fi
	done
	[ -n "${ENTRIES:-}" ] && continue
	# The places of statements in src/ that no entry point reaches, but for the lines verify/eva/<harness>.unreached
	# names, each with the reason no input of the harness gets there.
	allowed="verify/eva/${h}.unreached"
	unreached=$(cat "${work}/${h}.${p}"/*.log | grep "^STMT [a-z]* src/" |
		awk '$2 == "reached" { r[$3] = 1 } { all[$3] = $4 } END { for (l in all) if (!(l in r)) print l, all[l] }' |
		sort -t: -k1,1 -k2,2n -k3,3n |
		while read -r place fn ; do
			f=${place%%:*} rest=${place#*:}
			l=${rest%%:*}
			text=$(sed -n "${l}p" "${f}" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//')
			[ -f "${allowed}" ] && grep -qxF -e "${f}: ${text}" -e "${f}: function ${fn}" "${allowed}" && continue
			echo "${place} (${fn}): ${text}"
		done)
	if [ -n "${unreached}" ] ; then
		printf "%-12s %-10s %-32s FAILED\n" "${h}" "${p}" "(coverage)"
		echo "${unreached}" | sed 's/^/    unreached: /'
		fail=1
	else
		printf "%-12s %-10s %-32s ok\n" "${h}" "${p}" "(coverage)"
	fi
done

exit "${fail}"
