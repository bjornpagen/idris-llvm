#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
#
# Pre-link evidence for the one native reactor member. No red zone. Sum
# every static frame once, charging one pointer for a possible saved return
# address at each call. The graph is acyclic. Only poll and destroy call out
# to sealed imports. Those callbacks can use readiness leaves and wake, but
# cannot drive the owner. The caller accounts separately for their frames,
# the Idris call chain and the platform/runtime reserve.
set -eu
export LC_ALL=C
llvm=$1 object=$2 report=$3 system=$4 word=$5
work=$(mktemp -d "${TMPDIR:-/tmp}/reactor.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
case $system in
	Darwin) section=__LLVM,__bitcode ;;
	Linux) section=.llvm.lto ;;
	*) exit 1 ;;
esac
"$llvm/llvm-objcopy" --dump-section "$section=$work/member.bc" "$object" "$work/copy.o"
"$llvm/opt" -passes=verify,print-callgraph,print-callgraph-sccs -disable-output \
	"$work/member.bc" 2>"$work/graph" || { cat "$work/graph" >&2; exit 1; }
"$llvm/llc" -O3 -relocation-model=pic -stop-after=prolog-epilog "$work/member.bc" -o "$work/frames.mir"
usage=${object%.o}.su
if [ "$system" = Darwin ]; then
	# Darwin's embedding driver drops -fstack-usage from the codegen
	# invocation. Replay that step and require identical machine code.
	usage=$work/usage
	"$llvm/llc" -O3 -relocation-model=pic -filetype=obj -stack-usage-file="$usage" \
		"$work/member.bc" -o "$work/replay.o"
	for input in "$object" "$work/replay.o"; do
		"$llvm/llvm-objcopy" --dump-section "__TEXT,__text=$work/${input##*/}.text" "$input" "$work/copy.o"
	done
	cmp "$work/${object##*/}.text" "$work/replay.o.text"
fi

awk -v word="$word" '
function fail(reason) { print "reactor stack: " reason " " fn > "/dev/stderr"; failed=1; exit 1 }
FILENAME == ARGV[1] {
	n=split($(NF-2), path, ":"); fn=path[n]
	if ($NF != "static" || $(NF-1) !~ /^[0-9]+$/ || fn in frames) fail("invalid stack usage")
	frames[fn]=$(NF-1); count++; next
}
FILENAME == ARGV[2] {
	if ($1 == "name:") fn=$2
	if ($1 == "hasOpaqueSPAdjustment:" && $2 == "false") fixed[fn]=1
	if ($1 == "stackSize:") {
		if (!(fn in frames) || $2 != frames[fn] || fn in measured) fail("inconsistent machine frame")
		measured[fn]=1
		bytes=$2 + word
		total+=bytes
		if (bytes > biggest) biggest=bytes
	}
	if (/type: variable-sized/ || ($1 ~ /^stackSize(ZPR|PPR):$/ && $2 != 0)) fail("nonstatic frame")
	next
}
/^Call graph node for function:/ { split($6, parts, "\047"); fn=parts[2] }
/calls external node/ && !/CS<None>/ {
	if (fn !~ /_23idris_rt_reactor_native(4pass|6retire)$/) fail("unbound call in")
	callbacks++
}
/^SCC #[0-9]+:/ {
	if ($3 ~ /,/ || /self-loop/) fail("recursive component")
	seen[$3]=1
}
END {
	if (failed) exit 1
	if (!count || !("idris_rt_reactor_collect" in frames) || !callbacks) fail("incomplete evidence")
	for (fn in frames) if (!fixed[fn] || !measured[fn] || !seen[fn]) fail("missing fixed frame or graph entry")
	print total; print biggest
}' "$usage" "$work/frames.mir" "$work/graph" >"$work/result"
mv "$work/result" "$report"
