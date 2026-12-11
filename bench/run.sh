#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Runs the benchmarks (make bench): each program built by this compiler, by
# the stock Idris Chez backend (the same source), and by the pinned clang -O2
# (the main.c beside it; linked as our programs are, with the flags
# idris-llvm --print-link-flags names for the target, GMP among them), on
# the same input, or by those of the three --compilers names. clang compiles for the CPU this compiler targets, with
# the flags it was derived from (idris-llvm --print-cpu-flags), and without
# floating-point contraction,
# which this compiler never does: the columns compare compilers, not
# instruction sets or rounding. Prints
# what it ran on (the host, its CPU and every compiler's
# version, and the machine's load as the run starts and ends) on stderr,
# checks that this compiler's and clang's outputs agree (agree, below)
# when it times both, and then prints bench/report.sh's results: the best
# of several wall-clock times per compiler and the wall-clock time this
# compiler took to compile each program. The Chez column is a time and
# nothing more: its output is never compared, since what Chez prints is no
# specification of a program (a value Chez prints otherwise, "+inf.0"
# against the runtime's "inf", is no failure of anything here).
#
#     bench/run.sh [--runs N] [--record DIR] [--compilers NAME,...] [name ...]
#
# The compilers a run times are a list of names, all three by default:
# idris-llvm (this compiler), chez (the stock Idris on Chez) and clang (the
# pinned clang -O2). A run that weighs a change of this compiler against
# its parent's times idris-llvm and clang: their outputs are held to each
# other, and each benchmark's time against clang's in the same run is what
# two runs compare by (bench/report.sh), while the Chez column, a time and
# nothing more, would add hours that comparison never reads.
#
# With --record, the run's record (every timed run, the compile times, what
# it ran on and every failure; bench/report.sh describes it) is kept in DIR,
# with the results and charts made from it. A benchmark that a compiler
# does not build or run, whose input cannot be made, or whose outputs from
# this compiler and clang disagree, is a row of the record saying so, and
# the run goes on to the rest; the record is kept, and any failure is the
# run's exit status.
#
# Times come from now_ns (tools/host.sh). Every program runs on the stack
# the system gives; a compiled program's native stack is its own, small
# and computed when it is built. The Idris environment is the Makefile's,
# set here too, so that a direct run builds against this checkout's libs/:
# this compiler on its own prefix, the stock Idris on the pinned prefix and
# what this checkout installed for it (`make bench` makes both). Every
# build and run is killed after 1800 seconds, and a benchmark that times
# out fails: the Chez runs at the game's sizes are the slow ones
# (fannkuch-redux took 1219 s in the 2026-10-13 record).

root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"
unset IDRIS2_PATH IDRIS2_PACKAGE_PATH IDRIS2_INC_CGS IDRIS2_INC_SRC IDRIS2_DATA IDRIS2_LIBS IDRIS2_CG IDRIS2_BOOT
export IDRIS2_PREFIX="$checkout_prefix"
if [ -z "${CHEZ-}" ]; then
  CHEZ=$(stamp_field "$idris_prefix" scheme)
  [ -z "$CHEZ" ] || export CHEZ
fi
# Where the stock Idris finds the packages of libs/ in its own format.
host_packages=$(IDRIS2_PREFIX=$host_prefix "$idris2" --libdir) || exit 1
bench=$root/bench

# label_of NAME: the column of the compiler a --compilers name names.
label_of() {
  case $1 in
    idris-llvm) echo 'this compiler' ;;
    chez) echo 'Idris Chez' ;;
    clang) echo 'clang -O2' ;;
    *) return 1 ;;
  esac
}

# A benchmark is a directory bench/<name>/ holding Main.idr, main.c (the
# same program in C, or a link to the main.c of the program it ports), and
# one of
#   input       its stdin, given literally (a number, usually);
#   input-from  "<generator> <argument>": its stdin is what the C version of
#               the benchmark <generator> prints for <argument>, as the
#               benchmarks game feeds fasta's output to k-nucleotide;
# and, where it uses libs/,
#   packages    the installed Idris packages the program uses, for this
#               compiler and for Chez alike.
# Every input is large enough that start-up does not matter.
all=$(cd "$bench" && for d in */; do [ -f "$d/Main.idr" ] && { [ -f "$d/input" ] || [ -f "$d/input-from" ]; } && echo "${d%/}"; done | LC_ALL=C sort | tr '\n' ' ')

die() {
  echo "$*" >&2
  exit 1
}

[ -n "$timeout_cmd" ] || die "$timeout_missing, so a benchmark could hang"
now_ns > /dev/null || die "no clock to time the benchmarks with"
limit=1800

# bounded CMD...: CMD, killed after $limit seconds; a timeout exits 124.
bounded() {
  "$timeout_cmd" -k 5 "$limit" "$@"
  bounded_status=$?
  case $bounded_status in
    124 | 137) echo "timed out after ${limit}s: ${1##*/}" >&2; return 124 ;;
  esac
  return "$bounded_status"
}

# The CPU is decided in one place, the target entry, as the pinned clang's
# flags for it, from which the build derived the CPU programs are compiled
# for; clang compiles the C versions with the same flags.
cpu_flags=$("$idris_llvm" --print-cpu-flags) || die "idris-llvm names no CPU flags; run make build"
target_triple=$("$idris_llvm" --print-target-triple) || die "idris-llvm names no target triple; run make build"
# How the target links a program (a PIE on the system's C library) is
# decided there too; the C programs and the input
# generators are linked so, as this compiler's programs are.
link_flags=$("$idris_llvm" --print-link-flags) ||
  die "idris-llvm --print-link-flags names no link flags for the target; run make build"

usage="usage: bench/run.sh [--runs N] [--record DIR] [--compilers NAME,...] [name ...]"
runs=5
keep=
names=
compilers=idris-llvm,chez,clang
while [ $# -gt 0 ]; do
  case $1 in
    --runs) [ $# -ge 2 ] || die "$usage"; runs=$2; shift ;;
    --runs=*) runs=${1#--runs=} ;;
    --record) [ $# -ge 2 ] || die "$usage"; keep=$2; shift ;;
    --record=*) keep=${1#--record=} ;;
    --compilers) [ $# -ge 2 ] || die "$usage"; compilers=$2; shift ;;
    --compilers=*) compilers=${1#--compilers=} ;;
    -*) die "$usage" ;;
    *) names="$names $1" ;;
  esac
  shift
done
[ -n "$names" ] || names=$all
case $runs in
  '' | *[!0-9]*) die "--runs takes a number" ;;
esac
# The columns timed, in the record's one order whatever the list's, each
# once: labels, separated by |.
for compiler in $(printf '%s' "$compilers" | tr ',' ' '); do
  label_of "$compiler" > /dev/null ||
    die "--compilers: $compiler is none of idris-llvm, chez and clang"
done
labels=
for compiler in idris-llvm chez clang; do
  case ",$compilers," in
    *",$compiler,"*) labels="${labels:+$labels|}$(label_of "$compiler")" ;;
  esac
done
[ -n "$labels" ] || die "--compilers names no compiler"
if [ -n "$keep" ] && [ -e "$keep" ] && [ -n "$(ls -A "$keep" 2> /dev/null)" ]; then
  die "--record $keep: not an empty directory; a record is never overwritten"
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/idris-llvm-bench.XXXXXX") || exit 1
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
record=$tmp/record
mkdir "$record"
: > "$record/samples.tsv"
: > "$record/compile.tsv"
: > "$record/failures.tsv"

# failed COMPILER HOW: the benchmark failed for COMPILER's column (or `-`
# for its input), as HOW says, a row of the record; the run goes on.
failed() {
  printf '%s\t%s\t%s\n' "$name" "$1" "$2" | tr -d '\r' >> "$record/failures.tsv"
  echo "$name: $1: $2" >&2
}

# What the run measured on, first, so that its record describes itself:
# when and at which revision, the host, its CPU and each
# column's compiler, or why it reads n/a.
first_line() {
  "$@" 2>&1 | head -n 1
}
revision=$(git -C "$root" describe --always --dirty 2> /dev/null) || revision=unknown
# load: the system's load averages, as uptime prints them on every host.
load() {
  uptime | sed 's/.*load average[s]*: *//'
}
{
  echo "Measured on $(date -u '+%Y-%m-%d at %H:%M UTC'), at $revision."
  echo
  echo "Host: $(uname -srm), $(cpu_name), $(getconf _NPROCESSORS_ONLN 2> /dev/null || echo 1) CPUs; load averages $(load) as the run started."
  echo
  IFS='|'
  set -- $labels
  unset IFS
  for label; do
    case $label in
      'this compiler') echo "- this compiler: $revision, for $target_triple, CPU flags: $(printf "%s\n" "$cpu_flags" | paste -s -d ' ' -); link flags: $(printf "%s" "$link_flags" | tr "\n" " ")" ;;
      'Idris Chez') echo "- Idris Chez: $(first_line "$idris2" --version); Chez Scheme $(first_line "${CHEZ:-scheme}" --version)" ;;
      'clang -O2') echo "- clang -O2: $(first_line "$pinned_cc" --version)" ;;
    esac
  done
} > "$record/about"
printf '%s\n' "$labels" | tr '|' '\n' > "$record/compilers"
cat "$record/about" >&2

# idris_sources DIR: the benchmark's Idris source, its Main.idr, in DIR.
idris_sources() {
  mkdir "$1"
  cp "$bench/$name/Main.idr" "$1/"
}

# build LABEL: the command that runs the benchmark built one way, in $cmd,
# or nothing if that compiler has no build of it (Chez, for a program over
# idris-array) or failed; a failure is reported.
build() {
  cmd=
  missing=
  case $1 in
    'this compiler')
      idris_sources "$work/ours"
      compile_start=$(now_ns)
      # shellcheck disable=SC2086 # the packages are words
      bounded "$root/tools/compile.sh" $packages "$work/ours/Main.idr" prog > "$work/build.log" 2>&1 &&
        cmd=$work/ours/build/exec/prog
      # The whole command's wall time: idris-llvm (frontend, pipeline and link).
      printf '%s\t%s\n' "$name" "$(( $(now_ns) - compile_start ))" >> "$record/compile.tsv"
      ;;
    'Idris Chez')
      # The array library's generating set means only what this compiler
      # makes of it, so a program over it has no Chez column.
      case " $packages " in *' -p idris-array '*) missing=yes; return ;; esac
      idris_sources "$work/chez"
      # shellcheck disable=SC2086 # the packages are words
      (cd "$work/chez" && export IDRIS2_PREFIX="$idris_prefix" IDRIS2_PACKAGE_PATH="$host_packages" &&
        bounded "$idris2" --no-banner --no-color --no-prelude $packages --cg chez -o prog Main.idr) \
        > "$work/build.log" 2>&1 && cmd=$work/chez/build/exec/prog
      ;;
    'clang -O2')
      # shellcheck disable=SC2086 # cpu_flags and link_flags hold flags, split on spaces
      bounded "$pinned_cc" -O2 $cpu_flags -ffp-contract=off \
        "$bench/$name/main.c" \
        -o "$work/$name-c" $link_flags -lm > "$work/build.log" 2>&1 &&
        cmd=$work/$name-c
      ;;
  esac
  if [ -z "$cmd" ] && [ -z "$missing" ]; then
    cat "$work/build.log" >&2
    failed "$1" "does not build: $(grep -m 1 -i 'error' "$work/build.log" | tr '\t' ' ' | cut -c 1-200)"
  fi
}

# timed CMD OUT: $runs runs of CMD on the input, each one's wall-clock time
# a sample of the record; the last run's stdout in OUT. A run that does not
# exit 0 is the column's failure, and its runs stop there, with no OUT.
timed() {
  run=0
  while [ "$run" -lt "$runs" ]; do
    start=$(now_ns)
    # On the stack the system gives: a compiled program's own is the one
    # it was built with, computed from its frames, and its recursions keep
    # their depth on frame stacks; a C program that needs more fails here,
    # as it would anywhere.
    bounded "$1" < "$work/stdin" > "$2" 2> "$work/stderr"
    status=$?
    end=$(now_ns)
    if [ "$status" -ne 0 ]; then
      rm -f "$2"
      failed "$label" "exited $status: $(head -n 1 "$work/stderr" | tr '\t' ' ' | cut -c 1-200)"
      return 1
    fi
    printf '%s\t%s\t%s\t%s\n' "$name" "$stdin" "$label" "$((end - start))" >> "$record/samples.tsv"
    run=$((run + 1))
  done
}

# agree A B: the two outputs are the same text, where a number either
# writes with a point or an exponent is read as a number and held to 1e-9
# (of itself, or absolutely below 1): a double prints in Idris as the
# shortest text that reads back, in C as printf writes it. Every other
# byte, an integer's digits included, is the same in both. An output with
# a NUL byte (a PBM image) agrees only byte for byte.
agree() {
  cmp -s "$1" "$2" && return 0
  for agree_file in "$1" "$2"; do
    [ "$(LC_ALL=C tr -d '\000' < "$agree_file" | wc -c)" -eq "$(wc -c < "$agree_file")" ] || return 1
  done
  # The lines below are read without their ends: the last byte says
  # whether the last line has one.
  [ "$(tail -c 1 "$1" | od -An -c)" = "$(tail -c 1 "$2" | od -An -c)" ] || return 1
  LC_ALL=C awk '
    # The file as tokens: per line, its text between numbers and each
    # number, then the rest of the line with its end.
    function tokens(file, token, number,   line, count) {
      count = 0
      while ((getline line < file) > 0) {
        while (match(line, /-?[0-9]+(\.[0-9]+)?([eE][-+]?[0-9]+)?/)) {
          token[++count] = substr(line, 1, RSTART - 1); number[count] = 0
          token[++count] = substr(line, RSTART, RLENGTH); number[count] = 1
          line = substr(line, RSTART + RLENGTH)
        }
        token[++count] = line "\n"; number[count] = 0
      }
      close(file)
      return count
    }
    function abs(x) { return x < 0 ? -x : x }
    function integer(s) { return s !~ /[.eE]/ }
    BEGIN {
      n = tokens(ARGV[1], xs, xn); m = tokens(ARGV[2], ys, yn)
      if (n != m) exit 1
      for (i = 1; i <= n; i++) {
        if (xn[i] != yn[i]) exit 1
        if (!xn[i] || (integer(xs[i]) && integer(ys[i]))) {
          if (xs[i] != ys[i]) exit 1
          continue
        }
        x = xs[i] + 0; y = ys[i] + 0
        if (abs(x - y) > 1e-9 * (abs(x) > 1 ? abs(x) : 1)) exit 1
      }
      exit 0
    }' "$1" "$2"
}

for name in $names; do
  [ -f "$bench/$name/Main.idr" ] || die "unknown benchmark: $name"
  [ -f "$bench/$name/main.c" ] || die "$name: no main.c"
  work=$tmp/$name
  mkdir "$work"
  packages=
  if [ -f "$bench/$name/packages" ]; then
    for package in $(cat "$bench/$name/packages"); do packages="$packages -p $package"; done
  fi
  if [ -f "$bench/$name/input" ]; then
    stdin=$(cat "$bench/$name/input")
    printf '%s' "$stdin" > "$work/stdin"
  elif [ -f "$bench/$name/input-from" ]; then
    stdin=$(cat "$bench/$name/input-from")
    set -- $stdin
    [ -f "$bench/$1/main.c" ] || die "$name: the generator $1 has no main.c"
    # shellcheck disable=SC2086 # link_flags holds flags, split on spaces
    if ! bounded "$pinned_cc" -O2 "$bench/$1/main.c" -o "$work/generator" $link_flags -lm; then
      failed - "its input's generator, $1, does not build"
      continue
    fi
    if ! printf '%s' "$2" | bounded "$work/generator" > "$work/stdin"; then
      failed - "its input's generator, $1, fails"
      continue
    fi
  else
    die "$name: no input or input-from"
  fi
  echo "$name" >&2
  IFS='|'
  set -- $labels
  unset IFS
  for label; do
    build "$label"
    [ -z "$cmd" ] || timed "$cmd" "$work/$label.out"
  done
  # This compiler's output is held to clang's, the program rebuilt in C,
  # when the run times both and both ran; outputs that disagree are this
  # compiler's failure. The Chez column is timed only.
  ours="$work/this compiler.out"
  theirs="$work/clang -O2.out"
  if [ -f "$ours" ] && [ -f "$theirs" ] && ! agree "$ours" "$theirs"; then
    failed 'this compiler' "its output and clang's disagree: $(cmp "$ours" "$theirs" | head -n 1)"
  fi
done
echo "Load averages $(load) as the run ended." >> "$record/about"

# The record holds every run that ran and a row for every benchmark that
# failed, how, and for which compiler; what it shows is bench/report.sh's.
# It is kept either way, and a failure is the run's exit status.
sh "$bench/report.sh" "$record" > /dev/null || die "bench/report.sh failed on the record"
if [ -n "$keep" ]; then
  mkdir -p "$keep" && cp "$record"/* "$keep"/ || die "cannot keep the record in $keep"
fi
cat "$record/results.md"
[ ! -s "$record/failures.tsv" ] || exit 1
