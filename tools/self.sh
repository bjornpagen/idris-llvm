#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# The frontend compiled by itself: the stages of self-hosting, after the
# optimized build (`make build PRESET=release`) and the checker installed into
# the frontend's prefix (`make self` makes both first).
#
#     tools/self.sh [STAGE]
#
# A stage is two programs, run one after the other, each alone: the
# frontend, which compiles compiler/src to a module, and then idris-llvm,
# which compiles that module to an executable, idris-llvm-front.
# Each half has its own time, its own peak memory and its own limit, and
# the module stays when the pipeline fails: idris-llvm never writes or
# removes a module it is given, so the pipeline half can be run again on
# it by hand. Stage 1's frontend is the one the build made (Idris built
# it; it runs on Chez); stage N's, after it, is the idris-llvm-front stage
# N-1 made. The pipeline is the optimized build's idris-llvm in every
# stage: the self compile is a production compile of the largest program
# the compiler has, and the dev build, which the tests run, is not
# optimized.
#
# Each stage compiles a fresh copy of compiler/src, at the one path
# build/self/src, against the same prefix, so that nothing differs between
# two stages but the frontend, and no TTC one stage wrote is loaded by the
# next. Stage N keeps, in build/self/stageN/:
#   idris-llvm-front.mlirbc
#                        the frontend's module
#   frontend-timing      the frontend's phases (its --timing)
#   frontend-stdout, frontend-stderr
#   frontend-kib         the frontend's peak memory, in KiB, as peak_memory
#                        (tools/host.sh) reads it: on macOS its physical
#                        footprint, on Linux its resident set
#   frontend-seconds     its wall time, from which later stages' limits are set
#   ttc/                 build/self/src/build as the frontend left it: the
#                        TTCs of compiler/src
#   pipeline-stdout, pipeline-stderr
#                        idris-llvm's; the stderr ends with its phases'
#                        times (-mlir-timing)
#   pipeline-kib         idris-llvm's peak memory, in KiB, read the same way
#   pipeline-seconds     its wall time
#   idris-llvm-front     the executable
#
# STAGE (default 3) is the last stage made. At 3, stages 2 and 3 must be
# the same, byte for byte: the executable, its module and every TTC.
# Stage 1 is compared with nothing: its frontend runs on Chez.
#
# `tools/self.sh 1` is the frontend's record on the self compile and then
# the pipeline's on its module, in build/self/stage1 (self-hosting's S1
# and S3).
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"

[ -n "$timeout_cmd" ] || { echo "error: $timeout_missing, so a stage could hang" >&2; exit 1; }

# Stage 1 is the census: neither half has run to its end on the frontend's
# own source, so both run with no limit (timeout's 0), since a run cut short
# records nothing. Every later half is stopped after five times what the
# same half took in stage 1 (its NAME-seconds), so that a half that does not
# end cannot hold the machine for hours: a limit is a fact measured, never
# guessed. Stage 2's frontend is native where stage 1's ran on Chez, so the
# factor only errs on the generous side.
limit_factor=5

last=${1:-3}
self=$root/build/self
mkdir -p "$self"

# half NAME LIMIT CMD...: CMD, half NAME of stage $n, under its own
# timeout and peak_memory: stopped after LIMIT seconds and killed 10 s
# later if it has not ended (the grace harness/testutils.sh gives every test
# run). peak_memory runs inside the timeout, so that CMD itself is the
# process it measures. Its output is $out/NAME-stdout and $out/NAME-stderr,
# its peak memory $out/NAME-kib. It prints how it ended; one that failed
# ends the run, with the last 30 lines of its stderr.
half() {
  half_name=$1
  half_limit=$2
  shift 2
  half_started=$(date +%s)
  "$timeout_cmd" -k 10 "$half_limit" sh -c '. "$0"; peak_memory "$@"' "$root/tools/host.sh" "$out/$half_name-kib" "$@" \
    > "$out/$half_name-stdout" 2> "$out/$half_name-stderr" &
  half_pid=$!
  # timeout(1) puts the half in a process group of its own, which a
  # terminal's signal does not reach: an interrupt, a termination or a
  # hangup of this script goes on to timeout, which sends it on to the
  # half, and the wait goes on until the half has ended.
  trap 'kill -TERM "$half_pid" 2> /dev/null' INT TERM HUP
  wait "$half_pid"
  half_status=$?
  while kill -0 "$half_pid" 2> /dev/null; do
    wait "$half_pid"
    half_status=$?
  done
  trap - INT TERM HUP
  half_seconds=$(($(date +%s) - half_started))
  echo "$half_seconds" > "$out/$half_name-seconds"
  echo "stage $n: $half_name exit $half_status in $half_seconds s, peak $(cat "$out/$half_name-kib" 2> /dev/null) KiB"
  if [ "$half_status" -ne 0 ]; then
    # timeout's status when the limit stopped CMD (124) or, after the
    # grace, killed it (137). A kill from elsewhere (Linux's OOM killer) is
    # 137 too; the seconds on the line above tell the two apart.
    case $half_status in
      124 | 137) echo "timed out after ${half_limit}s" >&2 ;;
    esac
    tail -30 "$out/$half_name-stderr" >&2
    exit 1
  fi
}

# stage N: the frontend on a fresh copy of compiler/src, its TTCs kept,
# then the pipeline on the module it wrote.
stage() {
  n=$1
  out=$self/stage$n
  # Stage 1's frontend is the one input of the chain the run does not
  # make: the build's.
  if [ "$n" -eq 1 ]; then
    front=$self_idris_llvm_front
    frontend_limit=0
    pipeline_limit=0
  else
    front=$self/stage$((n - 1))/idris-llvm-front
    frontend_limit=$((limit_factor * $(cat "$self/stage1/frontend-seconds")))
    pipeline_limit=$((limit_factor * $(cat "$self/stage1/pipeline-seconds")))
  fi
  echo "==> stage $n: ${front#"$root"/}, then ${self_idris_llvm#"$root"/}"
  # The fresh copy, or the run stops: cp -R into a directory that is still
  # there would copy into it, beside what an earlier stage left.
  rm -rf "$out" "$self/src" &&
    mkdir -p "$out" &&
    cp -R "$root/compiler/src" "$self/src" &&
    rm -rf "$self/src/build" &&
    cd "$self/src" || exit 1
  # The frontend as the driver runs it on a program: its prefix, a -p for
  # each package the program reads and its main file. The packages are
  # compiler/idris-llvm.ipkg's depends and the checker's own (its ipkg's
  # idris-linear and idris-array), since -p loads the one package it names,
  # as upstream's does, and only a package build reads an installed
  # package's ipkg for what that package depends on.
  half frontend "$frontend_limit" "$front" --prefix "$checkout_prefix" \
    -p idris-llvm-checker -p idris-linear -p idris-array -p idris-llvm-spec -p idris-hash \
    --timing "$out/frontend-timing" \
    -o "$out/idris-llvm-front.mlirbc" IdrisLLVM/Frontend/Driver.idr
  cp -R "$self/src/build" "$out/ttc" || exit 1
  half pipeline "$pipeline_limit" "$self_idris_llvm" --num-threads="$ncpu" -mlir-timing \
    "$out/idris-llvm-front.mlirbc" -o "$out/idris-llvm-front"
}

n=1
while [ "$n" -le "$last" ]; do
  stage "$n"
  n=$((n + 1))
done

if [ "$last" -ge 3 ]; then
  for artifact in idris-llvm-front idris-llvm-front.mlirbc; do
    cmp "$self/stage2/$artifact" "$self/stage3/$artifact" ||
      { echo "error: stage 2 and stage 3 differ in $artifact" >&2; exit 1; }
  done
  diff -rq "$self/stage2/ttc" "$self/stage3/ttc" ||
    { echo "error: stage 2 and stage 3 differ in ttc" >&2; exit 1; }
  echo "stage 2 = stage 3: self-hosting holds"
fi
