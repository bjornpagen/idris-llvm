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
# frontend, which compiles compiler/front/src to a module, and then idris-llvm,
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
# Each stage compiles the same snapshot of the frontend sources and packages.
# The frontend puts its TTCs beside the output module in a fresh directory
# for each stage. Stage N keeps, in build/self/stageN/:
#   idris-llvm-front.uirm
#                        the frontend's canonical 45-op UIRM binary module
#   frontend-stdout, frontend-stderr
#   frontend-kib         the frontend's peak memory, in KiB, as peak_memory
#                        (tools/host.sh) reads it: on macOS its physical
#                        footprint, on Linux its resident set
#   frontend-seconds     its wall time, from which later stages' limits are set
#   ttc/                 a copy of idris-llvm-front.uirm.idris-build
#   pipeline-stdout, pipeline-stderr
#                        pure-Idris idris-llvm's LLVM 24 + LTO + lld output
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

# half NAME LIMIT CMD...: CMD, half NAME of stage $n, under its own
# timeout and peak_memory: stopped after LIMIT seconds and killed 10 s
# later if it has not ended. peak_memory runs inside the timeout, so that CMD itself is the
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

# Compile the snapshot with the preceding frontend, then link its output.
stage() {
  n=$1
  out=$self/stage$n
  rm -rf "$out" && mkdir -p "$out" || exit 1
  if [ "$n" -eq 1 ]; then
    # Copy once so edits during a long build cannot change later stages.
    rm -rf "$self/src" "$self/prefix" &&
      cp -R "$root/compiler/front/src" "$self/src" &&
      cp -RL "$checkout_prefix" "$self/prefix" &&
      rm -rf "$self/src/build" || exit 1
    front=$self_idris_llvm_front
    frontend_limit=0
    pipeline_limit=0
  else
    front=$self/stage$((n - 1))/idris-llvm-front
    frontend_limit=$((limit_factor * $(cat "$self/stage1/frontend-seconds")))
    pipeline_limit=$((limit_factor * $(cat "$self/stage1/pipeline-seconds")))
  fi
  echo "==> stage $n: ${front#"$root"/}, then ${self_idris_llvm#"$root"/}"
  cd "$self/src" || exit 1
  half frontend "$frontend_limit" "$front" --source-dir "$self/src" --prefix "$self/prefix" \
    -p idris-llvm-checker -p idris-llvm-pipeline -p idris-linear -p idris-array \
    -o "$out/idris-llvm-front.uirm" Front/Main.idr
  cp -R "$out/idris-llvm-front.uirm.idris-build" "$out/ttc" || exit 1
  half pipeline "$pipeline_limit" "$self_idris_llvm" --stats \
    "$out/idris-llvm-front.uirm" -o "$out/idris-llvm-front"
}

n=1
while [ "$n" -le "$last" ]; do
  stage "$n"
  n=$((n + 1))
done

if [ "$last" -ge 3 ]; then
  for artifact in idris-llvm-front idris-llvm-front.uirm; do
    cmp "$self/stage2/$artifact" "$self/stage3/$artifact" ||
      { echo "error: stage 2 and stage 3 differ in $artifact" >&2; exit 1; }
  done
  diff -rq "$self/stage2/ttc" "$self/stage3/ttc" ||
    { echo "error: stage 2 and stage 3 differ in ttc" >&2; exit 1; }
  echo "stage 2 = stage 3: self-hosting holds"
fi
