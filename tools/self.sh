#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# tools/self.sh [1|2|3] with the hosted compiler and packages installed.
# Only a complete fixed point becomes visible to clients. Interrupted runs
# keep their own diagnostics and canonical requests.
set -efu
unset CDPATH
root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/tools/toolchain.sh"
: "${timeout_cmd:?$timeout_missing}"
: "${mv_tool:?need coreutils mv}"
last=${1-3}
case "$#:$last" in 0:3|1:[123]) ;; *) echo "usage: tools/self.sh [1|2|3]" >&2; exit 2 ;; esac

mkdir -p "$root/build/self"
run=$(mktemp -d "$root/build/self/run.XXXXXXXX")
echo "==> $run"
mkdir "$run/src" "$run/stage0" "$run/client"
ln -s "$toolchain" "$run/.toolchain"
runtime=${IDRIS_LLVM_RUNTIME_DIR:-$dev_prefix/runtime}
export IDRIS_LLVM_ROOT="$run" IDRIS_LLVM_RUNTIME_DIR="$run/build/dev/runtime"
mkdir -p "$IDRIS_LLVM_RUNTIME_DIR/wasm64-unknown-unknown"
export IDRIS2_PREFIX="$run/prefix" PATH="$chez_prefix/bin:$llvm_bin:$PATH"
unset IDRIS2_PACKAGE_PATH

snapshot() {
  cp -RL "$checkout_prefix" "$run/prefix"
  cp "$root/toolchain.lock.json" "$run/client/"
  cp -R "$root/tools/idris" "$run/src/dev"
  mkdir "$run/src/dev/Core"
  cp "$root/compiler/checker/src/Core/ParallelCheck.idr" "$run/src/dev/Core/"
  "$root/tools/verify-pins.sh" lock llvm revision > "$run/client/expected"
  test -s "$run/client/expected"
  cp "$root/tools/host.sh" "$run/"
  for input in $runtime_inputs; do
    cp "$runtime/$input" "$IDRIS_LLVM_RUNTIME_DIR/$input"
  done
  cp -RL "$idris_llvm" "${idris_llvm}_app" "$run/stage0/"
  # A native deployment left in the seed directory must never bootstrap itself.
  [ "$(head -c 2 "$run/stage0/idris-llvm")" = '#!' ] &&
    [ -s "$run/stage0/idris-llvm_app/idris-llvm.so" ] ||
    { echo "expected pinned Chez seed at $idris_llvm" >&2; exit 1; }
  # The package reader needs the original stock prefix, before stage 1.
  IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_TIMEOUT="$timeout_cmd" \
    "$timeout_cmd" 300 "${IDRIS_LLVM_TOOL:-$root/dev}" self-plan "$run"
  compiler_plan "$run" || { echo "invalid compiler plan" >&2; exit 1; }
}

# Measure the process inside timeout, and forward signals to its group.
phase() {
  label=$1
  shift
  log=$out/$label
  started=$(date +%s)
  "$timeout_cmd" -k 10 3600 sh -c '. "$0"; peak_memory "$@"' \
    "$run/host.sh" "$log-kib" "$@" > "$log-stdout" 2> "$log-stderr" &
  child=$!
  trap 'kill -TERM "$child" 2>/dev/null || :; wait "$child" || :; exit 1' HUP INT TERM
  status=0
  wait "$child" || status=$?
  trap - HUP INT TERM
  seconds=$(($(date +%s) - started))
  echo "$seconds" > "$log-seconds"
  echo "${out##*/} $label exited $status in ${seconds}s, $memory_metric $(cat "$log-kib") KiB"
  if [ "$status" -ne 0 ]; then
    tail -30 "$log-stderr" >&2
    exit "$status"
  fi
}

compile() {
  name=$1
  main=$2
  shift 2
  phase "$name" "$prev/idris-llvm" --stats --source-dir "$PWD" --prefix "$run/prefix" \
    "$@" --save-request="$out/$name.uirm" "$PWD/$main" -o "$out/$name"
}

stage() {
  prev=$run/stage$(($1 - 1))
  out=$run/stage$1
  mkdir "$out"
  # ThinLTO may reuse work within a link, never across different stages.
  export TMPDIR=$out
  cd "$run/src/$compiler"
  # The manifest supplies only -p and package names.
  compile "$compiler" "$compiler_main" $compiler_packages
}

compare() {
  a=$run/stage2/$compiler
  b=$run/stage3/$compiler
  cmp "$a" "$b"
  cmp "$a.uirm" "$b.uirm"
  [ -s "$a.uirm" ] && [ -n "$(find "$a.idris-build" -name '*.ttc' -print -quit)" ] ||
    { echo "empty UIRM or TTC tree for $compiler" >&2; exit 1; }
  diff -rq "$a.idris-build" "$b.idris-build"
}

client() (
  out=$run/client
  export TMPDIR=$out
  cd "$run/src/dev"
  compile revision Self.idr -p idris-json --total
  compile dev Main.idr -p idris-json
  cd "$out"
  phase run "$out/revision" "$(cat toolchain.lock.json)" "$(cat expected)"
  cmp expected run-stdout
  # The tool works in a checkout, using the runtime from its publication.
  cd "$root"
  export IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_TOOL="$out/dev"
  export IDRIS_LLVM_TIMEOUT="$timeout_cmd" IDRIS_LLVM_SHA256="$sha256_tool" IDRIS_LLVM_NCPU="$ncpu"
  phase dev-help "$IDRIS_LLVM_TOOL" --help
  phase dev-archive "$IDRIS_LLVM_TOOL" archive-check wrapper "$IDRIS_LLVM_RUNTIME_DIR/libidris_rt.a"
)

# Publish the compiler, package tree and runtime together.
publish() {
  ln -s "${run##*/}/stage3" "$run/native"
  "$mv_tool" -Tf "$run/native" "$root/build/self/native"
}

cd "$root"
compiler_identity "$runtime" > "$run/identity"
test -s "$run/identity"
snapshot
n=1
while [ "$n" -le "$last" ]; do
  stage "$n"
  n=$((n + 1))
done
[ "$last" -eq 3 ] || exit 0
compare
prev=$run/stage3
client
cd "$root"
compiler_identity "$runtime" > "$run/finished"
cmp "$run/identity" "$run/finished" ||
  { echo "compiler inputs changed during self-hosting" >&2; exit 1; }
publish
echo "stage 2 = stage 3 for the compiler, request and TTCs, native clients succeeded"
