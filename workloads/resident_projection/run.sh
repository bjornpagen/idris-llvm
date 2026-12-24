#!/bin/bash
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Build the public client and consume one product on the Apple host.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
tc=$root/.toolchain
export PATH="$tc/idris2/bin:$tc/chez/bin:$tc/llvm/bin:$PATH"
if [[ ${1:-} == cpu && ( $# != 7 || ! ${7:-} =~ ^--workers=[1-9][0-9]*$ ) ||
      ${1:-} != cpu && $# != 6 ]]; then
  echo 'usage: run.sh cpu|metal-m2-max|metal-m5-ultra|sm_86|sm_100a|sm_120a static|dynamic OP M K N [--workers=N required for CPU]' >&2
  exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/array-kernel.XXXXXXXX")
echo "Artifacts in $work"
timeout=$(command -v gtimeout || command -v timeout)
api=$(basename "$("$timeout" 10 "$tc/idris2/bin/idris2" --libdir)")
export IDRIS2_PREFIX="$tc/idris2"
export IDRIS2_PACKAGE_PATH="${IDRIS_LLVM_DEVICE_PREFIX:-$root/build/hosted/devices/host}/$api:$tc/idris2/$api"
"$timeout" 180 "$tc/idris2/bin/idris2" --quiet --build-dir "$work/ttc" --output-dir "$work/bin" \
  --build "$here/resident_projection.ipkg"
cd "$work"
time "$timeout" 120 bin/resident_projection . "${@:1:6}"
runtime=${IDRIS_LLVM_RUNTIME_DIR:-$root/build/dev/runtime}
args=()
case "$1" in
  cpu)
    entry=$(plutil -extract operation.planName raw plan.json)
    "$tc/llvm/bin/opt" -passes='verify,default<O3>' kernel.ll -o kernel.bc
    "$tc/llvm/bin/llc" -O3 -filetype=obj kernel.bc -o kernel.o
    args=("-DARRAY_ENTRY=${entry}_dispatch" "-I$root/runtime" kernel.o
          "$runtime/libidris_rt.a" "$tc/sysroot/usr/lib/libgmp.a")
    ;;
  metal-m2-max|metal-m5-ultra)
    case "$3" in
      scaled|windows) args=(--output scaled=scaled.f32) ;;
      fanout) args=(--output out=out.f32 --output scaled=scaled.f32) ;;
      *) args=(--output out=out.f32) ;;
    esac
    exec "$timeout" 180 "$runtime/idris-ml-run" --array "$work/plan.json" --calls 41 "${args[@]}" ;;
  sm_86|sm_100a|sm_120a) echo "Source emitted only"; exit 0 ;;
  *) exit 2 ;;
esac
lib=$tc/llvm/lib
"$tc/llvm/bin/clang++" -isysroot "$(xcrun --sdk macosx --show-sdk-path)" \
  -mmacosx-version-min=15.0 -O3 -std=c++23 -fobjc-arc -Wall -Wextra -Werror \
  -fuse-ld=lld -nostdlib++ "$here/consume.mm" ${args[@]+"${args[@]}"} \
  "$lib/libc++.a" "$lib/libc++abi.a" -framework Foundation -o consume
shift 6
"$timeout" 180 ./consume 41 "$@"
