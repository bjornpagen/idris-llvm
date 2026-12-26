#!/bin/bash
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Build the public client and consume one product on the Apple host.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
tc=$root/.toolchain
export PATH="$tc/idris2/bin:$tc/chez/bin:$tc/llvm/bin:$PATH"
projection_usage() {
  echo 'usage: run.sh TARGET static|dynamic OP M K N [--workers=N required for CPU]' >&2
  exit 2
}
[[ $# == 6 || $# == 7 ]] || projection_usage
work=$(mktemp -d "${TMPDIR:-/tmp}/array-kernel.XXXXXXXX")
echo "Artifacts in $work"
timeout=$(command -v gtimeout || command -v timeout)
api=$(basename "$("$timeout" 10 "$tc/idris2/bin/idris2" --libdir)")
export IDRIS2_PREFIX="$tc/idris2"
export IDRIS2_PACKAGE_PATH="${IDRIS2_PACKAGE_PATH:+$IDRIS2_PACKAGE_PATH:}$tc/idris2/$api:${IDRIS_LLVM_DEVICE_PREFIX:-$root/build/hosted/devices/host}/$api"
export IDRIS_LLVM_RUNTIME_DIR=${IDRIS_LLVM_RUNTIME_DIR:-$root/build/dev/runtime}
runtime=$IDRIS_LLVM_RUNTIME_DIR
"$timeout" 180 "$tc/idris2/bin/idris2" --quiet --build-dir "$work/ttc" --output-dir "$work/bin" \
  --build "$here/resident_projection.ipkg"
"$timeout" 90 sh "$root/tools/chez-support.sh" "$work/bin/resident_projection_app"
cd "$work"
backend=$("$timeout" 30 bin/resident_projection --route "$1")
if [[ $backend == cpu ]]; then
  [[ $# == 7 && ${7:-} =~ ^--workers=[1-9][0-9]*$ ]] || projection_usage
else
  [[ $# == 6 && ( $backend == metal || $backend == ptx ) ]] || projection_usage
  receipt=${IDRIS_LLVM_GPU_BUILD_RECEIPT:?supply the trusted compiler build receipt}
  [[ $receipt == /* && -f $receipt && -s $receipt ]] || { echo "expected nonempty absolute receipt" >&2; exit 2; }
fi
time "$timeout" 120 bin/resident_projection . "${@:1:6}" >producer.stdout
if [[ $backend != cpu ]]; then
  read -r tag key <producer.stdout
  [[ $tag == GPUP && $key =~ ^[0-9a-f]{64}$ && -s plan.gpup && ! -e plan.json ]]
  printf 'GPUP %s\n' "$key" | cmp -s - producer.stdout
  cat producer.stdout
  if [[ $backend == ptx ]]; then echo "PTX plan emitted only"; exit 0; fi
  case "$3" in
    scaled|windows) args=(--output scaled=scaled.f32) ;;
    fanout) args=(--output out=out.f32 --output scaled=scaled.f32) ;;
    *) args=(--output out=out.f32) ;;
  esac
  exec "$timeout" 180 "$runtime/idris-ml-run" --plan plan.gpup --expect-plan "$key" --calls 41 "${args[@]}"
fi
cat producer.stdout
entry=$(plutil -extract operation.planName raw plan.json)
"$timeout" 60 "$tc/llvm/bin/opt" -passes='verify,default<O3>' kernel.ll -o kernel.bc
"$timeout" 60 "$tc/llvm/bin/llc" -O3 -filetype=obj kernel.bc -o kernel.o
lib=$tc/llvm/lib
"$timeout" 90 "$tc/llvm/bin/clang++" -isysroot "$(xcrun --sdk macosx --show-sdk-path)" \
  -mmacosx-version-min=15.0 -O3 -std=c++23 -fobjc-arc -Wall -Wextra -Werror \
  -fuse-ld=lld -nostdlib++ "$here/consume.mm" "-DARRAY_ENTRY=${entry}_dispatch" "-I$root/runtime" \
  kernel.o "$runtime/libidris_rt.a" "$tc/sysroot/usr/lib/libgmp.a" \
  "$lib/libc++.a" "$lib/libc++abi.a" -framework Foundation -o consume
shift 6
"$timeout" 180 ./consume 41 "$@"
