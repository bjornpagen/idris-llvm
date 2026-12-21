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
  echo 'usage: run.sh cpu|metal|sm_86|tpu static|dynamic OP M K N [--workers=N required for CPU]' >&2
  exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/array-kernel.XXXXXXXX")
echo "Artifacts in $work"
api=$(basename "$("$tc/idris2/bin/idris2" --libdir)")
export IDRIS2_PREFIX="$tc/idris2"
devices=$(cd "$root/build/hosted/devices" && pwd -P)
export IDRIS2_PACKAGE_PATH="$devices/host/$api:$tc/idris2/$api"
"$tc/idris2/bin/idris2" --quiet --build-dir "$work/ttc" --output-dir "$work/bin" \
  --build "$here/resident_projection.ipkg"
cd "$work"
time bin/resident_projection . "${@:1:6}"
args=()
case "$1" in
  cpu)
    entry=$(plutil -extract operation.planName raw plan.json)
    "$tc/llvm/bin/opt" -passes='verify,default<O3>' kernel.ll -o kernel.bc
    "$tc/llvm/bin/llc" -O3 -filetype=obj kernel.bc -o kernel.o
    runtime=${IDRIS_LLVM_RUNTIME_DIR:-$root/build/dev/runtime}
    args=("-DARRAY_ENTRY=${entry}_dispatch" "-I$root/runtime" kernel.o
          "$runtime/libidris_rt.a" "$tc/sysroot/usr/lib/libgmp.a")
    ;;
  metal) ;;
  sm_86|tpu) echo "Source emitted only"; exit 0 ;;
esac
lib=$tc/llvm/lib
"$tc/llvm/bin/clang++" -isysroot "$(xcrun --sdk macosx --show-sdk-path)" \
  -mmacosx-version-min=15.0 -O3 -std=c++23 -fobjc-arc -Wall -Wextra -Werror \
  -fuse-ld=lld -nostdlib++ "$here/consume.mm" ${args[@]+"${args[@]}"} \
  "$lib/libc++.a" "$lib/libc++abi.a" -framework Metal -framework Foundation -o consume
shift 6
./consume 41 "$@"
