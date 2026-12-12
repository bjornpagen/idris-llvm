#!/bin/bash
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Build the public client and consume one product on the Apple host.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
tc=$root/.toolchain
export PATH="$tc/idris2/bin:$tc/chez/bin:$tc/llvm/bin:$PATH"
if [ "$#" -ne 6 ]; then
  echo 'usage: run.sh cpu|metal|sm_86|tpu static|dynamic OP M K N' >&2
  exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/array-kernel.XXXXXXXX")
echo "Artifacts in $work"
api=idris2-$(awk '$1 == "version" {print $3; exit}' "$tc/idris2/src/libs/prelude/prelude.ipkg")
export IDRIS2_PREFIX="$work/prefix"
export IDRIS2_DATA="$tc/idris2/$api/support"
export IDRIS2_LIBS="$tc/idris2/$api/lib"
export IDRIS2_PACKAGE_PATH="$IDRIS2_PREFIX/$api:$tc/idris2/$api"
mkdir -p "$IDRIS2_PREFIX" "$work/bin"
build_package() {
  echo "Building $2"
  (cd "$1" && "$tc/idris2/bin/idris2" --quiet --build-dir "$work/$2" --output-dir "$work/bin" "$3" "$2.ipkg") \
    >"$work/$2.log" 2>&1 || { tail -60 "$work/$2.log" >&2; return 1; }
}
time {
  build_package "$root/libs/idris-linear" idris-linear --install
  build_package "$root/libs/idris-array" idris-array --install
  build_package "$root/compiler/uop" idris-llvm-emit --install
  build_package "$root/compiler/uop" idris-llvm-device --install
  build_package "$root/libs/idris-array-device" idris-array-device --install
  build_package "$here" resident_projection --build
}
cd "$work"
time bin/resident_projection . "$@"
args=()
case "$1" in
  cpu)
    entry=$(plutil -extract operation.planName raw plan.json)
    "$tc/llvm/bin/opt" -passes='verify,default<O3>' kernel.ll -o kernel.bc
    "$tc/llvm/bin/llc" -O3 -filetype=obj kernel.bc -o kernel.o
    runtime=${IDRIS_LLVM_RUNTIME_DIR:-$root/build/dev/runtime}
    args=("-DARRAY_ENTRY=${entry}_dispatch" "-I$root/runtime/Shard" kernel.o
          "$runtime/libidris_rt_shard.a")
    ;;
  metal) ;;
  sm_86|tpu) echo "Source emitted only"; exit 0 ;;
esac
lib=$tc/llvm/lib
"$tc/llvm/bin/clang++" -isysroot "$(xcrun --sdk macosx --show-sdk-path)" \
  -mmacosx-version-min=15.0 -O3 -std=c++23 -fobjc-arc -Wall -Wextra -Werror \
  -fuse-ld=lld -nostdlib++ "$here/consume.mm" ${args[@]+"${args[@]}"} \
  "$lib/libc++.a" "$lib/libc++abi.a" -framework Metal -framework Foundation -o consume
./consume 41
