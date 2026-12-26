#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# A GPUP reader distinguishes bad plan bytes (1) from a missing expectation (2).
set -eu
unset CDPATH IDRIS2_PREFIX IDRIS2_PACKAGE_PATH IDRIS2_PATH IDRIS2_LIBS IDRIS2_DATA DESTDIR IDRIS_LLVM_TOOLCHAIN
root=$(cd "$(dirname "$0")/.." && pwd -P)
[ "$#" = 3 ] || { echo 'usage: install-ml.sh HOSTED DEVICES NEW_SDK' >&2; exit 2; }
IDRIS_LLVM_HOSTED=${1:?} runner=${IDRIS_LLVM_RUNTIME_DIR:-$root/build/dev/runtime}/idris-ml-run
. "$root/tools/toolchain.sh"
devices=$(cd "$2" && pwd -P)
export PATH="$llvm_bin:$idris_prefix/bin:$chez_prefix/bin:$PATH" CHEZ="$chez_prefix/bin/scheme"
api=$("${timeout_cmd:?$timeout_missing}" 10 "$idris2" --libdir)
export IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_RUNTIME_DIR="$IDRIS_LLVM_HOSTED/runtime"
if [ ! -x "$idris_llvm" ] || [ ! -d "$checkout_prefix" ] || ! test -s "$devices/host/${api##*/}"/idris-array-device-*/*/Array/Device/GpuPlan.ttc ||
   ! cmp "${runner%/*}/libidris_rt.a" "$IDRIS_LLVM_RUNTIME_DIR/libidris_rt.a" ||
   "$timeout_cmd" 10 "$runner" --plan /dev/null --expect-plan "$(printf %064d 0)" 2>/dev/null || [ "$?" -ne 1 ] ||
   "$timeout_cmd" 10 "$runner" --plan /dev/null 2>/dev/null || [ "$?" -ne 2 ]; then
  echo "Expected matching hosted compiler, device packages and GPUP runner ($runner)" >&2
  exit 1
fi
sdk=$(mkdir "$3" && cd "$3" && pwd -P)
ln -s "$IDRIS_LLVM_HOSTED/exec" "$IDRIS_LLVM_RUNTIME_DIR" "$sdk/"
cp -RH "$checkout_prefix" "$devices/host" "$runner" "$sdk/"
cmp "$runner" "$sdk/idris-ml-run"
for p in idris-ml idris-ml-cpu idris-ml-metal; do
  mkdir -p "$sdk/input/$p"
  cd "$sdk/input/$p"
  cp -R "$root/libs/$p/ML" "$root/libs/$p/$p.ipkg" .
  [ "$p" = idris-ml-metal ] || "$timeout_cmd" -k 10 480 "$idris_llvm" --prefix "$sdk/prefix" --install-pkg "$PWD/$p.ipkg"
  [ "$p" = idris-ml-cpu ] || IDRIS2_PREFIX="$sdk/host" IDRIS2_PACKAGE_PATH="$sdk/host/${api##*/}:$api" \
    "$timeout_cmd" -k 10 240 "$idris2" -Xcheck-hashes --build-dir "$sdk/objects/$p" --install "$p.ipkg"
done
