#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Install into a fresh application SDK. The compiler and device releases stay immutable.
set -eu
unset CDPATH IDRIS2_PREFIX IDRIS2_PACKAGE_PATH IDRIS2_PATH IDRIS2_LIBS IDRIS2_DATA DESTDIR
root=$(cd "$(dirname "$0")/.." && pwd -P)
[ "$#" = 3 ] || { echo 'usage: install-ml.sh HOSTED DEVICES NEW_SDK' >&2; exit 2; }
driver=$(cd "$1" && pwd -P)
devices=$(cd "$2" && pwd -P)
mkdir "$3"
sdk=$(cd "$3" && pwd -P)
export IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_RUNTIME_DIR="$driver/runtime"
export PATH="$root/.toolchain/llvm/bin:$root/.toolchain/idris2/bin:$root/.toolchain/chez/bin:$PATH"
timeout=$(command -v gtimeout || command -v timeout)
export CHEZ="$root/.toolchain/chez/bin/scheme"
api=$(basename "$(idris2 --libdir)")
ln -s "$driver/exec" "$sdk/exec"
ln -s "$driver/runtime" "$sdk/runtime"
cp -R "$(cd "$driver/prefix" && pwd -P)" "$(cd "$devices/host" && pwd -P)" "$sdk/"
cp "$root/build/dev/runtime/idris-ml-run" "$sdk/"
for p in idris-ml idris-ml-cpu idris-ml-metal; do
  src="$sdk/input/$p"
  mkdir -p "$src"
  cp -R "$root/libs/$p/ML" "$root/libs/$p/$p.ipkg" "$src/"
  cd "$src"
  if [ "$p" != idris-ml-metal ]; then
    "$timeout" -k 10 480 "$driver/exec/idris-llvm" --prefix "$sdk/prefix" --install-pkg "$src/$p.ipkg"
  fi
  if [ "$p" != idris-ml-cpu ]; then
    IDRIS2_PREFIX="$sdk/host" IDRIS2_PACKAGE_PATH="$sdk/host/$api:$root/.toolchain/idris2/$api" \
      "$timeout" -k 10 240 idris2 -Xcheck-hashes --build-dir "$sdk/objects/$p" --install "$p.ipkg"
  fi
done
