#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
set -eu
[ "$#" -eq 2 ] || { echo "usage: $0 RUNTIME NEW_DIRECTORY" >&2; exit 2; }
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd -P)
out=${IDRIS_LLVM_TRACY_DIR:-"$root/build/tracy-0.15.1"}
. "$root/tools/toolchain.sh"
triple=$(stamp_field "$llvm_prefix" triple)
"$llvm_bin/clang++" --target="$triple" -std=c++20 -O2 -fno-omit-frame-pointer \
  -fno-optimize-sibling-calls -nostdinc++ -isystem "$llvm_prefix/include/c++/v1" \
  -Wall -Wextra -Werror -fno-exceptions -fno-rtti \
  -DTRACY_ENABLE -DTRACY_DELAYED_INIT -DTRACY_MANUAL_LIFETIME \
  -I"$out/src/public" -c "$root/tools/tracy/Profile.cc" -o "$out/Profile.o"
"$root/tools/tracy/allocator.sh" "$1" "$2" "$out/Profile.o" "$out/libtracyclient.a"
"$root/tools/tracy/cells.sh" "$2"
