#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Build a separate trace runtime from one published native runtime.
set -eu
[ "$#" -eq 4 ] || { echo "usage: $0 RUNTIME NEW_DIRECTORY CALLBACKS CLIENT" >&2; exit 2; }
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd -P)
. "$root/tools/toolchain.sh"
triple=$(stamp_field "$llvm_prefix" triple)
page=$(stamp_field "$llvm_prefix" page_size)
case "$triple" in
  arm64-apple-macosx*) ;;
  *) echo "Tracy allocation tracing requires arm64 macOS" >&2; exit 1 ;;
esac
[ "$page" = "$(cat "$1/page-size")" ] || { echo "runtime page size mismatch" >&2; exit 1; }

dest=$2
mkdir "$dest"
for input in $runtime_inputs; do
  mkdir -p "$(dirname "$dest/$input")"
  cp "$1/$input" "$dest/$input"
done
(cd "$dest" && sha256 -c --quiet runtime-manifest.sha256)
sn=$snmalloc_source
obj=$dest/Allocator.cc.o
# Keep snmalloc's ABI, checks and size classes identical to the native runtime.
"$llvm_prefix/bin/clang++" --target="$triple" -std=c++26 \
  -fno-exceptions -fno-rtti -fno-threadsafe-statics -O3 -mcpu=apple-m1+nossbs \
  -fembed-bitcode=all -fstack-clash-protection -fno-strict-aliasing -ffp-contract=off -UNDEBUG \
  -ffile-prefix-map="$root/tools"=tools -ffile-prefix-map="$sn"=snmalloc \
  -Wall -Wextra -Wpedantic -Werror -Wconversion -Wsign-conversion \
  -Wshadow -Wcast-align -Wnull-dereference -Wformat=2 \
  -DIDRIS_RT_PAGE_SIZE="$page" -DSNMALLOC_PAGESIZE="$page" \
  -DSNMALLOC_MIN_ALLOC_STEP_SIZE=8 -DSNMALLOC_USE_SELF_VENDORED_STL \
  -DSNMALLOC_CHECK_CLIENT_MITIGATIONS=pal_enforce_access \
  -DSNMALLOC_USE_WAIT_ON_ADDRESS=1 -DSNMALLOC_PLATFORM_HAS_GETENTROPY \
  -DSNMALLOC_PTHREAD_ATFORK_WORKS -isystem "$sn/src" -c "$root/tools/tracy/Allocator.cc" -o "$obj"

# The pinned static libc++ already contains libc++abi. Flatten all archives
# so the linker can extract just the members reachable from the trace hooks.
"$llvm_prefix/bin/llvm-ar" qcLsD "$dest/libidris_trace.a" "$obj" "$3" "$4" "$llvm_prefix/lib/libc++.a"
rm "$obj"
(cd "$dest" && sha256 libidris_trace.a >> runtime-manifest.sha256)
