#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
set -eu
fail() { echo "tracy: $*" >&2; exit 1; }
[ "$#" -eq 1 ] || fail "usage: $0 OUTPUT_DIRECTORY"
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd -P)
. "$root/tools/toolchain.sh"
[ -s "$1/build-capture/libTracyServer.a" ] || fail "run tools/tracy/client.sh $1 first"
out=$(CDPATH= cd "$1" && pwd -P)
build=$out/build-capture
mcp=$out/mcp
"$root/tools/verify-pins.sh" llvm

# Use the same local Python for the extension headers and the stdio server.
command -v uv >/dev/null || fail "uv is required to install Tracy's Python bindings"
export UV_CACHE_DIR="$mcp/cache" UV_PYTHON_INSTALL_DIR="$mcp/python"
mkdir -p "$mcp" "$out/captures"
uv venv --no-config --no-project --python 3.15.2 --allow-existing "$mcp/.venv"
py=$mcp/.venv/bin/python
uv pip install --no-config --python "$py" mcp==2.4.1 pybind11==3.1.0

# Use the server's own headers, including for offline CPM builds.
vendor() { sed -n "s/^CPM_PACKAGE_${1}_SOURCE_DIR:INTERNAL=//p" "$build/CMakeCache.txt"; }
zstd=$(vendor zstd)
sort=$(vendor PPQSort)
capstone=$(vendor capstone)
[ -s "$zstd/lib/zstd.h" ] && [ -s "$sort/include/ppqsort.h" ] && [ -s "$capstone/include/capstone/capstone.h" ] ||
  fail "cannot find the capture build's zstd, PPQSort and Capstone headers"
stage=$(mktemp -d "$mcp/bindings.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
bindings=$out/src/python/bindings
patch -s -F 0 -o "$stage/ServerModule.cpp" "$bindings/ServerModule.cpp" \
  < "$root/upstream/180-tracy-thread-id/tracy.patch"
"$llvm_bin/clang++" --target="$(stamp_field "$llvm_prefix" triple)" \
  -O2 -std=c++20 -fvisibility=hidden -nostdinc++ -isystem "$llvm_prefix/include/c++/v1" \
  -I"$("$py" -I -c 'import sysconfig; print(sysconfig.get_path("include"))')" \
  -I"$("$py" -I -c 'import pybind11; print(pybind11.get_include())')" \
  -I"$bindings" -I"$zstd/lib" -I"$sort/include" -I"$capstone/include" -include atomic \
  -bundle -Wl,-undefined,dynamic_lookup -fuse-ld=mold -nostdlib++ \
  "$stage/ServerModule.cpp" "$build/libTracyServer.a" \
  "$build/_deps/capstone-build/libcapstone.a" "$build/_deps/zstd-build/lib/libzstd.a" \
  "$llvm_prefix/lib/libc++.a" -o "$stage/TracyServerBindings.so"
"$py" -IB -c 'import sys; sys.path[:0] = sys.argv[1:]; import TracyServerBindings, tracy_mcp' \
  "$stage" "$out/src/extra/mcp"
mv "$stage/TracyServerBindings.so" "$mcp/"
