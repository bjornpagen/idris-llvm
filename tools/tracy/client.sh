#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# TRACY_SOURCE selects a local upstream checkout. TRACY_DEPS optionally
# selects populated CPM dependencies for an entirely offline build.
set -eu
fail() { echo "tracy: $*" >&2; exit 1; }
[ "$#" -eq 1 ] || fail "usage: $0 OUTPUT_DIRECTORY"
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd -P)
. "$root/tools/toolchain.sh"
pin=06242a5a22f17a9aee2d05f7828a23473313a884
repo=${TRACY_SOURCE:-$HOME/Documents/tracy}
repo=$(CDPATH= cd "$repo" 2>/dev/null && pwd -P) ||
  fail "set TRACY_SOURCE to a local Tracy git checkout at $pin"
actual=$(git -C "$repo" rev-parse --verify HEAD 2>/dev/null) ||
  fail "expected a Tracy git checkout at $repo"
[ "$actual" = "$pin" ] || fail "expected Tracy $pin in $repo, found $actual"
"$root/tools/verify-pins.sh" llvm cmake ninja
triple=$(stamp_field "$llvm_prefix" triple)
case "$triple" in
  arm64-apple-macosx14*) ;;
  *) fail "the native Tracy client requires arm64 macOS 14, got $triple" ;;
esac

if [ -n "${TRACY_DEPS:-}" ]; then
  TRACY_DEPS=$(CDPATH= cd "$TRACY_DEPS" && pwd -P)
fi
mkdir -p "$1"
out=$(CDPATH= cd "$1" && pwd -P)
mkdir "$out/src"
cd "$out"
# Archive the commit so local edits cannot affect the client or the reader ABI.
git -C "$repo" archive -o "$out/tracy.tar" "$pin"
tar -xf tracy.tar -C src
rm tracy.tar
# Resolve the same declaration coordinates for zones and for native stacks.
patch -s -F 0 -d src -p1 < "$root/upstream/182-tracy-sources/tracy.patch"

# Keep Apple's backtrace() walker, then select the dladdr decoder for Mach-O
# symbols. The standard Apple decoder needs line tables, and the alternative
# unwind walker in this revision counts two extra frames.
cat > stack.h <<'EOF'
#include "client/TracyCallstack.h"
#undef TRACY_USE_LIBBACKTRACE
#include "client/TracyCallstack.hpp"
#undef TRACY_HAS_CALLSTACK
#define TRACY_HAS_CALLSTACK 5
EOF
"$llvm_bin/clang++" --target="$triple" -std=c++20 -O2 -fno-omit-frame-pointer \
  -fno-optimize-sibling-calls -fvisibility=hidden -nostdinc++ -isystem "$llvm_prefix/include/c++/v1" \
  -DTRACY_ENABLE -DTRACY_DELAYED_INIT -DTRACY_MANUAL_LIFETIME \
  -DTRACY_ONLY_LOCALHOST -DTRACY_NO_BROADCAST -DTRACY_NO_SOURCE_TRANSFER \
  -DTRACY_NO_FRAME_IMAGE -DTRACY_NO_CRASH_HANDLER -Isrc/public -include stack.h -include "$root/tools/tracy/Code.h" \
  -c src/public/TracyClient.cpp -o TracyClient.o
"$llvm_bin/llvm-ar" rcsD libtracyclient.a TracyClient.o

# A single server ABI, including statistics, serves capture, inspection and
# the Python bindings. Keep the build directory for consumers of the archives.
printf 'namespace tracy { inline constexpr auto GitRef = "%s"; }\n' "$pin" > GitRef.hpp
cat > CMakeLists.txt <<'EOF'
cmake_minimum_required(VERSION 3.16)
project(NativeTrace LANGUAGES C CXX)
set(CMAKE_CXX_STANDARD 20)
include(src/cmake/config.cmake)
include(src/cmake/vendor.cmake)
include(src/cmake/server.cmake)
include(src/cmake/util.cmake)
# PPQSort uses atomic_ref without including its header.
target_compile_options(TracyServer PUBLIC -include atomic)
add_executable(tracy-capture src/capture/src/capture.cpp)
target_include_directories(tracy-capture PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}")
target_link_libraries(tracy-capture PRIVATE TracyUtil TracyGetOpt)
add_executable(tracy-check "${CHECK_SOURCE}")
target_link_libraries(tracy-check PRIVATE TracyServer)
EOF
set -- -S . -B build-capture -G Ninja "-DCMAKE_MAKE_PROGRAM=$toolchain/ninja/bin/ninja" \
  "-DCMAKE_C_COMPILER=$llvm_bin/clang" "-DCMAKE_CXX_COMPILER=$llvm_bin/clang++" \
  "-DCMAKE_CXX_FLAGS=-nostdinc++ -isystem '$llvm_prefix/include/c++/v1'" \
  "-DCMAKE_EXE_LINKER_FLAGS=-fuse-ld=mold -nostdlib++" \
  "-DCMAKE_CXX_STANDARD_LIBRARIES='$llvm_prefix/lib/libc++.a'" \
  "-DCHECK_SOURCE=$root/tools/tracy/check.cpp" \
  -DCMAKE_OSX_DEPLOYMENT_TARGET=14.0 -DCMAKE_OSX_ARCHITECTURES=arm64 \
  -DCMAKE_BUILD_TYPE=Release -DCMAKE_POLICY_VERSION_MINIMUM=3.5 \
  -DNO_CCACHE=ON -DNO_ISA_EXTENSIONS=ON -DNO_LTO=ON
# An offline build can reuse Tracy's already patched vendor directories.
if [ -n "${TRACY_DEPS:-}" ]; then
  for dep in capstone zstd json PPQSort PackageProject.cmake; do
    [ -d "$TRACY_DEPS/$dep" ] || fail "missing Tracy dependency $TRACY_DEPS/$dep"
    key=$(printf %s "$dep" | tr '[:lower:]' '[:upper:]')
    set -- "$@" "-DFETCHCONTENT_SOURCE_DIR_$key=$TRACY_DEPS/$dep"
  done
  set -- "$@" -DFETCHCONTENT_FULLY_DISCONNECTED=ON
fi
"$cmake" "$@"
"$cmake" --build build-capture --target tracy-capture tracy-check --parallel "${CMAKE_BUILD_PARALLEL_LEVEL:-1}"
cp build-capture/tracy-capture build-capture/tracy-check .
