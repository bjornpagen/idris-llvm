#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
set -euo pipefail

mold=$1 llvm=$2 prefix=$3 work=$4
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work"
src=$(mktemp -d "$work/mold.XXXXXXXX")
trap 'rm -rf "$src"' EXIT
# Compile just the host linker from the pinned workspace and its own lockfile.
git -C "$mold" archive HEAD | tar -x -C "$src"
patch -s -d "$src" -p1 < "$here/../../upstream/181-mold-static/mold.patch"
export MOLD_GIT_HASH=$(git -C "$mold" rev-parse HEAD)
export GIT_CEILING_DIRECTORIES="$work"
export CC="$prefix/bin/clang" CXX="$prefix/bin/clang++" AR="$prefix/bin/llvm-ar"
export CARGO_TARGET_DIR="$work/target"
# Bootstrap a linker with the host linker before selecting it in clang.
unset CARGO_ENCODED_RUSTFLAGS
export RUSTFLAGS="-C linker=$CC -C link-arg=--ld-path=/usr/bin/ld"
config="$prefix/bin/llvm-config"
lib="$prefix/lib"
args=()
case $(uname -s) in
  Darwin)
    format=macho
    source="$llvm/llvm/tools/lto/lto.cpp"
    extra=(-Wl,-dead_strip_dylibs)
    ;;
  Linux)
    format=elf
    # The ELF build script also links C directly through clang.
    export CFLAGS="--start-no-unused-arguments --ld-path=/usr/bin/ld --end-no-unused-arguments"
    lib="$lib/$("$config" --host-target)"
    # Compile LLVM against the transfer vector in mold itself. The removed
    # private config include supplies types to the external plugin header.
    source="$src/lto.cpp"
    sed -e '/^#include "llvm\/Config\/config.h"/d' -e 's|<plugin-api.h>|"elf.h"|' \
        "$llvm/llvm/tools/gold/gold-plugin.cpp" > "$source"
    # Resolve the unwinder before Rust's standard library requests libgcc_s.
    # The final LLVM and libc++ objects follow rustc's implicit libraries.
    args=(-L "native=$lib" -l static:+whole-archive=unwind)
    extra=("$("$CC" --rtlib=compiler-rt --print-libgcc-file-name)" -lm -ldl -lpthread)
    ;;
esac
cp "$here/main.rs" "$src/$format/idris-mold.rs"
printf '\n[[bin]]\nname = "idris-mold"\npath = "idris-mold.rs"\n' >> "$src/$format/Cargo.toml"
"$CXX" $("$config" --cxxflags) -I"$here" -DLLVM_C_EXPORTS -O2 -c "$source" -o "$work/lto.o"
ir="$llvm/llvm/lib/IR"
patch -s -F 0 -o "$work/LLVMContext.cpp" "$ir/LLVMContext.cpp" < "$here/../../upstream/181-mold-static/mold-llvm.patch"
"$CXX" $("$config" --cxxflags) -I"$ir" -O2 -c "$work/LLVMContext.cpp" -o "$work/LLVMContext.o"
for input in "$work/lto.o" "$work/LLVMContext.o" $("$config" --link-static --libfiles all) \
    "$lib"/libc++{,abi}.a "${extra[@]}"; do
  args+=(-C "link-arg=$input")
done
"${RUSTC%/*}/cargo" rustc --locked --release --manifest-path "$src/Cargo.toml" \
    -p "mold-$format" --bin idris-mold -- "${args[@]}"
install -m 755 "$work/target/release/idris-mold" "$prefix/bin/idris-mold"
