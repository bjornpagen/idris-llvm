#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Keep the worker pool and reactor independently selectable in the archive.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"
out=$1
ar=$2
shift 2
RUSTC=$(project_rustc) || { echo 'Run tools/bootstrap.sh rust first' >&2; exit 1; }
# Reuse Cargo's own build graph across publications. Guard the copy out
# too, since the checked and release builds use the same Cargo filename.
export RUSTC CARGO_HOME="$toolchain/cargo" CARGO_TARGET_DIR="$dev_prefix/runtime/rust/cargo"
mkdir -p "$CARGO_TARGET_DIR"
exec 9< "$CARGO_TARGET_DIR"
lock_directory 9 || { echo "runtime build in progress in $dev_prefix" >&2; exit 75; }
cargo=${RUSTC%/*}/cargo
host=$("$RUSTC" -vV | sed -n 's/^host: //p')
cd "$root/runtime/rust"

# Cargo's directory layout is private. Its messages name the archive it
# built or reused for this exact invocation.
archive=
build() {
  name=$1
  shift
  "$cargo" rustc --release --frozen --message-format=json-render-diagnostics "$@" > "$out/cargo.tmp"
  archive=$(grep -oE "\"[^\"]*/lib$name(-[0-9a-f]+)?[.](a|rlib)\"" "$out/cargo.tmp" | tr -d '"' | sort -u)
  rm "$out/cargo.tmp"
  [ -f "$archive" ] || { echo "expected one $name archive, not: $archive" >&2; exit 1; }
}

# One Rust codegen unit feeds both the native archive and the program link.
# Compiler-rt owns builtins.
member() {
  unit=$("$ar" t "$archive" | awk -v name="$name-" 'index($0,name)==1 && /[.]o$/ {print; n++} END {exit n!=1}') ||
    { echo "expected one $name codegen unit in $archive" >&2; exit 1; }
  "$ar" p "$archive" "$unit" > "$out/$1.bc.tmp"
  mv "$out/$1.bc.tmp" "$out/$1.bc"
}
unset CARGO_ENCODED_RUSTFLAGS
export RUSTFLAGS="-Dwarnings -Cpanic=abort -Ccodegen-units=1 -Cembed-bitcode=yes --remap-path-prefix=$root=. $*"
native() {
  module=$1
  shift
  # Fold core and ryu into one Rust module. Its next link is ThinLTO with
  # the program, so rustc's default full-LTO marker would isolate it.
  build idris_rt -p idris-rt --target "$host" -Zbuild-std=core,alloc \
    -Zbuild-std-features= --crate-type staticlib -- -Clto=fat -Clinker-plugin-lto \
    -Zllvm-module-flag=ThinLTO:u32:1:override "$@"
  member "$module"
  # Only generated programs pull in the reference to idris_rt_program_built.
  build idris_rt_entry -p idris-rt-entry --target "$host" \
    -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto "$@"
  member "${module}_entry"
}
native idris_rt
native idris_rt_checked --cfg idris_rt_checked
for package in idris-rt-shard idris-rt-reactor-native; do
  # Account for every byte in reactor-stack, including leaf scratch.
  frame=
  if [ "$package" = idris-rt-reactor-native ]; then frame=-Cno-redzone=yes; fi
  build "$(printf '%s' "$package" | tr - _)" -p "$package" --target "$host" \
    -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto $frame
  member "$name"
done

# Providers need rustc's CPU and feature deltas. Clang's expanded features
# do not have the same spellings and cannot be used as Rust options.
{
  printf '["%s",{"page_size_bytes":%s' "$host" "$IDRIS_RT_PAGE_SIZE"
  for flag do
    case "$flag" in
      -Ctarget-cpu=*) printf ',"cpu":"%s"' "${flag#*=}";;
      -Ctarget-feature=*) printf ',"features":"%s"' "${flag#*=}";;
    esac
  done
  printf '}]\n'
} > "$out/../rust-target"

wasm=wasm64-unknown-unknown
export RUSTFLAGS="-Dwarnings -Ctarget-feature=+simd128,+bulk-memory,+tail-call"
build idris_rt -p idris-rt --target "$wasm" \
  -Zbuild-std=core,alloc --crate-type staticlib
mkdir -p "$out/../$wasm"
cp "$archive" "$out/$wasm.tmp"
mv "$out/$wasm.tmp" "$out/../$wasm/libidris_rt.a"
