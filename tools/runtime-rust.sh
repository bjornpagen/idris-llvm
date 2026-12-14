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
release=$CARGO_TARGET_DIR/$host/release

# One Rust codegen unit feeds both the native archive and the program link.
# Compiler-rt owns builtins.
member() {
  input=$1 name=$2
  unit=$("$ar" t "$input" | awk -v name="$name-" 'index($0,name)==1 && /[.]o$/ {print; n++} END {exit n!=1}') ||
    { echo "expected one $name codegen unit in $input" >&2; exit 1; }
  "$ar" p "$input" "$unit" > "$out/$3.bc.tmp"
  mv "$out/$3.bc.tmp" "$out/$3.bc"
}
unset CARGO_ENCODED_RUSTFLAGS
export RUSTFLAGS="-Dwarnings -Cpanic=abort -Ccodegen-units=1 -Cembed-bitcode=yes $*"
native() {
  module=$1
  shift
  # Fold core and ryu into one Rust module. Its next link is ThinLTO with
  # the program, so rustc's default full-LTO marker would isolate it.
  "$cargo" rustc -p idris-rt --release --frozen --target "$host" -Zbuild-std=core,alloc \
    -Zbuild-std-features= --crate-type staticlib -- -Clto=fat -Clinker-plugin-lto \
    -Zllvm-module-flag=ThinLTO:u32:1:override "$@"
  member "$release/libidris_rt.a" idris_rt "$module"
  # Only generated programs pull in the reference to idris_rt_program_built.
  "$cargo" rustc -p idris-rt-entry --release --frozen --target "$host" \
    -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto "$@"
  member "$release/libidris_rt_entry.rlib" idris_rt_entry "${module}_entry"
}
native idris_rt
native idris_rt_checked --cfg idris_rt_checked
for package in idris-rt-shard idris-rt-reactor-native; do
  # Account for every byte in reactor-stack, including leaf scratch.
  frame=
  if [ "$package" = idris-rt-reactor-native ]; then frame=-Cno-redzone=yes; fi
  "$cargo" rustc -p "$package" --release --frozen --target "$host" \
    -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto $frame
  name=$(printf '%s' "$package" | tr - _)
  member "$release/lib$name.rlib" "$name" "$name"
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
"$cargo" rustc -p idris-rt --release --frozen --target "$wasm" \
  -Zbuild-std=core,alloc --crate-type staticlib
mkdir -p "$out/../$wasm"
cp "$CARGO_TARGET_DIR/$wasm/release/libidris_rt.a" "$out/$wasm.tmp"
mv "$out/$wasm.tmp" "$out/../$wasm/libidris_rt.a"
