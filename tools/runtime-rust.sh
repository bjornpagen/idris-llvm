#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Build the two independently linkable members with the same core, CPU
# and panic policy. Cargo owns dependency resolution, clang owns codegen.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"
out=$1
ar=$2
clang=$3
shift 3
RUSTC=$(project_rustc) || { echo 'Run tools/bootstrap.sh rust first' >&2; exit 1; }
export RUSTC CARGO_HOME="$toolchain/cargo" CARGO_TARGET_DIR="$out/cargo"
export RUSTFLAGS="-Cpanic=abort -Clinker-plugin-lto -Ccodegen-units=1 $*"
host=$("$RUSTC" -vV | sed -n 's/^host: //p')
cd "$root/runtime/rust"
"${RUSTC%/*}/cargo" build -p idris-rt -p idris-rt-shard --release --frozen --target "$host" \
  -Zbuild-std=core -Zbuild-std-features=
for name in idris_rt idris_rt_shard; do
  lib=$CARGO_TARGET_DIR/$host/release/lib$name.rlib
  member=$("$ar" t "$lib" | awk '/[.]o$/ {print; n++} END {exit n != 1}') ||
    { echo "expected one codegen unit in $lib" >&2; exit 1; }
  "$ar" p "$lib" "$member" > "$out/$name.bc.tmp"
  mv "$out/$name.bc.tmp" "$out/$name.bc"
done

# The tool host owns process creation. It consumes the same shard crate
# through Rust's normal library interface and never links into a user image.
export RUSTFLAGS="-Clinker=$clang -Clink-arg=-fuse-ld=lld -Cpanic=abort ${IDRIS_LLVM_JOB_LINK-}"
"${RUSTC%/*}/cargo" build -p idris-llvm-jobs --release --frozen --target "$host"
cp "$CARGO_TARGET_DIR/$host/release/idris-llvm-jobs" "$out/idris-llvm-jobs.tmp"
mv "$out/idris-llvm-jobs.tmp" "$out/../idris-llvm-jobs"
