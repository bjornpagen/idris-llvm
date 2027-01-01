#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Keep the normal runtime intact. Only the trace link selects these objects.
set -eu
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd -P)
. "$root/tools/toolchain.sh"
dest=$(CDPATH= cd "$1" && pwd -P)
out=${IDRIS_LLVM_TRACY_DIR:-"$root/build/tracy-0.15.1"}
RUSTC=$(project_rustc)
host=$("$RUSTC" -vV | sed -n 's/^host: //p')
cpu=$(sed -n 's/.*"cpu":"\([^"]*\)".*/\1/p' "$dest/rust-target")
[ -n "$cpu" ]
triple=$(stamp_field "$llvm_prefix" triple)
export RUSTC CARGO_HOME="$toolchain/cargo" CARGO_TARGET_DIR="$out/cargo"
export MACOSX_DEPLOYMENT_TARGET="${triple#arm64-apple-macosx}"
flags=$dest/libidris_rt.a.c-flags
export IDRIS_RT_PAGE_SIZE="$(cat "$dest/page-size")"
export IDRIS_RT_PROGRAM_CPU_FEATURES="$(sed -n 's/^-DIDRIS_RT_PROGRAM_CPU_FEATURES="\(.*\)"$/\1/p' "$flags")"
export IDRIS_RT_OUTSIDE_STACK_BYTES="$(sed -n 's/^-DIDRIS_RT_OUTSIDE_STACK_BYTES=//p' "$flags")"
[ -n "$IDRIS_RT_PROGRAM_CPU_FEATURES" ] && [ -n "$IDRIS_RT_OUTSIDE_STACK_BYTES" ]
export RUSTFLAGS="-Dwarnings -Cpanic=abort -Cforce-frame-pointers=yes -Cforce-unwind-tables=yes -Ccodegen-units=1 -Cembed-bitcode=yes --remap-path-prefix=$root=. -Ctarget-cpu=$cpu -Ctarget-feature=-ssbs -Zbranch-protection=bti,pac-ret"
unset CARGO_ENCODED_RUSTFLAGS
mkdir "$dest/tracy"
cd "$root/runtime/rust"
# Only runtime bitcode calls the lock adapters. In particular, the recorder's
# own mutexes still go directly to libSystem.
map=$dest/tracy/locks.map
for fn in mutex_lock mutex_unlock mutex_destroy cond_wait; do
  echo "function: { source: pthread_$fn, target: idris_trace_$fn }"
done > "$map"
object() {
  file=$dest/tracy/$1
  "$llvm_bin/opt" -passes=rewrite-symbols -rewrite-map-file="$map" "$file.bc" -o "$file.locks.bc"
  ir="$file.locks.bc"
  if [ "$1" = idris_rt ]; then
    "$llvm_bin/opt" -passes=verify --thinlto-bc "$ir" -o "$file.thin.o"
    ir="$file.thin.o"
  fi
  "$llvm_bin/clang" --target="$triple" -O3 -mcpu=apple-m1+nossbs -fembed-bitcode=all \
    -fstack-clash-protection -fno-strict-aliasing -ffp-contract=off -Wno-override-module \
    -x ir -c "$ir" -o "$file.o"
  rm "$file.bc" "$file.locks.bc"
}
for unit in idris_rt_shard idris_rt_reactor_native; do
  base=$dest/tracy/$unit
  "$llvm_bin/llvm-ar" p "$dest/libidris_rt.a" "$unit.o" > "$base.o"
  "$llvm_bin/llvm-objcopy" --dump-section="__LLVM,__bitcode=$base.bc" "$base.o"
  object "$unit"
done
build() {
  name=$1
  shift
  "$(dirname "$RUSTC")/cargo" rustc --release --frozen -p idris-rt --target "$host" \
    -Zbuild-std=core,alloc -Zbuild-std-features= --features tracy --crate-type staticlib -- \
    -Clto=fat -Clinker-plugin-lto -Zllvm-module-flag=ThinLTO:u32:1:override "$@"
  a="$CARGO_TARGET_DIR/$host/release/libidris_rt.a"
  unit=$("$llvm_bin/llvm-ar" t "$a" | awk '/^idris_rt-.*\.o$/ {print; n++} END {exit n!=1}')
  "$llvm_bin/llvm-ar" p "$a" "$unit" > "$dest/tracy/$name.bc"
  object "$name"
  cp "$dest/lib$name.a" "$dest/tracy/"
  (cd "$dest/tracy" && "$llvm_bin/llvm-ar" rsD "lib$name.a" "$name.o" idris_rt_shard.o idris_rt_reactor_native.o)
  rm "$dest/tracy/$name.o"
}
build idris_rt
build idris_rt_checked --cfg idris_rt_checked
rm "$map" "$dest/tracy/idris_rt_shard.o" "$dest/tracy/idris_rt_reactor_native.o"
(cd "$dest" && sha256 tracy/libidris_rt.a tracy/libidris_rt_checked.a tracy/idris_rt.thin.o >> runtime-manifest.sha256)
