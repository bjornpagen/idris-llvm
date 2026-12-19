#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Compose one support image. Generated providers supply operation leaves,
# while the runtime supplies exactly one heap and one reactor implementation.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/tools/toolchain.sh"
[ "$#" -ge 1 ] || { echo "usage: $0 OUTPUT-DIRECTORY [PROVIDER.a ...]" >&2; exit 2; }
out=$1
shift
runtime=${IDRIS_LLVM_RUNTIME_DIR:-${IDRIS_LLVM_HOSTED:?run ./dev build}/runtime}
version=$(awk '$1 == "version" {print $3; exit}' "$idris_export/libs/prelude/prelude.ipkg")
stock="$idris_prefix/idris2-$version/lib/libidris2_support.a"
triple=$(stamp_field "$llvm_prefix" triple)
mkdir -p "$out"
stage=$(mktemp -d "$out/.link.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
set -- "$stock" "$@"
case "$triple" in
  *-apple-macosx*)
    image=libidris2_support.dylib
    count=$#
    while [ "$count" -gt 0 ]; do
      set -- "$@" -Xlinker -force_load -Xlinker "$1"
      shift
      count=$((count - 1))
    done
    set -- -dynamiclib "-Wl,-install_name,@rpath/$image" -Wl,-u,_idris_rt_reactor_start \
      -Wl,-u,_idris_rt_shard_admit -Wl,-u,_idris_rt_chez_jobs \
      -Wl,-u,_idris_rt_chez_kt128_init -Wl,-u,_idris_rt_chez_kt128_update \
      -Wl,-u,_idris_rt_chez_kt128_finalize -Wl,-u,_idris_rt_chez_kt128_oneshot "$@"
    ;;
  *-linux-gnu)
    image=libidris2_support.so
    set -- -shared "-Wl,-soname,$image" -Wl,-z,defs,-z,relro,-z,now -pthread \
      -Wl,-u,idris_rt_reactor_start -Wl,-u,idris_rt_shard_admit -Wl,-u,idris_rt_chez_jobs \
      -Wl,-u,idris_rt_chez_kt128_init -Wl,-u,idris_rt_chez_kt128_update \
      -Wl,-u,idris_rt_chez_kt128_finalize -Wl,-u,idris_rt_chez_kt128_oneshot \
      -Wl,--whole-archive "$@" -Wl,--no-whole-archive
    ;;
  *) echo "unsupported Chez host $triple" >&2; exit 1 ;;
esac
"$llvm_bin/clang" "--target=$triple" -fuse-ld=lld "$@" "$runtime/libidris_rt.a" \
  "$sysroot/usr/lib/libgmp.a" -o "$stage/$image"
mv "$stage/$image" "$out/$image"
