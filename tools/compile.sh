#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Compile an Idris 2 program with the verified native compiler.
set -eu
unset CDPATH

root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/tools/toolchain.sh"

usage() {
  echo "usage: tools/compile.sh [-p PKG ...] [--rust-package DIR ...] [--checked] [--no-lto] [--tracy --runtime-dir=DIR] --tool-processes=N [--cgu=N] <Main.idr> <out-name>" >&2
  exit 2
}

# Rotate options behind the filenames without splitting paths or package names.
remaining=$#
while [ "$remaining" -gt 2 ]; do
  case "$1" in
    -p|--rust-package) set -- "$@" "$1" "$2"; shift 2; remaining=$((remaining - 2)) ;;
    --checked|--cgu=*|--tool-processes=*|--tracy|--runtime-dir=*|--no-lto)
      set -- "$@" "$1"; shift; remaining=$((remaining - 1)) ;;
    *) usage ;;
  esac
done

[ "$remaining" -eq 2 ] || usage
use_native_compiler
src=$1
out_name=$2
shift 2
case "$out_name" in ''|.|..|*/*) usage ;; esac
src_dir=$(cd "$(dirname "$src")" && pwd -P)
out_dir="$src_dir/build/exec"
mkdir -p "$out_dir"
# Isolate the per-invocation TTC tree and publish only a linked executable.
work=$(mktemp -d "$src_dir/build/compile.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
"$idris_llvm" --prefix "$checkout_prefix" "$@" "$src" -o "$work/$out_name"
mv -f "$work/$out_name" "$out_dir/$out_name"
