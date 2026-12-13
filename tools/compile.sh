#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Compile an Idris 2 program to a native executable via idris-llvm-front + idris-llvm.
set -eu
unset CDPATH

root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"

usage() {
  echo "usage: tools/compile.sh [-p PKG ...] [--rust-package DIR ...] [--checked] [--no-opt] [--cgu=auto|N] <Main.idr> <out-name>" >&2
  exit 2
}

# Move each package pair behind the two filenames to preserve argument boundaries.
remaining=$#
flags=
cgu=
while [ "$remaining" -gt 2 ]; do
  case "$1" in
    -p) set -- "$@" -p "$2"; shift; remaining=$((remaining - 1)) ;;
    --rust-package)
      dir=$(cd "$2" && pwd)
      set -- "$@" --rust-package "$dir"
      shift
      remaining=$((remaining - 1)) ;;
    --checked|--no-opt) flags="$flags $1" ;;
    --cgu=*) cgu=$1 ;;
    *) usage ;;
  esac
  shift
  remaining=$((remaining - 1))
done

[ "$remaining" -eq 2 ] || usage
src=$1
out_name=$2
shift 2
src_dir=$(cd "$(dirname "$src")" && pwd)
src_base=$(basename "$src")
out_dir="$src_dir/build/exec"
mkdir -p "$out_dir"
# A saved module can sit next to the executable. The intermediate and its
# per-invocation type information belong to this compilation alone.
work=$(mktemp -d "$src_dir/build/compile.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
uir="$work/module.uir"
exe="$out_dir/$out_name"

(cd "$src_dir" && "$idris_llvm_front" "$src_base" "$@" --prefix "$checkout_prefix" -o "$uir")
remaining=$#
while [ "$remaining" -gt 0 ]; do
  if [ "$1" = --rust-package ]; then set -- "$@" "$1" "$2"; fi
  shift 2
  remaining=$((remaining - 2))
done
# Only the fixed flag literals above split into words. The caller may be in
# a different compiler checkout, so name this one's runtime and toolchain.
# shellcheck disable=SC2086
IDRIS_LLVM_ROOT="${IDRIS_LLVM_ROOT:-$root}" "$idris_llvm" "$uir" "$@" $flags ${cgu:+"$cgu"} -o "$exe"
