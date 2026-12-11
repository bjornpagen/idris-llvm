#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Compile an Idris 2 program to a native executable via idris-llvm-front + idris-llvm.
# Usage: tools/compile.sh [-p PKG ...] [--checked] [--no-opt] <Main.idr> <out-name>
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"

pkgs=""
comp_flags=""
while [ $# -gt 2 ]; do
  case "$1" in
    -p) pkgs="$pkgs -p $2"; shift 2 ;;
    --checked|--no-opt|--verify) comp_flags="$comp_flags $1"; shift ;;
    *) break ;;
  esac
done

[ $# -eq 2 ] || { echo "usage: tools/compile.sh [-p PKG ...] [--checked] [--no-opt] <Main.idr> <out-name>" >&2; exit 2; }
src=$1
out_name=$2
src_dir=$(cd "$(dirname "$src")" && pwd)
src_base=$(basename "$src")
out_dir="$src_dir/build/exec"
mkdir -p "$out_dir"
uir="$out_dir/$out_name.uir"
exe="$out_dir/$out_name"

# shellcheck disable=SC2086
(cd "$src_dir" && "$idris_llvm_front" "$src_base" $pkgs --prefix "$checkout_prefix" -o "$uir")
# shellcheck disable=SC2086
"$idris_llvm" "$uir" $comp_flags -o "$exe"
rm -f "$uir"
