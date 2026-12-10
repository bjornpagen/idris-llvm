#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Compiles an Idris program, or a module of the dialect (.mlir, .mlirbc),
# with idris-llvm: the one copy of how `make compile`, the tests and the
# benchmarks run it.
#
#     tools/compile.sh [OPTION]... SOURCE OUTPUT
#
# idris-llvm runs in SOURCE's directory, the root of the program's modules,
# with --no-prelude for Idris source, the one CPU budget as
# --num-threads (tools/host.sh: IDRIS_LLVM_NCPU, else every CPU; an
# OPTION naming --num-threads comes
# later and wins) and OPTION... as given (-p PACKAGE, or any other option of
# idris-llvm's, -mlir-print-ir-tree-dir=DIR among them). It leaves the
# executable in build/exec/<name of OUTPUT> there, with the files the
# compilation keeps beside it (idr/Driver/Artifacts.h names them);
# idris-llvm makes build/exec. Its output passes through, and the exit
# status is idris-llvm's (3 for an error of the program's); on success the
# executable's path is printed last. The idris-llvm it runs is the one
# `make build` makes.
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"

[ $# -ge 2 ] || { echo "usage: tools/compile.sh [OPTION]... SOURCE OUTPUT" >&2; exit 2; }
# The last two arguments are SOURCE and OUTPUT; the options stay in "$@".
n=$#
i=0
for argument do
  i=$((i + 1))
  if [ "$i" -eq $((n - 1)) ]; then
    source=$argument
  elif [ "$i" -eq "$n" ]; then
    output=$argument
  else
    set -- "$@" "$argument"
  fi
done
shift "$n"
[ -f "$source" ] || { echo "error: $source: no such file" >&2; exit 1; }
directory=$(cd "$(dirname "$source")" && pwd)
name=${output##*/}
cd "$directory" || exit 1
# A module of the dialect has no frontend, and idris-llvm refuses the
# frontend's options for one.
case ${source##*.} in
  mlir|mlirbc) set -- --num-threads="$ncpu" "$@" ;;
  *) set -- --no-prelude --num-threads="$ncpu" "$@" ;;
esac
"$idris_llvm" "$@" "${source##*/}" -o "build/exec/$name"
status=$?
[ "$status" -eq 0 ] || { echo "error: compiling $source failed" >&2; exit "$status"; }
echo "$directory/build/exec/$name"
