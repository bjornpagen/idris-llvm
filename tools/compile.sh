#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Compiles an Idris 2 program or canonical .uir module with idris-llvm:
#     tools/compile.sh [OPTION]... SOURCE OUTPUT
# Runs the two-stage pipeline (idris-llvm-front -> .uir -> idris-llvm -> native PIE)
# and leaves the executable at build/exec/<name of OUTPUT> in SOURCE's directory.
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"

[ $# -ge 2 ] || { echo "usage: tools/compile.sh [OPTION]... SOURCE OUTPUT" >&2; exit 2; }
n=$#
i=0
front_opts=""
comp_opts=""
expect_pkg=0
for argument do
  i=$((i + 1))
  if [ "$i" -eq $((n - 1)) ]; then
    source=$argument
  elif [ "$i" -eq "$n" ]; then
    output=$argument
  elif [ "$expect_pkg" -eq 1 ]; then
    front_opts="$front_opts -p $argument"
    expect_pkg=0
  else
    case $argument in
      -p|--package) expect_pkg=1 ;;
      --no-prelude|--total|--no-verify|--dump-uir) front_opts="$front_opts $argument" ;;
      --num-threads=*) ;;
      *) comp_opts="$comp_opts $argument" ;;
    esac
  fi
done
[ -f "$source" ] || { echo "error: $source: no such file" >&2; exit 1; }
directory=$(cd "$(dirname "$source")" && pwd)
name=${output##*/}
cd "$directory" || exit 1
mkdir -p build/exec

case ${source##*.} in
  uir)
    # shellcheck disable=SC2086
    "$idris_llvm" $comp_opts "${source##*/}" -o "build/exec/$name"
    status=$?
    ;;
  *)
    uir_out="build/exec/$name.uir"
    # shellcheck disable=SC2086
    CHEZ="$chez_scheme" PATH="$chez_prefix/bin:$PATH" \
      "$idris_llvm_front" "${source##*/}" -o "$uir_out" --prefix "$checkout_prefix" --no-verify $front_opts
    status=$?
    if [ "$status" -eq 0 ]; then
      # shellcheck disable=SC2086
      "$idris_llvm" $comp_opts "$uir_out" -o "build/exec/$name"
      status=$?
    fi
    ;;
esac
[ "$status" -eq 0 ] || { echo "error: compiling $source failed" >&2; exit "$status"; }
echo "$directory/build/exec/$name"
