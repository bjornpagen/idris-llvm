#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# The loops of a compiled program's functions, as its native code has
# them: for reading a hot loop's cost, how many branches an iteration may
# run and what it calls. Its reader is held to loop.c's two loops by
# tests/hot-loop-reader.
#
#     tools/hot-loop.sh EXECUTABLE NAME
#
# EXECUTABLE is a program idris-mlir linked; NAME is the Idris name of
# the code to read (Main.sift), in [A-Za-z0-9_.]. Every function made
# from NAME is disassembled by llvm-objdump with its operands symbolized,
# and the runner (harness/HotLoop.idr) prints, for each of its loops (the
# code from a label to a branch back to it), how many of its instructions
# branch within the function, each counted once whether or not it is
# taken, and the code it calls. It reads what objdump and nm name, so it
# names no instruction of any target. The runner is make build's
# (harness/build/exec/runtests).
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"
[ $# -eq 2 ] || { echo "usage: tools/hot-loop.sh EXECUTABLE NAME" >&2; exit 2; }
exe=$1
name=$2
runtests=$root/harness/build/exec/runtests
work=$(mktemp -d "${TMPDIR:-/tmp}/hot-loop.XXXXXX")
trap 'rm -rf "$work"' EXIT
"$llvm_bin/llvm-nm" "$exe" > "$work/symbols"
symbols=$("$runtests" --functions-named "$work/symbols" "$name" | paste -s -d , -)
if [ -n "$symbols" ]; then
  "$llvm_bin/llvm-objdump" -d --symbolize-operands --no-show-raw-insn \
    --disassemble-symbols="$symbols" "$exe" > "$work/disassembly"
else
  : > "$work/disassembly"
fi
"$runtests" --loops "$work/disassembly" "$work/symbols" "$name"
