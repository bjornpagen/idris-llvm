#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Minimal shell test helpers for standalone run scripts under IDRIS_LLVM_ROOT.
set -u

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=${IDRIS_LLVM_ROOT:-$(CDPATH= cd -- "$here/.." && pwd)}
export IDRIS_LLVM_ROOT=$root

. "$root/tools/toolchain.sh"
[ -n "$timeout_cmd" ] || { echo "$timeout_missing" >&2; exit 1; }
# The runner names the compiler under test, which need not be the published one.
idris_llvm=${IDRIS_LLVM_COMPILER:-$idris_llvm} checkout_prefix=${IDRIS_LLVM_PREFIX:-$checkout_prefix}
# clang finds the system's headers and libraries only under this name.
triple=$(stamp_field "$llvm_prefix" triple)

work=${TMPDIR:-/tmp}/idris-llvm-test-$$
mkdir -p "$work"
trap 'rm -rf "$work"' EXIT INT TERM

export IDRIS_LLVM_RUNTIME_DIR="${IDRIS_LLVM_RUNTIME_DIR:-$IDRIS_LLVM_HOSTED/runtime}"

say() { printf '%s\n' "$*"; }

# This machine cannot run the script, and says why.
cannot_run() { say "$*"; exit 77; }

# $step_limit seconds of processor time, or 30, and five times that on the
# clock. The program's own standard error, and none of what a shell says of a
# child a signal ended, which differs from one shell to the next.
bounded() {
  ended=0
  ( sh -c 'ulimit -S -t "$1"; shift; ( exec "$@" 2>&3 ); exit $?' _ "${step_limit:-30}" \
      "$timeout_cmd" -k 2 "$((${step_limit:-30} * 5))" "$@" 2> /dev/null ) 3>&2 || ended=$?
  case $ended in 124 | 152) echo "$1: stopped at ${step_limit:-30} s of processor time or five times that on the clock" >&2 ;; esac
  return "$ended"
}

show() {
  for shown_file; do sed 's/^/  | /' "$shown_file"; done
}

# The Idris the toolchain built, with every patch it carries and none of the
# caller's package settings; it reads the packages of $packages, where a
# test sets it, and has $chez compile the Scheme it writes.
pinned_idris() {
  (unset IDRIS2_PREFIX IDRIS2_PATH IDRIS2_PACKAGE_PATH IDRIS2_DATA IDRIS2_LIBS
   [ -z "${packages:-}" ] || export IDRIS2_PACKAGE_PATH="$packages"
   export PATH="$chez_prefix/bin:$PATH" CHEZ="${chez:-$chez_prefix/bin/scheme}"
   bounded "$idris2" "$@")
}

# The stock command line needs the installed checker's direct imports.
checker_idris() {
  pinned_idris -p typecomb -p idris-linear -p idris-array -p idris-hash \
    -p idris-contrib -p idris-llvm-checker "$@"
}

# Interpret the generated checker once. Its support image and packages must
# belong to the same hosted build unless the runner selected another runtime.
snapshot_witness() (
  src=$1 app=$work/bin/witness_app packages=$(echo "$IDRIS_LLVM_HOSTED"/host/idris2-*)
  shift
  chez=/usr/bin/true checker_idris --source-dir "${src%/*}" --build-dir "$work/ttc" --output-dir "$work/bin" \
    -p idris-concurrency -p idris-llvm-foundation -p idris-llvm-pipeline -p idris-llvm-worker -o witness "$src" >&2 || exit $?
  case "$triple" in *-apple-macosx*) ext=dylib ;; *) ext=so ;; esac
  image=$IDRIS_LLVM_HOSTED/exec/idris-llvm_app/libidris2_support.$ext
  if [ "$IDRIS_LLVM_RUNTIME_DIR" = "$IDRIS_LLVM_HOSTED/runtime" ] && [ -f "$image" ] && [ ! -L "$image" ]; then
    bounded cp "$image" "$app/" || exit $?
  else
    bounded "${IDRIS_LLVM_TOOL:-$root/dev}" chez-support "$app" || exit $?
  fi
  cd "$app" || exit $?
  echo '(load-program "witness.ss" interpret)' > run.ss || exit $?
  LD_LIBRARY_PATH=. bounded "$chez_prefix/bin/scheme" --script run.ss "$@"
)

# compile_program SOURCE NAME: SOURCE compiled beside itself to
# build/exec/NAME; its exit status in $compiled, what it said in
# compile.out and compile.err.
compile_program() {
  mkdir -p "$(dirname "$1")/build/exec"
  (cd "$(dirname "$1")" && bounded "$idris_llvm" --prefix "$checkout_prefix" --tool-processes=1 \
    -o "build/exec/$2" "$(basename "$1")") > "$work/compile.out" 2> "$work/compile.err"
  compiled=$?
}

# build_text NAME: the program on standard input, compiled to
# $work/NAME/build/exec/prog. A compiler that refuses it ends the script.
build_text() {
  mkdir -p "$work/$1"
  cat > "$work/$1/Main.idr"
  compile_program "$work/$1/Main.idr" prog
  [ "$compiled" -eq 0 ] || { say "$1: compile exit $compiled"; show "$work/compile.out" "$work/compile.err"; exit 1; }
}

# run_program NAME PROGRAM INPUT: its exit status in $ran, its streams in
# NAME.out and NAME.err.
run_program() {
  bounded "$2" < "$3" > "$work/$1.out" 2> "$work/$1.err"
  ran=$?
}

# runtime_fact NAME: what the build recorded of its runtime under NAME, in
# $runtime_fact_value.
runtime_fact() {
  runtime_fact_value=$(cat "$IDRIS_LLVM_HOSTED/runtime/$1" 2> /dev/null) && return 0
  say "FAIL: the build did not write runtime/$1"
  return 1
}

# request SOURCE: SOURCE through the frontend alone, its request written
# beside it; its exit status in $requested, what it said in request.log.
request() {
  (cd "$(dirname "$1")" && bounded "$idris_llvm" --prefix "$checkout_prefix" \
    --emit=request -o request.uir "$(basename "$1")") > "$work/request.log" 2>&1
  requested=$?
}

# build_program SOURCE OUT [INPUT...]: a C or C++ program linked with the
# runtime this build made, the checked one unless SOURCE states a shipped
# program's record (shipped.h), or with the one IDRIS_RT_TEST_ARCHIVE names.
build_program() {
  source_file=$1 out=$2
  shift 2
  if grep -q '^#include "shipped.h"' "$source_file"; then variant=; else variant=_checked; fi
  archive=${IDRIS_RT_TEST_ARCHIVE:-"$IDRIS_LLVM_HOSTED/runtime/libidris_rt$variant.a"}
  if [ ! -f "$archive" ]; then
    say "FAIL: no runtime archive ($archive)"
    return 1
  fi
  inputs=
  for input; do
    case $input in
      *.cc)
        runtime_compile "$llvm_bin/clang++" -std=c++26 -Wold-style-cast -c "$input" \
          -o "$work/$(basename "$input").o" || { say "FAIL: could not compile $input"; return 1; }
        inputs="$inputs $work/$(basename "$input").o" ;;
      *) inputs="$inputs $input" ;;
    esac
  done
  case $source_file in
    *.c) set -- "$llvm_bin/clang" -std=c11 ;;
    *) set -- "$llvm_bin/clang++" -std=c++26 -Wold-style-cast \
         -isystem "$toolchain/llvm-project/compiler-rt/include" ;;
  esac
  # shellcheck disable=SC2086
  runtime_compile "$@" -o "$out" "$source_file" $inputs "$archive" "$sysroot/usr/lib/libgmp.a" ||
    { say "FAIL: could not compile $source_file"; return 1; }
}

runtime_compile() {
  runtime_cc=$1
  shift
  "$runtime_cc" --target="$triple" -O2 -Wall -Wextra -Werror -UNDEBUG -D_DEFAULT_SOURCE -D_DARWIN_C_SOURCE \
    ${variant:+-DIDRIS_RT_CHECKED=1} -DIDRIS_RT_THREADS=One \
    -I"$root/tools/prop" -I"$root/runtime" -I"$root/runtime/Tables" \
    -isystem "$sysroot/usr/include" "$@"
}
