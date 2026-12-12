#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Build and run helpers for C++26 property/mutant and checked-runtime C tests.

build_program() {
  src=$1
  out=$2
  shift 2
  rt_archive=${IDRIS_RT_TEST_ARCHIVE:-"$root/build/dev/runtime/libidris_rt_checked.a"}
  if [ ! -f "$rt_archive" ]; then
    say "SKIP: runtime archive not built yet ($rt_archive)"
    return 1
  fi
  cc=${IDRIS_LLVM_PINNED_CC:-"$root/.toolchain/llvm/bin/clang"}
  cxx=${IDRIS_LLVM_PINNED_CXX:-"$root/.toolchain/llvm/bin/clang++"}
  target_flags=${IDRIS_LLVM_TARGET_FLAGS-"--target=arm64-apple-macosx14.0"}
  extra_flags=${IDRIS_PROP_EXTRA_FLAGS:-""}
  case "$src" in
    *.c)
      held_obj=""
      c_args=""
      for arg in "$@"; do
        case "$arg" in
          *.cpp)
            held_obj="$work/$(basename "$arg").o"
            # shellcheck disable=SC2086
            "$cxx" $target_flags -std=c++26 -O2 -Wall -Wextra -Werror -Wold-style-cast -UNDEBUG \
              -DIDRIS_RT_CHECKED=1 -DIDRIS_RT_THREADS=One \
              -I"$root/tools/prop" -I"$root/runtime" -I"$root/runtime/Tables" \
              $extra_flags -c "$arg" -o "$held_obj" || {
                say "FAIL: could not compile $arg"
                return 1
              }
            ;;
          *)
            c_args="$c_args $arg"
            ;;
        esac
      done
      # shellcheck disable=SC2086
      "$cc" $target_flags -std=c11 -O2 -Wall -Wextra -Werror -UNDEBUG \
        -DIDRIS_RT_CHECKED=1 -DIDRIS_RT_THREADS=One \
        -I"$root/tools/prop" -I"$root/runtime" -I"$root/runtime/Tables" \
        -isystem "$root/.toolchain/sysroot/usr/include" \
        $extra_flags -o "$out" "$src" $held_obj $c_args \
        "$rt_archive" "$root/.toolchain/sysroot/usr/lib/libgmp.a" \
        || {
          say "FAIL: could not compile $src"
          return 1
        }
      ;;
    *)
      # shellcheck disable=SC2086
      "$cxx" $target_flags -std=c++26 -O2 -Wall -Wextra -Werror -Wold-style-cast -UNDEBUG \
        -DIDRIS_RT_CHECKED=1 -DIDRIS_RT_THREADS=One \
        -I"$root/tools/prop" \
        -I"$root/runtime" \
        -I"$root/runtime/Tables" \
        -isystem "$root/.toolchain/llvm-project/compiler-rt/include" \
        -isystem "$root/.toolchain/sysroot/usr/include" \
        $extra_flags \
        -o "$out" "$src" "$root/tools/prop/held.cpp" "$@" \
        "$rt_archive" "$root/.toolchain/sysroot/usr/lib/libgmp.a" \
        || {
          say "FAIL: could not compile $src"
          return 1
        }
      ;;
  esac
}

prop_run() {
  bin=$1
  shift
  name=$(basename "$bin")
  bounded "$bin" "$@" --report "$work/$name.report"
  say "$name: exit $?"
  bounded "$bin" "$@" --mutants
  say "$name --mutants: exit $?"
}

# Run a command with timeout while keeping shell signal-report noise (e.g.
# macOS /bin/sh "Abort trap: 6") out of the command's redirected stderr.
bounded() {
  if command -v timeout >/dev/null 2>&1; then
    ( sh -c 't=$1; shift; timeout "$t" "$@" 2>&3; exit $?' _ "${IDRIS_LLVM_TEST_TIMEOUT:-30}" "$@" 2>/dev/null ) 3>&2
  elif command -v gtimeout >/dev/null 2>&1; then
    ( sh -c 't=$1; shift; gtimeout "$t" "$@" 2>&3; exit $?' _ "${IDRIS_LLVM_TEST_TIMEOUT:-30}" "$@" 2>/dev/null ) 3>&2
  else
    ( sh -c '"$@" 2>&3; exit $?' _ "$@" 2>/dev/null ) 3>&2
  fi
}
