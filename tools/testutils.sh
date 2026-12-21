#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Minimal shell test helpers for standalone run scripts under IDRIS_LLVM_ROOT.
set -u

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=${IDRIS_LLVM_ROOT:-$(CDPATH= cd -- "$here/.." && pwd)}
export IDRIS_LLVM_ROOT=$root

work=${TMPDIR:-/tmp}/idris-llvm-test-$$
mkdir -p "$work"
trap 'rm -rf "$work"' EXIT INT TERM

say() { printf '%s\n' "$*"; }

bounded() {
  # Prefer GNU timeout / gtimeout when present; otherwise run bare.
  if command -v timeout >/dev/null 2>&1; then
    timeout "${IDRIS_LLVM_TEST_TIMEOUT:-30}" "$@"
  elif command -v gtimeout >/dev/null 2>&1; then
    gtimeout "${IDRIS_LLVM_TEST_TIMEOUT:-30}" "$@"
  else
    "$@"
  fi
}

build_program() {
  src=$1 out=$2
  shift 2
  archive=${IDRIS_RT_TEST_ARCHIVE:-"$root/build/dev/runtime/libidris_rt_checked.a"}
  if [ ! -f "$archive" ]; then
    say "SKIP: runtime archive not built yet ($archive)"
    return 1
  fi
  cc=${IDRIS_LLVM_PINNED_CC:-${CC:-cc}}
  "$cc" -O2 -I"$root/runtime" -I"$root/tools/prop" -o "$out" "$src" "$@" "$archive" ||
    { say "FAIL: could not compile $src"; return 1; }
}
