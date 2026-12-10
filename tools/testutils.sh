#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Minimal test helpers for Rung 0. The lean runner (BANKRUPTCY.md Rung 3)
# replaces the deleted harness/; until then these keep run scripts sourcing
# a real path under IDRIS_LLVM_ROOT.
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
  src=$1
  out=$2
  shift 2
  cc=${IDRIS_LLVM_PINNED_CC:-${CC:-cc}}
  "$cc" -O2 -I"$root/runtime" -o "$out" "$src" "$@" \
    "$root/build/dev/runtime/libidris_rt_checked.a" 2>/dev/null \
    || {
      say "SKIP: runtime archive not built yet (Rung 0)"
      return 1
    }
}
