#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Run a property program: its cases, then each check with its planted fault.
# The program carries the count of the cells it holds.

prop_build() { build_program "$1" "$2" "$root/tools/prop/held.cc"; }

prop_run() {
  bin=$1
  shift
  name=$(basename "$bin")
  bounded "$bin" "$@" --report "$work/$name.report"
  say "$name: exit $?"
  bounded "$bin" "$@" --mutants
  say "$name --mutants: exit $?"
}
