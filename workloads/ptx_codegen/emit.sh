#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Consume each sealed plan with the identity supplied by its producer.
set -eu
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd -P)
. "$root/tools/toolchain.sh"
: "${timeout_cmd:?${timeout_missing}}"
export LC_ALL=C
usage() { echo "expected --plan FILE --expect-plan HEX for each checked GPUPlan" >&2; exit 2; }
[ "$#" -gt 0 ] && [ "$(($# % 4))" -eq 0 ] || usage
out=${OUT_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/ptx-codegen.XXXXXXXX")}
case $out in /*) ;; *) out=$PWD/$out ;; esac
mkdir -p "$out"
exec 9< "$out"
lock_directory 9 || { echo "Another writer holds $out" >&2; exit 75; }
entries=$(ls -Aq "$out")
[ -z "$entries" ] || { echo "Choose a fresh, empty OUT_DIR. Preserving $out" >&2; exit 1; }
echo "GPUPlan diagnostics in $out"
i=0
while [ "$#" -gt 0 ]; do
  [ "$1" = --plan ] && [ "$3" = --expect-plan ] || usage
  i=$((i + 1))
  log="$out/$i.log"
  "$timeout_cmd" 7200 "$root/dev" gpu-check --plan "$2" --expect-plan "$4" >"$log" 2>&1 ||
    { status=$?; cat "$log" >&2; exit "$status"; }
  cat "$log"
  shift 4
done
echo "Supplied plans checked. Fresh lowering, suite coverage and device execution unverified."
