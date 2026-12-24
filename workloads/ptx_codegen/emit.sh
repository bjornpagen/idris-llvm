#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Exercise the same device packages as application clients.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd -P)
. "$root/tools/toolchain.sh"
: "${timeout_cmd:?${timeout_missing}}"
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/ptx-codegen.XXXXXXXX")
out=${OUT_DIR:-$work/ptx}
mkdir -p "$out"
out=$(cd "$out" && pwd -P)
if [ -n "$(ls -A "$out")" ]; then
  echo "Choose a fresh, empty OUT_DIR. Preserving $out" >&2
  exit 1
fi
echo "PTX artifacts in $out"
export PATH="$toolchain/idris2/bin:$toolchain/chez/bin:$PATH"
export IDRIS2_PREFIX="$toolchain/idris2" CHEZ="$toolchain/chez/bin/scheme"
api=$(basename "$("$timeout_cmd" 10 idris2 --libdir)")
export IDRIS2_PACKAGE_PATH="${IDRIS_LLVM_DEVICE_PREFIX:-$root/build/hosted/devices/host}/$api:$IDRIS2_PREFIX/$api"
unset IDRIS2_PATH DESTDIR
"$timeout_cmd" 180 idris2 --quiet --build-dir "$work/ttc" --output-dir "$work/bin" \
  --build "$root/workloads/ptx_codegen/ptx-codegen.ipkg"
"$timeout_cmd" 120 "$work/bin/ptx-codegen" "$out"

if ! assembler=$(command -v ptxas); then
  echo "ptxas unavailable. Assembly, device execution and performance unverified."
  exit 0
fi
"$timeout_cmd" 10 "$assembler" --version
for f in "$out"/*.ptx; do
  arch=$(awk '$1 == ".target" { print $2 }' "$f")
  if ! "$timeout_cmd" 60 "$assembler" --gpu-name="$arch" --fmad=false -v --warn-on-spills "$f" \
       -o "$f.cubin" >"$f.log" 2>&1; then
    cat "$f.log" >&2
    exit 1
  fi
  echo "ASSEMBLED $f"
done
echo "Device execution and performance unverified."
