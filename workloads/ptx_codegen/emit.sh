#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Exercise the same device packages as application clients.
set -eu
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd -P)
. "$root/tools/toolchain.sh"
: "${timeout_cmd:?${timeout_missing}}"
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/ptx-codegen.XXXXXXXX")
case ${OUT_DIR:-} in '') out=$work/ptx ;; /*) out=$OUT_DIR ;; *) out=$PWD/$OUT_DIR ;; esac
mkdir -p "$out"
exec 9< "$out"
lock_directory 9 || { echo "Another writer holds $out" >&2; exit 75; }
entries=$(ls -Aq "$out")
[ -z "$entries" ] || { echo "Choose a fresh, empty OUT_DIR. Preserving $out" >&2; exit 1; }
echo "PTX artifacts in $out"
export PATH="$toolchain/idris2/bin:$toolchain/chez/bin:$PATH"
export IDRIS2_PREFIX="$toolchain/idris2" CHEZ="$toolchain/chez/bin/scheme"
api=$("$timeout_cmd" 10 idris2 --libdir)
export IDRIS2_PACKAGE_PATH="${IDRIS_LLVM_DEVICE_PREFIX:-$root/build/hosted/devices/host}/${api##*/}:$api"
unset IDRIS2_PATH DESTDIR
"$timeout_cmd" 180 idris2 --quiet --build-dir "$work/ttc" --output-dir "$work/bin" \
  --build "$root/workloads/ptx_codegen/ptx-codegen.ipkg"
"$timeout_cmd" 120 "$work/bin/ptx-codegen" "$out"

"$timeout_cmd" 7200 "$root/dev" gpu-check --ptx-out "$out/assembled" "$out"/*.ptx
echo "Device execution and performance unverified."
