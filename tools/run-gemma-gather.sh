#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Test native application, strict binary32 graphs, Metal and CPU ABI separately.
set -eu
# Independent V_M_N_nWords_entry and digest pairs follow case order, fused
# then project then dequant. Empty outputs and zero-width dequant use no pin.
[ "$#" -eq 2 ] || { echo "usage: $0 PLAN_DIR EXPECTED.tsv" >&2; exit 2; }
plans=$(cd "$1" && pwd -P)
case $2 in /*) pins=$2 ;; *) pins=$PWD/$2 ;; esac
root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/tools/toolchain.sh"
: "${timeout_cmd:?${timeout_missing}}"
wl=$root/workloads/gemma_gather
work=$(mktemp -d "${TMPDIR:-/tmp}/gemma.XXXXXXXX")
cd "$work"
work=$(pwd -P)
echo "Gemma outputs in $work"
hosted=${IDRIS_LLVM_HOSTED:-$root/build/hosted/current}
compiler=$hosted/exec/idris-llvm
export IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_RUNTIME_DIR="${IDRIS_LLVM_RUNTIME_DIR:-$hosted/runtime}"
export CHEZ="$toolchain/chez/bin/scheme" IDRIS2_PREFIX="$toolchain/idris2"
export PATH="$toolchain/chez/bin:$llvm_bin:$PATH"
unset IDRIS2_PATH DESTDIR
api=$(basename "$("$timeout_cmd" 10 "$idris2" --libdir)")
export IDRIS2_PACKAGE_PATH="$IDRIS2_PREFIX/$api:$hosted/host/$api:${IDRIS_LLVM_DEVICE_PREFIX:-$root/build/hosted/devices/host}/$api"

for f in "$wl"/*.idr "$wl"/gemma-lower.ipkg "$wl"/gemma_runner.mm "$root/tools/run-gemma-gather.sh"; do
  head -n 3 "$f" | grep -q "SPDX-License-Identifier: 0BSD" || { echo "Missing SPDX in $f" >&2; exit 1; }
done
stock() {
  "$timeout_cmd" 180 "$idris2" --build-dir "$work/ttc" --output-dir "$work/exec" "$@"
}
front() {
  "$timeout_cmd" 180 "$compiler" -p idris-concurrency --prefix "$hosted/prefix" --source-dir "$wl" "$@"
}
stock -p idris-concurrency --total --source-dir "$wl" --check "$wl/GemmaGather.idr"
for file in NegMutateAfterFreeze NegReuseAfterThaw; do
  case $file in
    NegMutateAfterFreeze) issue="raw is not accessible" ;;
    NegReuseAfterThaw) issue="linear name snap in non-linear context" ;;
  esac
  for check in stock front; do
    if [ "$check" = stock ]; then set -- --source-dir "$wl"; rc=1; else set --; rc=3; fi
    status=0
    "$check" "$@" --check "$wl/$file.idr" >"$check-$file.log" 2>&1 || status=$?
    if [ "$status" -ne "$rc" ] || ! grep -Fq "$issue" "$check-$file.log"; then
      cat "$check-$file.log" >&2
      exit 1
    fi
    echo "PASS $check $file rejected ($issue)"
  done
done

front --save-request="$work/gemma.uir" --tool-processes=1 -o "$work/gemma" "$wl/GemmaGather.idr"
"$timeout_cmd" 60 "$work/gemma" >actual
cat >expected <<'OUT'
oob_rejected max=4 limit=4
two_row_standalone ok=True y00=0.0 y01=-12.75 y02=0.0 y10=-0.0
ragged_and_empty ok=True
OUT
head -n 3 actual >program
diff -u expected program
tail -n +4 actual >workers
front --emit=obj --save-request="$work/object.uir" "$wl/GemmaGather.idr" -o "$work/gemma.o"
front --emit=obj --replay-request="$work/object.uir" "$wl/GemmaGather.idr" -o "$work/gemma.o"
echo "PASS native program and source-checked object replay"

stock --build "$wl/gemma-lower.ipkg"
"$timeout_cmd" 120 "$work/exec/gemma-lower"
echo "Only Apple M2 Max can run here. Other Metal profiles and PTX are source only."

cxx=$toolchain/llvm
sdk=$("$timeout_cmd" 10 xcrun --show-sdk-path)
"$timeout_cmd" 120 "$llvm_bin/clang++" -std=c++26 -O3 -ffp-contract=off -mcpu=apple-m2 \
  -isysroot "$sdk" -mmacosx-version-min=26.0 -fobjc-arc -fuse-ld=lld -Wl,-dead_strip \
  -fno-exceptions -fno-rtti -D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_EXTENSIVE \
  -UNDEBUG -Wall -Wextra -Werror -nostdinc++ -nostdlib++ -isystem "$cxx/include/c++/v1" \
  -I"$root/runtime/Shard" "$wl/gemma_runner.mm" \
  "$IDRIS_LLVM_RUNTIME_DIR/libidris_ml_metal.a" "$IDRIS_LLVM_RUNTIME_DIR/libidris_rt.a" \
  "$sysroot/usr/lib/libgmp.a" "$cxx/lib/libc++.a" "$cxx/lib/libc++abi.a" \
  -framework Metal -framework Foundation -lobjc -o "$work/runner"
"$timeout_cmd" 420 "$work/runner" "$plans" "$pins"

# Require both a physical-domain grant with an actual dot on the last home
# and call-free native slices. Neither the C++ controls nor tool processes
# grant Idris workers. Missing bodies are not proof of zero calls.
"$timeout_cmd" 60 "$llvm_bin/llvm-objdump" -dr gemma.o >gemma.asm
rc=0
for width in 1 2 4 8; do echo "workers=$width dot=8"; done >required
diff -u required workers || rc=1
awk '
/^[[:xdigit:]]+ </ {
  slice = /<_idr_GemmaGather_gemma(GatherProj|DequantGather|ProjectFromTemp)SlicePrim[_>]/
  if (slice) {
    bodies++
    if (/gemmaGatherProjSlicePrim/) fused++
    if (/gemmaDequantGatherSlicePrim/) dequant++
    if (/gemmaProjectFromTempSlicePrim/) project++
  }
}
slice && /[[:space:]]blr?[[:space:]]/ { calls++ }
slice && /ARM64_RELOC_BRANCH26/ { external++ }
slice && /[[:space:]]fmul([.[:space:]])/ { math[bodies]++ }
slice && /[[:space:]]st(p|r)[[:space:]]+(d|q)/ && !/\[(sp|x29)/ { writes[bodies]++ }
END {
  printf "native application slices=%d call instructions=%d (require 3 and 0)\n", bodies, calls
  for (i=1; i<=bodies; i++) {
    printf "body %d multiplies=%d stores=%d\n", i, math[i], writes[i]
    if (!math[i] || !writes[i]) empty++
  }
  exit (fused != 1 || dequant != 1 || project != 1 || calls || external || empty)
}' gemma.asm || rc=1
exit "$rc"
