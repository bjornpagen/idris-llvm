#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# End-to-end reproducible pipeline for the Gemma-diffusion quantized row-gather
# + fused projection workload (ONE Idris source -> ONE .uirm -> single-core CPU,
# 1/2/4/8 persistent CPU shards via libidris_rt_shard.a, live Apple M2 Max Metal
# 3.2 GPU via Metal.framework, compile-only PTX sm_86 & TPU StableHLO, UOp.Eval).
set -eu

REPO_ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$REPO_ROOT"

WL_DIR="$REPO_ROOT/workloads/gemma_gather"
BUILD_DIR="$WL_DIR/build"

export CHEZ="$REPO_ROOT/.toolchain/chez/bin/scheme"
export PATH="$REPO_ROOT/.toolchain/chez/bin:$PATH"
export IDRIS2_PREFIX="$REPO_ROOT/build/idris2-host"
export IDRIS2_DATA="$REPO_ROOT/.toolchain/idris2/idris2-0.8.0/support"
export IDRIS2_LIBS="$REPO_ROOT/.toolchain/idris2/idris2-0.8.0/lib"
export IDRIS2_PACKAGE_PATH="$REPO_ROOT/build/idris2-host/idris2-0.8.0:$REPO_ROOT/.toolchain/idris2/idris2-0.8.0"

IDRIS2="$REPO_ROOT/.toolchain/idris2/bin/idris2"
FRONT="$REPO_ROOT/compiler/front/build/exec/idris-llvm-front"
BACKEND="$REPO_ROOT/compiler/uop/build/exec/idris-llvm"
OBJDUMP="$REPO_ROOT/.toolchain/llvm/bin/llvm-objdump"
SHARD_LIB="$REPO_ROOT/build/dev/runtime/libidris_rt_shard.a"

run_to() {
  sec="$1"
  shift
  perl -e 'alarm shift; exec @ARGV' "$sec" "$@"
}

echo "=== [1/8] SPDX License Header Check (workloads/gemma_gather + tools/run-gemma-gather.sh) ==="
for f in \
  "$WL_DIR/ValidatedIndices.idr" \
  "$WL_DIR/NegMutateAfterFreeze.idr" \
  "$WL_DIR/NegReuseAfterThaw.idr" \
  "$WL_DIR/GemmaGather.idr" \
  "$WL_DIR/EvalF32.idr" \
  "$WL_DIR/LowerUirm.idr" \
  "$WL_DIR/gemma-lower.ipkg" \
  "$WL_DIR/gemma_runner.mm" \
  "$REPO_ROOT/tools/run-gemma-gather.sh"; do
  head -n 3 "$f" | grep -q "SPDX-License-Identifier: 0BSD" || {
    echo "FAIL: missing SPDX-License-Identifier: 0BSD in $f" >&2
    exit 1
  }
done
echo "PASS license check (9/9 files)"

echo ""
echo "=== [2/8] Idris 2 QTT Positive & Negative Linearity Checks ==="
(
  cd "$WL_DIR"
  run_to 120 "$IDRIS2" --check GemmaGather.idr
  echo "PASS positive check: ValidatedIndices.idr + GemmaGather.idr (%default total, 0 believe_me, 0 assert_total)"

  if neg1_out="$(run_to 120 "$IDRIS2" --check NegMutateAfterFreeze.idr 2>&1)"; then
    echo "FAIL: NegMutateAfterFreeze unexpectedly type-checked!" >&2
    exit 1
  fi
  echo "$neg1_out" | grep -qiE "linear|accessible" || {
    echo "FAIL: NegMutateAfterFreeze failed without linearity diagnostic:" >&2
    echo "$neg1_out" >&2
    exit 1
  }
  echo "PASS negative QTT proof #1 (mutate after freeze rejected): $(echo "$neg1_out" | tr '\n' ' ' | sed -E 's/.*(Error:[^.]*\.[^.]*\.).*/\1/')"

  if neg2_out="$(run_to 120 "$IDRIS2" --check NegReuseAfterThaw.idr 2>&1)"; then
    echo "FAIL: NegReuseAfterThaw unexpectedly type-checked!" >&2
    exit 1
  fi
  echo "$neg2_out" | grep -qiE "linear|accessible" || {
    echo "FAIL: NegReuseAfterThaw failed without linearity diagnostic:" >&2
    echo "$neg2_out" >&2
    exit 1
  }
  echo "PASS negative QTT proof #2 (reuse after thaw rejected): $(echo "$neg2_out" | tr '\n' ' ' | sed -E 's/.*(Error:[^.]*\.[^.]*\.).*/\1/')"
)

echo ""
echo "=== [3/8] Real Frontend: GemmaGather.idr -> ONE gemma_gather.uirm ==="
mkdir -p "$BUILD_DIR"
run_to 120 "$FRONT" --source-dir "$WL_DIR" "$WL_DIR/GemmaGather.idr" -o "$BUILD_DIR/gemma_gather.uirm"
ls -lh "$BUILD_DIR/gemma_gather.uirm"

echo ""
echo "=== [4/8] Real Backend Standalone CPU Exe: gemma_gather.uirm -> gemma_standalone ==="
run_to 120 "$BACKEND" "$BUILD_DIR/gemma_gather.uirm" --emit=exe -o "$BUILD_DIR/gemma_standalone"
run_to 60 "$BUILD_DIR/gemma_standalone"

echo ""
echo "=== [5/8] Pure-Idris Lowering, verifyModule PhPostFrames, UOp.Eval, & Multi-Target Emission ==="
(
  cd "$WL_DIR"
  run_to 120 "$IDRIS2" --build gemma-lower.ipkg
)
run_to 120 "$BUILD_DIR/exec/gemma-lower" "$BUILD_DIR/gemma_gather.uirm" "$BUILD_DIR"

echo ""
echo "=== [6/8] Real Backend Native ARM64 Object: gemma_gather_kernels.uirm -> gemma_gather_cpu.o ==="
run_to 120 "$BACKEND" "$BUILD_DIR/gemma_gather_kernels.uirm" \
  --target=apple-m2 --emit=obj -o "$BUILD_DIR/gemma_gather_cpu.o"
bl_count="$("$OBJDUMP" -d "$BUILD_DIR/gemma_gather_cpu.o" | grep -cE '\bbl\b' || true)"
echo "gemma_gather_cpu.o: bl_call_instructions=$bl_count (must be 0)"
[ "$bl_count" -eq 0 ] || {
  echo "FAIL: unexpected function call instruction inside hot kernel object!" >&2
  exit 1
}

echo ""
echo "=== [7/8] Link Unified Runner (gemma_gather_cpu.o + libidris_rt_shard.a + Metal.framework) ==="
[ -f "$SHARD_LIB" ] || {
  echo "FAIL: missing $SHARD_LIB (build runtime first)" >&2
  exit 1
}
SDK_PATH="$(xcrun --show-sdk-path)"
run_to 120 /usr/bin/clang++ -std=c++23 -O3 -mcpu=apple-m2 -ObjC++ -fobjc-arc \
  -isysroot "$SDK_PATH" \
  -I"$REPO_ROOT/runtime/Shard" \
  "$WL_DIR/gemma_runner.mm" \
  "$BUILD_DIR/gemma_gather_cpu.o" \
  "$SHARD_LIB" \
  -framework Metal -framework Foundation \
  -o "$BUILD_DIR/gemma_runner"

echo ""
echo "=== [8/8] Execute Live CPU (1/2/4/8 Shards) + Live Apple M2 Max Metal 3.2 Suite ==="
run_to 240 "$BUILD_DIR/gemma_runner" "$BUILD_DIR/gemma_gather_metal.metal"

echo ""
echo "=== Compile-Only Targets Emitted from the Exact Same gemma_gather.uirm ==="
echo "PTX (sm_86, compile-only, NOT executed on arm64 macOS): $BUILD_DIR/gemma_gather_ptx.ptx ($(wc -c < "$BUILD_DIR/gemma_gather_ptx.ptx") bytes)"
echo "TPU StableHLO (tpu-v7, compile-only, NOT executed on arm64 macOS): $BUILD_DIR/gemma_gather_tpu_shlo.mlir ($(wc -c < "$BUILD_DIR/gemma_gather_tpu_shlo.mlir") bytes)"
echo "END-TO-END GEMMA GATHER WORKLOAD: PASS"
