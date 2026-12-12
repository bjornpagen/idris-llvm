#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# End-to-end Metal 3.2 contraction verification & benchmark orchestrator:
#   1. Compile Metal 3.2 runners (`runner` for current, `runner_baseline` from BASE_COMMIT)
#   2. Build & run `EmitContractions.idr` against current worktree -> build/current/
#   3. Stage untouched BASE_COMMIT (01e3f67) UOp + workload -> build/baseline_01e3f67/
#   4. Execute & verify first GPU target (baseline_01e3f67, or current with --rotate)
#   5. Execute & verify second GPU target (current + rotated 14-step sustained SLC, or baseline_01e3f67 with --rotate)
#   6. Execute matched MLX Metal GPU baseline (`mlx_baseline.py`)
#   7. Print 3-category + Wave C comparison summaries + exact GPU emitter/schedule git LOC diff
set -eu

BASE_COMMIT="01e3f6768a3ff0e7bda7b5a3d9cd55e22001feee"
BASE_SHORT=$(printf '%.7s' "$BASE_COMMIT")
BASE_TAG="baseline_${BASE_SHORT}"
WARMUPS="${WARMUPS:-10}"
RUNS="${RUNS:-50}"
ROTATE="${ROTATE:-0}"
SKIP_BASELINE="${SKIP_BASELINE:-0}"

while [ $# -gt 0 ]; do
  case "$1" in
    --warmups)
      [ $# -ge 2 ] || { echo "bench.sh: --warmups requires an argument" >&2; exit 2; }
      WARMUPS="$2"; shift 2 ;;
    --runs)
      [ $# -ge 2 ] || { echo "bench.sh: --runs requires an argument" >&2; exit 2; }
      RUNS="$2"; shift 2 ;;
    --rotate)
      ROTATE=1; shift ;;
    --skip-baseline)
      SKIP_BASELINE=1; shift ;;
    -h|--help)
      echo "Usage: sh workloads/metal_contractions/bench.sh [--warmups 10] [--runs 50] [--rotate] [--skip-baseline]"
      echo "  --warmups N      Warmup iterations per kernel (default: 10)"
      echo "  --runs N         Timed iterations per kernel (default: 50)"
      echo "  --rotate         Run current before $BASE_TAG to check thermal/order effects"
      echo "  --skip-baseline  Skip building and running $BASE_TAG (fast iteration mode)"
      exit 0 ;;
    *)
      echo "bench.sh: unknown argument: $1" >&2; exit 2 ;;
  esac
done

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd)
WORK_DIR="$ROOT/workloads/metal_contractions"
BUILD_DIR="$WORK_DIR/build"

# ---------------------------------------------------------------------------
# 1. Resolve Pinned Toolchain (.toolchain/idris2 & .toolchain/chez)
# ---------------------------------------------------------------------------

resolve_toolchain() {
  if [ -n "${IDRIS_LLVM_TOOLCHAIN:-}" ] && [ -d "$IDRIS_LLVM_TOOLCHAIN" ]; then
    printf '%s\n' "$IDRIS_LLVM_TOOLCHAIN"
    return 0
  fi
  if [ -d "$ROOT/.toolchain" ]; then
    printf '%s\n' "$ROOT/.toolchain"
    return 0
  fi
  if git_common=$(git -C "$ROOT" rev-parse --git-common-dir 2>/dev/null); then
    case "$git_common" in
      /*) common_abs="$git_common" ;;
      *)  common_abs=$(CDPATH= cd -- "$ROOT/$git_common" && pwd) ;;
    esac
    parent_tc="$(dirname -- "$common_abs")/.toolchain"
    if [ -d "$parent_tc" ]; then
      printf '%s\n' "$parent_tc"
      return 0
    fi
  fi
  return 1
}

TOOLCHAIN=$(resolve_toolchain || true)
if [ -z "$TOOLCHAIN" ] || [ ! -x "$TOOLCHAIN/idris2/bin/idris2" ] || [ ! -x "$TOOLCHAIN/chez/bin/scheme" ]; then
  echo "bench.sh: fatal: pinned toolchain missing (.toolchain/idris2/bin/idris2 and .toolchain/chez/bin/scheme)" >&2
  echo "  checked IDRIS_LLVM_TOOLCHAIN='${IDRIS_LLVM_TOOLCHAIN:-}', '$ROOT/.toolchain', and git-common-dir/.toolchain" >&2
  exit 1
fi

IDRIS_VER=$(awk '$1=="version" {print $3; exit}' "$TOOLCHAIN/idris2/src/libs/prelude/prelude.ipkg" 2>/dev/null || true)
if [ -z "$IDRIS_VER" ]; then
  echo "bench.sh: fatal: cannot determine Idris 2 version from $TOOLCHAIN/idris2/src/libs/prelude/prelude.ipkg" >&2
  exit 1
fi
IDRIS_API="idris2-$IDRIS_VER"
IDRIS2_BIN="$TOOLCHAIN/idris2/bin/idris2"

# ---------------------------------------------------------------------------
# 2. Resolve Python with MLX (Warning Only if Unavailable)
# ---------------------------------------------------------------------------

MLX_PY=""
for cand in \
  "${MLX_PYTHON:-}" \
  "python3"
do
  [ -n "$cand" ] || continue
  if command -v "$cand" >/dev/null 2>&1 || [ -x "$cand" ]; then
    if "$cand" -c "import mlx.core" >/dev/null 2>&1; then
      MLX_PY="$cand"
      break
    fi
  fi
done

REPORT_PY=""
if [ -n "$MLX_PY" ]; then
  REPORT_PY="$MLX_PY"
elif command -v python3 >/dev/null 2>&1; then
  REPORT_PY="python3"
fi

# ---------------------------------------------------------------------------
# 3. Clean Workspace Setup, Run Order & Temporary Staging Trap
# ---------------------------------------------------------------------------

mkdir -p "$BUILD_DIR"
CUR_SRC="$BUILD_DIR/current_src"
BASE_SRC="$BUILD_DIR/base_${BASE_SHORT}_src"

cleanup() {
  rm -rf "$CUR_SRC" "$BASE_SRC"
}
trap cleanup EXIT INT TERM

if [ "$SKIP_BASELINE" -eq 1 ]; then
  if [ -n "$MLX_PY" ]; then
    RUN_ORDER="current -> mlx (baseline skipped)"
  else
    RUN_ORDER="current (baseline skipped, mlx unavailable)"
  fi
elif [ "$ROTATE" -eq 1 ]; then
  if [ -n "$MLX_PY" ]; then
    RUN_ORDER="current -> $BASE_TAG -> mlx"
  else
    RUN_ORDER="current -> $BASE_TAG"
  fi
else
  if [ -n "$MLX_PY" ]; then
    RUN_ORDER="$BASE_TAG -> current -> mlx"
  else
    RUN_ORDER="$BASE_TAG -> current"
  fi
fi

echo "=== metal_contractions bench.sh ==="
echo "  ROOT       : $ROOT"
echo "  TOOLCHAIN  : $TOOLCHAIN ($IDRIS_API)"
echo "  BASE_COMMIT: $BASE_COMMIT ($BASE_TAG)"
echo "  MLX_PYTHON : ${MLX_PY:-<unavailable>}"
echo "  TIMING     : warmups=$WARMUPS runs=$RUNS"
echo "  RUN_ORDER  : $RUN_ORDER"

# Materialize an isolated snapshot of BASE_COMMIT (full UOp tree, EmitContractions,
# and runner.mm) so baseline runs its own untouched compiler/workload/runner with
# zero mixed-version overlays and zero compatibility shims in production code.
stage_baseline_sources() {
  if ! git -C "$ROOT" cat-file -e "${BASE_COMMIT}^{commit}" 2>/dev/null; then
    echo "bench.sh: fatal: base commit $BASE_COMMIT not found in git repository" >&2
    exit 1
  fi
  if ! git -C "$ROOT" cat-file -e "${BASE_COMMIT}:compiler/uop/src/UOp" 2>/dev/null; then
    echo "bench.sh: fatal: base commit $BASE_COMMIT missing compiler/uop/src/UOp" >&2
    exit 1
  fi

  rm -rf "$BASE_SRC"
  mkdir -p "$BASE_SRC"
  git -C "$ROOT" archive "${BASE_COMMIT}:compiler/uop/src" UOp | tar -xf - -C "$BASE_SRC"
  git -C "$ROOT" show "${BASE_COMMIT}:workloads/metal_contractions/EmitContractions.idr" > "$BASE_SRC/EmitContractions.idr"
  git -C "$ROOT" show "${BASE_COMMIT}:workloads/metal_contractions/runner.mm" > "$BASE_SRC/runner.mm"
}

# ---------------------------------------------------------------------------
# Step 1: Compile Objective-C++ Metal 3.2 Runners (current + baseline)
# ---------------------------------------------------------------------------

compile_runner() {
  "$TOOLCHAIN/llvm/bin/clang++" -isysroot "${SDKROOT:-$(xcrun --sdk macosx --show-sdk-path)}" \
    -mmacosx-version-min=14.0 -O2 -std=c++20 -fobjc-arc -Wall -Wextra \
    -fuse-ld=lld -nostdlib++ "$1" "$TOOLCHAIN/llvm/lib/libc++.a" "$TOOLCHAIN/llvm/lib/libc++abi.a" \
    -framework Metal -framework Foundation -o "$2"
}

echo ""
if [ "$SKIP_BASELINE" -eq 0 ]; then
  echo "[1/7] Compiling Metal 3.2 runners (current + $BASE_TAG)..."
  stage_baseline_sources
  compile_runner "$WORK_DIR/runner.mm" "$BUILD_DIR/runner"
  compile_runner "$BASE_SRC/runner.mm" "$BUILD_DIR/runner_baseline"
else
  echo "[1/7] Compiling Metal 3.2 runner (current; baseline skipped)..."
  compile_runner "$WORK_DIR/runner.mm" "$BUILD_DIR/runner"
fi

# ---------------------------------------------------------------------------
# Shared Idris 2 Host Environment & Local Package Dependencies
# ---------------------------------------------------------------------------

export CHEZ="$TOOLCHAIN/chez/bin/scheme"
export PATH="$TOOLCHAIN/chez/bin:$PATH"
export IDRIS2_PREFIX="$BUILD_DIR/idris2-host"
export IDRIS2_DATA="$TOOLCHAIN/idris2/$IDRIS_API/support"
export IDRIS2_LIBS="$TOOLCHAIN/idris2/$IDRIS_API/lib"
export IDRIS2_PACKAGE_PATH="$BUILD_DIR/idris2-host/$IDRIS_API:$TOOLCHAIN/idris2/$IDRIS_API"

mkdir -p "$BUILD_DIR/idris2-host"

if [ ! -f "$BUILD_DIR/idris2-host/$IDRIS_API/idris-linear-0.1.0/idris-linear.ipkg" ]; then
  echo "  installing idris-linear into build/idris2-host..."
  (cd "$ROOT/libs/idris-linear" && "$IDRIS2_BIN" --quiet --build-dir "$BUILD_DIR/deps-linear" --install idris-linear.ipkg)
fi
if [ ! -f "$BUILD_DIR/idris2-host/$IDRIS_API/idris-array-0.1.0/idris-array.ipkg" ]; then
  echo "  installing idris-array into build/idris2-host..."
  (cd "$ROOT/libs/idris-array" && "$IDRIS2_BIN" --quiet --build-dir "$BUILD_DIR/deps-array" --install idris-array.ipkg)
fi

build_and_emit() {
  _tag="$1"
  _src_dir="$2"
  _ttc_dir="$3"
  _exec_dir="$4"
  _out_dir="$5"

  rm -rf "$_out_dir" "$_exec_dir"
  if [ "$_tag" = "current" ]; then
    # Always build `current` from fresh TTCs so edits across Arena/Schedule/Emit
    # never collide with stale cached Chez codegen from a prior commit.
    rm -rf "$_ttc_dir"
  fi
  mkdir -p "$_ttc_dir" "$_exec_dir" "$_out_dir"

  (
    cd "$_src_dir"
    "$IDRIS2_BIN" --quiet --total \
      --build-dir "$_ttc_dir" \
      --output-dir "$_exec_dir" \
      --source-dir "$_src_dir" \
      -p base -p idris-linear -p idris-array \
      -o "EmitContractions_${_tag}" \
      "$_src_dir/EmitContractions.idr"
  )
  "$_exec_dir/EmitContractions_${_tag}" "$_out_dir"
}

# ---------------------------------------------------------------------------
# Step 2: Build & Run EmitContractions.idr Against Current Worktree
# ---------------------------------------------------------------------------

echo ""
echo "[2/7] Emitting Metal shaders for current worktree..."
rm -rf "$CUR_SRC"
mkdir -p "$CUR_SRC"
ln -s "$ROOT/compiler/uop/src/UOp" "$CUR_SRC/UOp"
ln -s "$ROOT/libs/idris-array-device/Array" "$CUR_SRC/Array"
ln -s "$WORK_DIR/EmitContractions.idr" "$CUR_SRC/EmitContractions.idr"

build_and_emit "current" "$CUR_SRC" "$BUILD_DIR/ttc_current" "$BUILD_DIR/exec_current" "$BUILD_DIR/current"

# ---------------------------------------------------------------------------
# Step 3: Build & Run Isolated BASE_COMMIT (01e3f67) Emitter
# ---------------------------------------------------------------------------

echo ""
if [ "$SKIP_BASELINE" -eq 0 ]; then
  echo "[3/7] Emitting Metal shaders for $BASE_TAG ($BASE_COMMIT)..."
  build_and_emit "$BASE_TAG" "$BASE_SRC" \
    "$BUILD_DIR/ttc_baseline_${BASE_SHORT}" \
    "$BUILD_DIR/exec_baseline_${BASE_SHORT}" \
    "$BUILD_DIR/$BASE_TAG"
else
  echo "[3/7] Skipping $BASE_TAG emission (--skip-baseline)."
fi

# ---------------------------------------------------------------------------
# Steps 4 & 5: Execute & Verify Metal 3.2 Harnesses (Honoring --rotate)
# ---------------------------------------------------------------------------

run_baseline_gpu() {
  echo ""
  echo "[$1/7] Running Metal 3.2 baseline harness on $BASE_TAG..."
  "$BUILD_DIR/runner_baseline" "$BUILD_DIR/$BASE_TAG/manifest.tsv" "$BASE_TAG" \
    --warmups "$WARMUPS" --runs "$RUNS" --tsv-out "$BUILD_DIR/res_baseline.tsv"
}

run_current_gpu() {
  echo ""
  echo "[$1/7] Running Metal 3.2 production harness on current..."
  rm -f "$BUILD_DIR/res_sustained_14.tsv"
  "$BUILD_DIR/runner" "$BUILD_DIR/current/manifest.tsv" current --strict \
    --warmups "$WARMUPS" --runs "$RUNS" \
    --tsv-out "$BUILD_DIR/res_current.tsv" \
    --sustained-14 "$BUILD_DIR/res_sustained_14.tsv"
}

if [ "$SKIP_BASELINE" -eq 1 ]; then
  echo ""
  echo "[4/7] Skipping $BASE_TAG GPU run (--skip-baseline)."
  rm -f "$BUILD_DIR/res_baseline.tsv"
  run_current_gpu 5
elif [ "$ROTATE" -eq 1 ]; then
  run_current_gpu 4
  run_baseline_gpu 5
else
  run_baseline_gpu 4
  run_current_gpu 5
fi

# ---------------------------------------------------------------------------
# Step 6: Run Matched MLX Metal GPU Baseline
# ---------------------------------------------------------------------------

echo ""
if [ -n "$MLX_PY" ]; then
  echo "[6/7] Running matched MLX Metal GPU baseline ($MLX_PY)..."
  "$MLX_PY" "$WORK_DIR/mlx_baseline.py" \
    --warmups "$WARMUPS" --runs "$RUNS" --tsv-out "$BUILD_DIR/res_mlx.tsv"
else
  echo "[6/7] WARNING: MLX Python environment not found; skipping mlx_baseline.py." >&2
  rm -f "$BUILD_DIR/res_mlx.tsv"
fi

# ---------------------------------------------------------------------------
# Step 7: 3-Category Comparison Summary & Exact GPU Emitter/Schedule LOC Diff
# ---------------------------------------------------------------------------

echo ""
echo "[7/7] Unified Summary (current vs $BASE_TAG vs MLX) & GPU Emitter/Schedule LOC Diff"

if [ -n "$REPORT_PY" ]; then
  BASE_TSV=""
  if [ "$SKIP_BASELINE" -eq 0 ]; then
    BASE_TSV="$BUILD_DIR/res_baseline.tsv"
  fi
  "$REPORT_PY" - \
    "$BASE_TSV" \
    "$BUILD_DIR/res_current.tsv" \
    "$BUILD_DIR/res_mlx.tsv" \
    "$BUILD_DIR/res_sustained_14.tsv" \
    "$BASE_TAG" \
    "$RUN_ORDER" << 'PYEOF'
from __future__ import annotations

import csv
import dataclasses
from enum import Enum
import os
import re
import sys
from typing import Callable, Dict, List, Optional, Sequence, Tuple

base_path, cur_path, mlx_path, sustained_path, base_tag, run_order = sys.argv[1:7]


class RowCategory(Enum):
    PRODUCTION = "production"
    EMIT_ONLY = "emit_only"
    DIAG_OVERRIDE = "diag_override"


class RowOutcome(Enum):
    PASS_TIMED = "PASS_TIMED"
    PASS_EMPTY = "PASS_EMPTY"
    PASS_ZERO_MS = "PASS_ZERO_MS"
    FAIL_TIMED = "FAIL_TIMED"
    ERR = "ERR"
    EMIT_OK = "EMIT_OK"
    EMIT_FAIL = "EMIT_FAIL"


STATUS_SHORT: Dict[str, str] = {
    "PASS": "PASS",
    "EMPTY": "EMPTY",
    "NOOP": "EMPTY",
    "SKIP": "SKIP",
    "FAIL": "FAIL",
    "COMPILE_FAIL": "CFAIL",
    "RUNTIME_FAIL": "RFAIL",
    "EMIT_ONLY": "EMIT",
    "EMIT_ONLY_FAIL": "EFAIL",
}

DTYPE_BYTES: Dict[str, int] = {
    "f32": 4,
    "f16": 2,
    "bf16": 2,
    "i64": 8,
}

KIND_NORM: Dict[str, str] = {
    "dense_exact": "dense",
    "dense_f16_acc": "dense",
    "dense_blk64": "dense",
    "dense_bf16_via_f16": "dense",
    "f16_acc_overflow": "f16_acc_overflow",
    "f16_acc_overflow_widened": "f16_acc_overflow_widened",
    "softmax_strict": "softmax",
    "softmax_temp": "softmax_temp",
    "softmax_aux": "softmax_aux",
    "row_sum_strict": "row_sum",
    "row_sum_i64": "row_sum_i64",
    "row_sum_bf16": "row_sum_bf16",
    "vocab_fused_s1": "vocab_fused_online",
    "vocab_fused_s1_masked": "vocab_fused_online",
}

ZERO_K_KINDS = frozenset({
    "geglu",
    "softmax",
    "softmax_strict",
    "softmax_temp",
    "softmax_aux",
    "vocab_online",
    "row_sum",
    "row_sum_strict",
    "row_sum_i64",
    "row_sum_bf16",
    "pack_blk64",
    "vocab_fused_s2",
})
CONTRACTION_KINDS = frozenset({
    "dense",
    "dense_f16_acc",
    "dense_exact",
    "dense_bt",
    "dense_blk64",
    "dense_bf16_via_f16",
    "f16_acc_overflow",
    "f16_acc_overflow_widened",
    "gateup_geglu_fused",
    "gateup_geglu_fused_bt",
    "gateup_bad_const",
    "vocab_fused_s1",
    "vocab_fused_s1_masked",
    "vocab_fused_online",
})
VOCAB_FUSED_S1_KINDS = frozenset({"vocab_fused_s1", "vocab_fused_s1_masked"})
SUSTAINED_CONTRACTS: Tuple[str, ...] = (
    "strict_f32",
    "strict_bf16",
    "fp16_f32acc",
    "bf16_via_fp16",
)
SLC_THRESHOLD_MIB = 48.0
PASSING_OUTCOMES = frozenset({RowOutcome.PASS_TIMED, RowOutcome.PASS_EMPTY, RowOutcome.PASS_ZERO_MS})
FAILING_OUTCOMES = frozenset({RowOutcome.FAIL_TIMED, RowOutcome.ERR})
NOTE_SPLIT_RE = re.compile(r"[,;\s]+")


class SustainedOrder(Enum):
    FORWARD = "forward"
    REVERSED = "reversed"
    OTHER = "other"


@dataclasses.dataclass(frozen=True)
class BenchRow:
    name: str
    variant: str
    kind: str
    in_ty: str
    out_ty: str
    m: int
    n: int
    k: int
    grid: Tuple[int, int, int]
    block: Tuple[int, int, int]
    tile: Tuple[int, int, int]
    shared_bytes: int
    uses_mma: int
    uses_warp: int
    launch_mode: str
    launch_rule: str
    status: str
    short_status: str
    category: RowCategory
    outcome: RowOutcome
    p50_ms: float
    p95_ms: float
    tflops: float
    gbps: float
    max_abs_err: float
    rel_l2_err: float
    peak_phys_mib: float
    delta_phys_mib: float
    note: str
    note_kv: Dict[str, str]


@dataclasses.dataclass(frozen=True)
class SustainedRow:
    contract: str
    order: SustainedOrder
    order_label: str
    kernel: str
    status: str
    short_status: str
    is_pass: bool
    step0_ms: float
    step13_ms: float
    p50_ms: float
    p95_ms: float
    tflops: float
    ring_mib: float
    peak_phys_mib: float
    note: str


def parse_note_kv(note: str) -> Dict[str, str]:
    kv: Dict[str, str] = {}
    if not note:
        return kv
    for tok in NOTE_SPLIT_RE.split(note.strip()):
        if "=" in tok:
            k, v = tok.split("=", 1)
            k = k.strip()
            if k:
                kv[k] = v.strip()
    return kv


def kv_float(kv: Dict[str, str], keys: Sequence[str]) -> Optional[float]:
    for k in keys:
        raw = kv.get(k)
        if raw is None:
            continue
        try:
            return float(raw)
        except ValueError:
            continue
    return None


def kv_int(kv: Dict[str, str], keys: Sequence[str]) -> Optional[int]:
    for k in keys:
        raw = kv.get(k)
        if raw is None:
            continue
        try:
            return int(raw)
        except ValueError:
            continue
    return None


def _parse_int(raw: Dict[str, str], col: str, default: int = 0) -> int:
    try:
        return int(raw.get(col, "") or default)
    except ValueError:
        return default


def _parse_float(raw: Dict[str, str], col: str, default: float = 0.0) -> float:
    try:
        return float(raw.get(col, "") or default)
    except ValueError:
        return default


def _parse_category(variant: str, kind: str, status: str) -> RowCategory:
    if variant != "spec":
        return RowCategory.DIAG_OVERRIDE
    if kind == "emit_only" or status in ("EMIT_ONLY", "EMIT_ONLY_FAIL"):
        return RowCategory.EMIT_ONLY
    return RowCategory.PRODUCTION


def _parse_outcome(kind: str, m: int, status: str, p50_ms: float, note: str) -> RowOutcome:
    if status == "EMIT_ONLY_FAIL":
        return RowOutcome.EMIT_FAIL
    if status == "EMIT_ONLY" or kind == "emit_only":
        return RowOutcome.EMIT_OK
    if status in ("EMPTY", "NOOP"):
        return RowOutcome.PASS_EMPTY
    if status == "PASS":
        if m == 0 or note == "empty_noop":
            return RowOutcome.PASS_EMPTY
        if p50_ms > 0.0:
            return RowOutcome.PASS_TIMED
        return RowOutcome.PASS_ZERO_MS
    if status == "FAIL":
        return RowOutcome.FAIL_TIMED
    return RowOutcome.ERR


def parse_row(raw: Dict[str, str]) -> BenchRow:
    name = (raw.get("name") or "").strip()
    variant = (raw.get("variant") or "spec").strip()
    kind = (raw.get("kind") or "").strip()
    status = (raw.get("status") or "").strip()
    note = (raw.get("note") or "").strip()
    m = _parse_int(raw, "M", 0)
    n = _parse_int(raw, "N", 0)
    k = _parse_int(raw, "K", 0)
    p50_ms = _parse_float(raw, "p50_ms", 0.0)
    p95_ms = _parse_float(raw, "p95_ms", 0.0)
    launch_mode = (raw.get("launch_mode") or "-").strip() or "-"
    launch_rule = (raw.get("launch_rule") or "-").strip() or "-"
    outcome = _parse_outcome(kind, m, status, p50_ms, note)
    category = _parse_category(variant, kind, status)
    short_st = STATUS_SHORT.get(status, status[:5] or "-")
    if outcome is RowOutcome.PASS_EMPTY and status == "PASS":
        short_st = "EMPTY"
    return BenchRow(
        name=name,
        variant=variant,
        kind=kind,
        in_ty=(raw.get("in_ty") or "").strip(),
        out_ty=(raw.get("out_ty") or "").strip(),
        m=m,
        n=n,
        k=k,
        grid=(_parse_int(raw, "gridX", 0), _parse_int(raw, "gridY", 0), _parse_int(raw, "gridZ", 1)),
        block=(_parse_int(raw, "blockX", 0), _parse_int(raw, "blockY", 0), _parse_int(raw, "blockZ", 1)),
        tile=(_parse_int(raw, "tileM", 0), _parse_int(raw, "tileN", 0), _parse_int(raw, "tileK", 0)),
        shared_bytes=_parse_int(raw, "sharedBytes", 0),
        uses_mma=_parse_int(raw, "usesMma", 0),
        uses_warp=_parse_int(raw, "usesWarp", 0),
        launch_mode=launch_mode,
        launch_rule=launch_rule,
        status=status,
        short_status=short_st,
        category=category,
        outcome=outcome,
        p50_ms=p50_ms,
        p95_ms=p95_ms,
        tflops=_parse_float(raw, "tflops", 0.0),
        gbps=_parse_float(raw, "gbps", 0.0),
        max_abs_err=_parse_float(raw, "max_abs_err", 0.0),
        rel_l2_err=_parse_float(raw, "rel_l2_err", 0.0),
        peak_phys_mib=_parse_float(raw, "peak_phys_mib", 0.0),
        delta_phys_mib=_parse_float(raw, "delta_phys_mib", 0.0),
        note=note,
        note_kv=parse_note_kv(note),
    )


def _first_col(raw: Dict[str, str], keys: Sequence[str], default: str = "") -> str:
    for key in keys:
        val = (raw.get(key) or "").strip()
        if val:
            return val
    return default


def _parse_sustained_order(raw_order: str) -> Tuple[SustainedOrder, str]:
    low = raw_order.strip().lower()
    if low in ("forward", "fwd", "asc") or low.startswith("forward") or low.startswith("fwd"):
        return SustainedOrder.FORWARD, "forward"
    if low in ("reversed", "reverse", "rev", "desc") or low.startswith("rev"):
        return SustainedOrder.REVERSED, "reversed"
    return SustainedOrder.OTHER, raw_order.strip() or "-"


def parse_sustained_row(raw: Dict[str, str]) -> SustainedRow:
    contract = _first_col(raw, ("contract", "precision_contract", "precision", "mode", "name"), "-")
    raw_order = _first_col(raw, ("order", "direction", "pass_order", "pass", "rotation"))
    order, order_label = _parse_sustained_order(raw_order)
    kernel = _first_col(raw, ("kernel", "kernel_name", "name"), "-")
    p50_ms = _parse_float(raw, "p50_ms", 0.0)
    raw_status = _first_col(raw, ("status",)) or ("PASS" if p50_ms > 0.0 else "ERR")
    short_st = STATUS_SHORT.get(raw_status, raw_status[:5] or "-")
    return SustainedRow(
        contract=contract,
        order=order,
        order_label=order_label,
        kernel=kernel,
        status=raw_status,
        short_status=short_st,
        is_pass=(raw_status == "PASS" and p50_ms > 0.0),
        step0_ms=_parse_float(raw, "step0_ms", 0.0),
        step13_ms=_parse_float(raw, "step13_ms", 0.0),
        p50_ms=p50_ms,
        p95_ms=_parse_float(raw, "p95_ms", 0.0),
        tflops=_parse_float(raw, "tflops", 0.0),
        ring_mib=_parse_float(raw, "ring_mib", 0.0),
        peak_phys_mib=_parse_float(raw, "peak_phys_mib", 0.0),
        note=(raw.get("note") or "").strip(),
    )


def load_tsv(path: str) -> List[BenchRow]:
    if not path or not os.path.exists(path):
        return []
    with open(path, "r", encoding="utf-8") as f:
        return [
            parse_row(r)
            for r in csv.DictReader(f, delimiter="\t")
            if any((v or "").strip() for v in r.values())
        ]


def load_sustained_tsv(path: str) -> List[SustainedRow]:
    if not path or not os.path.exists(path):
        return []
    with open(path, "r", encoding="utf-8") as f:
        return [
            parse_sustained_row(r)
            for r in csv.DictReader(f, delimiter="\t")
            if any((v or "").strip() for v in r.values())
        ]


base_rows = load_tsv(base_path)
cur_rows = load_tsv(cur_path)
mlx_rows = load_tsv(mlx_path)
sustained_rows = load_sustained_tsv(sustained_path)
base_skipped = not base_path

base_by_key: Dict[Tuple[str, str], BenchRow] = {(r.name, r.variant): r for r in base_rows}
cur_by_key: Dict[Tuple[str, str], BenchRow] = {(r.name, r.variant): r for r in cur_rows}


def norm_kind(k: str) -> str:
    return KIND_NORM.get(k, k)


def norm_k(k: str, kval: int) -> int:
    return 0 if k in ZERO_K_KINDS else kval


mlx_exact: Dict[Tuple[str, str, str, int, int, int], BenchRow] = {}
mlx_by_in: Dict[Tuple[str, str, int, int, int], BenchRow] = {}
for r in mlx_rows:
    if r.variant != "spec":
        continue
    nk_kind = norm_kind(r.kind)
    nk = norm_k(nk_kind, r.k)
    mlx_exact[(nk_kind, r.in_ty, r.out_ty, r.m, r.n, nk)] = r
    mlx_by_in.setdefault((nk_kind, r.in_ty, r.m, r.n, nk), r)


def lookup_mlx(r: Optional[BenchRow]) -> Optional[BenchRow]:
    if r is None or r.m == 0 or r.category is RowCategory.EMIT_ONLY:
        return None
    nk_kind = norm_kind(r.kind)
    nk = norm_k(nk_kind, r.k)
    hit = mlx_exact.get((nk_kind, r.in_ty, r.out_ty, r.m, r.n, nk))
    if hit is not None:
        return hit
    return mlx_by_in.get((nk_kind, r.in_ty, r.m, r.n, nk))


def fmt_geom(r: Optional[BenchRow]) -> str:
    if r is None:
        return "-"
    gx, gy, gz = r.grid
    bx, by, bz = r.block
    g = f"{gx}x{gy}x{gz}" if gz > 1 else f"{gx}x{gy}"
    b = f"{bx}x{by}x{bz}" if bz > 1 else f"{bx}x{by}"
    return f"{g}/{b}"


def fmt_ms(r: Optional[BenchRow], which: str) -> str:
    if r is None:
        return "-"
    val = r.p50_ms if which == "p50" else r.p95_ms
    if r.outcome in PASSING_OUTCOMES:
        return f"{val:.3f}"
    if r.outcome is RowOutcome.FAIL_TIMED and (val > 0.0 or r.m == 0):
        return f"{val:.3f}"
    return "-"


def fmt_perf(r: Optional[BenchRow]) -> str:
    if r is None:
        return "-"
    if r.outcome is RowOutcome.PASS_EMPTY:
        return "EMPTY"
    if r.outcome is RowOutcome.PASS_TIMED:
        if r.kind in CONTRACTION_KINDS:
            return f"{r.tflops:.2f} TF"
        return f"{r.gbps:.1f} GB"
    if r.outcome is RowOutcome.PASS_ZERO_MS:
        return "0.000"
    if r.outcome is RowOutcome.FAIL_TIMED:
        return "INVALID"
    return "-"


def fmt_err(r: Optional[BenchRow], which: str) -> str:
    if r is None:
        return "-"
    if r.outcome in PASSING_OUTCOMES or r.outcome is RowOutcome.FAIL_TIMED:
        val = r.max_abs_err if which == "max_abs" else r.rel_l2_err
        return f"{val:.2e}"
    return "-"


def timed_p50(r: Optional[BenchRow]) -> Optional[float]:
    if r is not None and r.outcome is RowOutcome.PASS_TIMED:
        return r.p50_ms
    return None


def fmt_opt_ms(val: Optional[float]) -> str:
    return f"{val:.3f}" if val is not None else "-"


def fmt_opt_ratio(num: Optional[float], den: Optional[float]) -> str:
    if num is not None and den is not None and num > 0.0 and den > 0.0:
        return f"{num / den:.2f}x"
    return "-"


def fmt_ratio(num: Optional[BenchRow], den: Optional[BenchRow]) -> str:
    return fmt_opt_ratio(timed_p50(num), timed_p50(den))


def fmt_vs_base(b: Optional[BenchRow], c: Optional[BenchRow]) -> str:
    if b is None or c is None:
        return "-"
    if b.outcome is RowOutcome.PASS_TIMED and c.outcome is RowOutcome.PASS_TIMED:
        return f"{b.p50_ms / c.p50_ms:.2f}x"
    if b.outcome in FAILING_OUTCOMES and c.outcome in PASSING_OUTCOMES:
        return "FIXED"
    if b.outcome in PASSING_OUTCOMES and c.outcome in FAILING_OUTCOMES:
        return "REGR!"
    return "-"


def ordered_union(
    cur_list: Sequence[BenchRow], base_list: Sequence[BenchRow]
) -> List[Tuple[Optional[BenchRow], Optional[BenchRow]]]:
    keys: List[Tuple[str, str]] = []
    seen = set()
    for r in cur_list:
        key = (r.name, r.variant)
        if key not in seen:
            seen.add(key)
            keys.append(key)
    for r in base_list:
        key = (r.name, r.variant)
        if key not in seen:
            seen.add(key)
            keys.append(key)
    return [(base_by_key.get(k), cur_by_key.get(k)) for k in keys]


def clip(text: str, width: int) -> str:
    return text if len(text) <= width else text[:width]


cur_prod = [r for r in cur_rows if r.category is RowCategory.PRODUCTION]
base_prod = [r for r in base_rows if r.category is RowCategory.PRODUCTION]
cur_emit = [r for r in cur_rows if r.category is RowCategory.EMIT_ONLY]
base_emit = [r for r in base_rows if r.category is RowCategory.EMIT_ONLY]
cur_diag = [r for r in cur_rows if r.category is RowCategory.DIAG_OVERRIDE]
base_diag = [r for r in base_rows if r.category is RowCategory.DIAG_OVERRIDE]

# ---------------------------------------------------------------------------
# Category 1: Normal Production Runtime Kernels
# ---------------------------------------------------------------------------

prod_pairs = ordered_union(cur_prod, base_prod)
w_name = min(50, max([len("name")] + [len((c or b).name) for b, c in prod_pairs if (c or b)]))
w_mode = max([len("launch_mode")] + [len(c.launch_mode) for _, c in prod_pairs if c])
w_rule = max([len("launch_rule")] + [len(c.launch_rule) for _, c in prod_pairs if c])
w_geom = max([len("geom(cur)"), 14] + [len(fmt_geom(c)) for _, c in prod_pairs if c])

hdr1 = (
    f"{'name':<{w_name}} {'launch_mode':<{w_mode}} {'launch_rule':<{w_rule}} "
    f"{'geom(cur)':<{w_geom}} {'st(b/c)':<11} "
    f"{'base_p50':>8} {'cur_p50':>8} {'cur_p95':>8} {'mlx_p50':>8} "
    f"{'cur_perf':>10} {'mlx_perf':>10} {'vs_base':>8} {'vs_mlx':>8} "
    f"{'maxAbs(c)':>10} {'relL2(c)':>10}"
)
print("")
print("=== Category 1: Normal Production Runtime Kernels (variant == spec, kind != emit_only) ===")
print(hdr1)
print("-" * len(hdr1))

c1_pass_timed = 0
c1_pass_empty = 0
c1_fail = 0
c1_err = 0

for b, c in prod_pairs:
    ref = c or b
    assert ref is not None
    nm = clip(ref.name, w_name)
    lmode = c.launch_mode if c else "-"
    lrule = c.launch_rule if c else "-"
    geom = fmt_geom(c)
    st_b = b.short_status if b else "-"
    st_c = c.short_status if c else "-"
    st_pair = f"{st_b}/{st_c}"

    if c is not None:
        if c.outcome is RowOutcome.PASS_TIMED or c.outcome is RowOutcome.PASS_ZERO_MS:
            c1_pass_timed += 1
        elif c.outcome is RowOutcome.PASS_EMPTY:
            c1_pass_empty += 1
        elif c.outcome is RowOutcome.FAIL_TIMED:
            c1_fail += 1
        else:
            c1_err += 1

    mx_row = lookup_mlx(ref)
    mx_p50_s = fmt_ms(mx_row, "p50") if (mx_row and mx_row.outcome is RowOutcome.PASS_TIMED) else "-"
    mx_perf_s = fmt_perf(mx_row) if (mx_row and mx_row.outcome is RowOutcome.PASS_TIMED) else "-"

    print(
        f"{nm:<{w_name}} {lmode:<{w_mode}} {lrule:<{w_rule}} "
        f"{geom:<{w_geom}} {st_pair:<11} "
        f"{fmt_ms(b, 'p50'):>8} {fmt_ms(c, 'p50'):>8} {fmt_ms(c, 'p95'):>8} {mx_p50_s:>8} "
        f"{fmt_perf(c):>10} {mx_perf_s:>10} {fmt_vs_base(b, c):>8} {fmt_ratio(mx_row, c):>8} "
        f"{fmt_err(c, 'max_abs'):>10} {fmt_err(c, 'rel_l2'):>10}"
    )

print("-" * len(hdr1))
print(
    f"Category 1 summary: rows={len(prod_pairs)}  "
    f"current PASS={c1_pass_timed} EMPTY={c1_pass_empty} FAIL={c1_fail} ERR={c1_err}"
)

# ---------------------------------------------------------------------------
# Category 2: Emit-Only Target Smoke-Checks
# ---------------------------------------------------------------------------

emit_pairs = ordered_union(cur_emit, base_emit)
print("")
print("=== Category 2: Emit-Only Target Smoke-Checks (kind == emit_only) ===")
if emit_pairs:
    ew_name = min(50, max([len("name")] + [len((c or b).name) for b, c in emit_pairs if (c or b)]))
    ew_mode = max([len("launch_mode")] + [len(c.launch_mode) for _, c in emit_pairs if c])
    ew_rule = max([len("launch_rule")] + [len(c.launch_rule) for _, c in emit_pairs if c])
    ew_geom = max([len("geom(cur)"), 14] + [len(fmt_geom(c)) for _, c in emit_pairs if c])
    hdr2 = (
        f"{'name':<{ew_name}} {'launch_mode':<{ew_mode}} {'launch_rule':<{ew_rule}} "
        f"{'geom(cur)':<{ew_geom}} {'st(b/c)':<11} note(cur)"
    )
    print(hdr2)
    print("-" * max(len(hdr2) + 20, 110))
    e_ok = 0
    e_fail = 0
    for b, c in emit_pairs:
        ref = c or b
        assert ref is not None
        if c is not None:
            if c.outcome is RowOutcome.EMIT_OK:
                e_ok += 1
            else:
                e_fail += 1
        st_pair = f"{b.short_status if b else '-'}/{c.short_status if c else '-'}"
        print(
            f"{clip(ref.name, ew_name):<{ew_name}} "
            f"{(c.launch_mode if c else '-'):<{ew_mode}} "
            f"{(c.launch_rule if c else '-'):<{ew_rule}} "
            f"{fmt_geom(c):<{ew_geom}} {st_pair:<11} {c.note if c else '-'}"
        )
    print("-" * max(len(hdr2) + 20, 110))
    print(f"Category 2 summary: rows={len(emit_pairs)}  current EMIT_ONLY={e_ok} EMIT_ONLY_FAIL={e_fail}")
else:
    print("  (none)")

# ---------------------------------------------------------------------------
# Category 3: Diagnostic Launch Override Rows (variant != spec)
# ---------------------------------------------------------------------------

print("")
print("=== Category 3: Diagnostic Launch Override Rows (variant != spec) ===")
if base_skipped:
    if len(cur_diag) == 0:
        print("Override audit: baseline=skipped, current=0 rows (CONFIRMED: launch override deleted in current)")
    else:
        print(f"WARNING: Override audit: baseline=skipped, current={len(cur_diag)} rows (expected 0 in current!)")
else:
    if len(cur_diag) == 0:
        print(
            f"Override audit: {base_tag}={len(base_diag)} rows, current=0 rows "
            "(CONFIRMED: launch override deleted in current)"
        )
    else:
        print(
            f"WARNING: Override audit: {base_tag}={len(base_diag)} rows, current={len(cur_diag)} rows "
            "(expected 0 in current!)"
        )

if base_diag:
    def strip_variant_suffix(r: BenchRow) -> str:
        suf = f"__{r.variant}"
        return r.name[:-len(suf)] if r.name.endswith(suf) else r.name

    diag_matches: List[Tuple[str, BenchRow, Optional[BenchRow]]] = []
    for bd in base_diag:
        prod_name = strip_variant_suffix(bd)
        diag_matches.append((prod_name, bd, cur_by_key.get((prod_name, "spec"))))

    dw_name = min(50, max([len("kernel")] + [len(pn) for pn, _, _ in diag_matches]))
    dw_var = max([len("base_var")] + [len(bd.variant) for _, bd, _ in diag_matches])
    dw_bgeom = max([len("base(diag)"), 12] + [len(fmt_geom(bd)) for _, bd, _ in diag_matches])
    dw_cgeom = max([len("cur(prod)"), 12] + [len(fmt_geom(cp)) for _, _, cp in diag_matches])
    dw_cmode = max([len("cur_mode")] + [len(cp.launch_mode) for _, _, cp in diag_matches if cp])

    hdr3 = (
        f"{'kernel':<{dw_name}} {'base_var':<{dw_var}} {'base(diag)':<{dw_bgeom}} "
        f"{'cur(prod)':<{dw_cgeom}} {'cur_mode':<{dw_cmode}} {'st(b/c)':<11} "
        f"{'bdiag_p50':>9} {'cprod_p50':>9} {'bdiag_perf':>10} {'cprod_perf':>10} "
        f"{'c/bdiag':>8} {'mlx_p50':>8} {'vs_mlx':>8}"
    )
    print(f"Side-by-side comparison: {base_tag}(1tg_diag) vs current(production spec):")
    print(hdr3)
    print("-" * len(hdr3))
    for prod_name, bd, cp in diag_matches:
        st_pair = f"{bd.short_status}/{cp.short_status if cp else '-'}"
        mx_row = lookup_mlx(cp or bd)
        mx_p50_s = fmt_ms(mx_row, "p50") if (mx_row and mx_row.outcome is RowOutcome.PASS_TIMED) else "-"
        print(
            f"{clip(prod_name, dw_name):<{dw_name}} {bd.variant:<{dw_var}} "
            f"{fmt_geom(bd):<{dw_bgeom}} {fmt_geom(cp):<{dw_cgeom}} "
            f"{(cp.launch_mode if cp else '-'):<{dw_cmode}} {st_pair:<11} "
            f"{fmt_ms(bd, 'p50'):>9} {fmt_ms(cp, 'p50'):>9} "
            f"{fmt_perf(bd):>10} {fmt_perf(cp):>10} "
            f"{fmt_vs_base(bd, cp):>8} {mx_p50_s:>8} {fmt_ratio(mx_row, cp):>8}"
        )
    print("-" * len(hdr3))

if cur_diag:
    print("Unexpected diagnostic override rows in current:")
    for cd in cur_diag:
        print(f"  - {cd.name} (variant={cd.variant}, geom={fmt_geom(cd)}, status={cd.status}, p50={fmt_ms(cd, 'p50')})")


def ceil_align(val: int, align: int) -> int:
    if val <= 0:
        return 0
    step = align if align > 0 else 1
    return ((val + step - 1) // step) * step


def best_timed(candidates: Sequence[BenchRow]) -> Optional[BenchRow]:
    if not candidates:
        return None
    timed = [r for r in candidates if r.outcome is RowOutcome.PASS_TIMED]
    if timed:
        return min(timed, key=lambda r: r.p50_ms)
    return candidates[0]


def match_tiered(
    items: Sequence[BenchRow], tiers: Sequence[Callable[[BenchRow], bool]]
) -> Optional[BenchRow]:
    for pred in tiers:
        hits = [r for r in items if pred(r)]
        if hits:
            return best_timed(hits)
    return None


# ---------------------------------------------------------------------------
# Wave C Summary 1: Layout & Packing (pack_blk64 + dense_blk64)
# ---------------------------------------------------------------------------

pack_rows = [r for r in cur_prod if r.kind == "pack_blk64"]
blk_rows = [r for r in cur_prod if r.kind == "dense_blk64"]
unblk_dense_rows = [r for r in cur_prod if r.kind == "dense"]


def compute_packed_extra_mib(blk: Optional[BenchRow], pack: Optional[BenchRow]) -> float:
    for row in (pack, blk):
        if row is None:
            continue
        mib = kv_float(row.note_kv, ("persistent_extra_mib", "extra_mib", "packed_mib"))
        if mib is not None:
            return mib
        nbytes = kv_float(row.note_kv, ("persistent_extra_bytes", "extra_bytes", "packed_bytes"))
        if nbytes is not None:
            return nbytes / (1024.0 * 1024.0)
    if blk is not None:
        k_dim, n_dim = blk.k, blk.n
        align_k = blk.tile[2] if blk.tile[2] > 0 else 64
        align_n = blk.tile[1] if blk.tile[1] > 0 else 64
        out_dt = pack.out_ty if pack is not None else blk.in_ty
    elif pack is not None:
        k_dim, n_dim = (pack.m, pack.n) if pack.k == 0 else (pack.k, pack.n)
        align_k, align_n = 64, 64
        out_dt = pack.out_ty or pack.in_ty
    else:
        return 0.0
    elem_bytes = DTYPE_BYTES.get(out_dt, 4)
    return (ceil_align(k_dim, align_k) * ceil_align(n_dim, align_n) * elem_bytes) / (1024.0 * 1024.0)


def match_pack_for_blk(blk: BenchRow, packs: Sequence[BenchRow]) -> Optional[BenchRow]:
    return match_tiered(
        packs,
        (
            lambda p: p.in_ty == blk.in_ty and p.out_ty == blk.in_ty and p.k == 0 and (p.m, p.n) == (blk.k, blk.n),
            lambda p: p.in_ty == blk.in_ty and p.k == 0 and (p.m, p.n) == (blk.k, blk.n),
            lambda p: p.in_ty == blk.in_ty and p.k == 0 and (p.m, p.n) == (blk.n, blk.k),
            lambda p: p.in_ty == blk.in_ty and p.k > 0 and (p.n, p.k) == (blk.n, blk.k),
            lambda p: p.in_ty == blk.in_ty and (p.m, p.n) == (blk.k, blk.n),
        ),
    )


def match_unblocked_dense(blk: BenchRow, dense_list: Sequence[BenchRow]) -> Optional[BenchRow]:
    return match_tiered(
        dense_list,
        (
            lambda r: (r.in_ty, r.out_ty, r.m, r.n, r.k) == (blk.in_ty, blk.out_ty, blk.m, blk.n, blk.k),
            lambda r: (r.in_ty, r.m, r.n, r.k) == (blk.in_ty, blk.m, blk.n, blk.k),
        ),
    )


@dataclasses.dataclass(frozen=True)
class LayoutPackEntry:
    blk: BenchRow
    pack: Optional[BenchRow]
    unblk: Optional[BenchRow]
    mlx: Optional[BenchRow]
    pack_ms: Optional[float]
    amort14_pack_ms: Optional[float]
    amort48_pack_ms: Optional[float]
    blk_ms: Optional[float]
    eff14_ms: Optional[float]
    eff48_ms: Optional[float]
    extra_mib: float
    unblk_ms: Optional[float]
    mlx_ms: Optional[float]


if pack_rows or blk_rows:
    print("")
    print("=== Wave C Layout & Packing Summary (pack_blk64 + dense_blk64) ===")
    matched_pack_names = set()
    lp_entries: List[LayoutPackEntry] = []
    for blk in blk_rows:
        pack = match_pack_for_blk(blk, pack_rows)
        if pack is not None:
            matched_pack_names.add(pack.name)
        unblk = match_unblocked_dense(blk, unblk_dense_rows)
        mx_row = lookup_mlx(blk)
        p_ms = timed_p50(pack)
        b_ms = timed_p50(blk)
        u_ms = timed_p50(unblk)
        m_ms = timed_p50(mx_row)
        p14 = (p_ms / 14.0) if p_ms is not None else None
        p48 = (p_ms / 48.0) if p_ms is not None else None
        e14 = (b_ms + p14) if (b_ms is not None and p14 is not None) else None
        e48 = (b_ms + p48) if (b_ms is not None and p48 is not None) else None
        lp_entries.append(
            LayoutPackEntry(
                blk=blk,
                pack=pack,
                unblk=unblk,
                mlx=mx_row,
                pack_ms=p_ms,
                amort14_pack_ms=p14,
                amort48_pack_ms=p48,
                blk_ms=b_ms,
                eff14_ms=e14,
                eff48_ms=e48,
                extra_mib=compute_packed_extra_mib(blk, pack),
                unblk_ms=u_ms,
                mlx_ms=m_ms,
            )
        )

    if lp_entries:
        lw_name = min(50, max([len("name")] + [len(e.blk.name) for e in lp_entries]))
        hdr_lp = (
            f"{'name':<{lw_name}} {'st(p/b)':<11} "
            f"{'pack_ms':>8} {'pack/14':>8} {'pack/48':>8} "
            f"{'blk_ms':>8} {'eff14':>8} {'eff48':>8} {'extraMiB':>8} "
            f"{'unblk_ms':>8} {'mlx_ms':>8} {'vs_unblk':>8} {'vs_mlx':>8}"
        )
        print(hdr_lp)
        print("-" * len(hdr_lp))
        for e in lp_entries:
            st_pair = f"{e.pack.short_status if e.pack else '-'}/{e.blk.short_status}"
            print(
                f"{clip(e.blk.name, lw_name):<{lw_name}} {st_pair:<11} "
                f"{fmt_opt_ms(e.pack_ms):>8} {fmt_opt_ms(e.amort14_pack_ms):>8} {fmt_opt_ms(e.amort48_pack_ms):>8} "
                f"{fmt_opt_ms(e.blk_ms):>8} {fmt_opt_ms(e.eff14_ms):>8} {fmt_opt_ms(e.eff48_ms):>8} "
                f"{e.extra_mib:8.2f} "
                f"{fmt_opt_ms(e.unblk_ms):>8} {fmt_opt_ms(e.mlx_ms):>8} "
                f"{fmt_opt_ratio(e.unblk_ms, e.blk_ms):>8} {fmt_opt_ratio(e.mlx_ms, e.blk_ms):>8}"
            )
        print("-" * len(hdr_lp))

    if pack_rows:
        print("Pack kernels (first-use pack_blk64 cost & persistent packed buffer size):")
        for p in pack_rows:
            p_ms = timed_p50(p)
            p14 = (p_ms / 14.0) if p_ms is not None else None
            p48 = (p_ms / 48.0) if p_ms is not None else None
            extra = compute_packed_extra_mib(None, p)
            unmatched_tag = "" if p.name in matched_pack_names else " [standalone]"
            print(
                f"  - {p.name}: status={p.short_status} pack_ms={fmt_opt_ms(p_ms)} "
                f"amort14={fmt_opt_ms(p14)}ms amort48={fmt_opt_ms(p48)}ms "
                f"perf={fmt_perf(p)} extraMiB={extra:.2f}{unmatched_tag}"
            )
    print(
        "Layout legend: pack_ms=first-use pack_blk64 p50; pack/14,pack/48=amortized pack cost per step; "
        "eff14,eff48=blk_ms+amortized pack; extraMiB=persistent packed B_blk64 MiB; "
        "vs_unblk=unblk_ms/blk_ms; vs_mlx=mlx_ms/blk_ms."
    )

# ---------------------------------------------------------------------------
# Wave C Summary 2: 2-Dispatch Fused Online Vocab (vocab_fused_s1* + vocab_fused_s2)
# ---------------------------------------------------------------------------

vocab_s1_rows = [r for r in cur_prod if r.kind in VOCAB_FUSED_S1_KINDS]
vocab_s2_rows = [r for r in cur_prod if r.kind == "vocab_fused_s2"]
unfused_vocab_rows = [r for r in cur_prod if r.kind == "vocab_online"]
unfused_lm_rows = [r for r in cur_prod if r.kind in ("dense", "dense_bt")]


def match_vocab_s2(s1: BenchRow, s2_list: Sequence[BenchRow]) -> Optional[BenchRow]:
    s1_chunks = kv_int(s1.note_kv, ("chunks", "n_chunks", "num_chunks", "vocab_chunks"))
    name_targets = {
        s1.name.replace("vocab_fused_s1_masked", "vocab_fused_s2"),
        s1.name.replace("vocab_fused_s1", "vocab_fused_s2"),
        s1.name.replace("_s1_masked", "_s2"),
        s1.name.replace("_s1", "_s2"),
    }
    name_targets.discard(s1.name)
    return match_tiered(
        s2_list,
        (
            lambda s2: s2.name in name_targets and s2.m == s1.m,
            lambda s2: s2.m == s1.m and s1_chunks is not None and s2.n == s1_chunks,
            lambda s2: s2.m == s1.m and s1.grid[0] > 0 and s2.n == s1.grid[0],
            lambda s2: s2.m == s1.m and s2.n == s1.n,
            lambda s2: s2.m == s1.m and 0 < s2.n < s1.n,
            lambda s2: s2.m == s1.m,
        ),
    )


def compute_vocab_scratch_kib(s1: BenchRow, s2: Optional[BenchRow]) -> Optional[float]:
    for row in (s1, s2):
        if row is None:
            continue
        kib = kv_float(row.note_kv, ("scratch_kib",))
        if kib is not None:
            return kib
        nbytes = kv_float(row.note_kv, ("scratch_bytes",))
        if nbytes is not None:
            return nbytes / 1024.0
        mib = kv_float(row.note_kv, ("scratch_mib",))
        if mib is not None:
            return mib * 1024.0
    if s1.m == 0:
        return 0.0
    chunks = kv_int(s1.note_kv, ("chunks", "n_chunks", "num_chunks", "vocab_chunks"))
    if chunks is None and s2 is not None:
        chunks = kv_int(s2.note_kv, ("chunks", "n_chunks", "num_chunks", "vocab_chunks"))
    if chunks is None:
        if s2 is not None and 0 < s2.n < s1.n:
            chunks = s2.n
        elif s1.grid[0] > 0:
            chunks = s1.grid[0]
        elif s2 is not None and s2.n > 0:
            chunks = s2.n
    if chunks is None or chunks <= 0:
        return None
    # Partial online (partMax, partSum, partW, partArgmax) = 4x32-bit values per (row, chunk).
    return (s1.m * chunks * 4 * 4) / 1024.0


def lookup_unfused_vocab_ms(s1: BenchRow) -> Optional[float]:
    lm_row = match_tiered(
        unfused_lm_rows,
        (
            lambda r: r.kind == "dense" and (r.in_ty, r.out_ty, r.m, r.n, r.k) == (s1.in_ty, "f32", s1.m, s1.n, s1.k),
            lambda r: r.kind == "dense" and (r.in_ty, r.m, r.n, r.k) == (s1.in_ty, s1.m, s1.n, s1.k),
            lambda r: r.kind == "dense_bt" and (r.in_ty, r.m, r.n, r.k) == (s1.in_ty, s1.m, s1.n, s1.k),
        ),
    )
    vo_row = best_timed([r for r in unfused_vocab_rows if (r.m, r.n) == (s1.m, s1.n)])
    lm_ms = timed_p50(lm_row)
    vo_ms = timed_p50(vo_row)
    if lm_ms is not None and vo_ms is not None:
        return lm_ms + vo_ms
    return None


def lookup_mlx_vocab_ms(s1: BenchRow) -> Tuple[Optional[float], str]:
    mx_fused = lookup_mlx(s1)
    mx_fused_ms = timed_p50(mx_fused)
    if mx_fused_ms is not None:
        return mx_fused_ms, "fused"
    mx_lm = (
        mlx_exact.get(("dense", s1.in_ty, "f32", s1.m, s1.n, s1.k))
        or mlx_by_in.get(("dense", s1.in_ty, s1.m, s1.n, s1.k))
    )
    mx_vo = (
        mlx_exact.get(("vocab_online", "f32", "f32", s1.m, s1.n, 0))
        or mlx_by_in.get(("vocab_online", "f32", s1.m, s1.n, 0))
    )
    lm_ms = timed_p50(mx_lm)
    vo_ms = timed_p50(mx_vo)
    if lm_ms is not None and vo_ms is not None:
        return lm_ms + vo_ms, "lm+vo"
    return None, "-"


@dataclasses.dataclass(frozen=True)
class FusedVocabEntry:
    s1: BenchRow
    s2: Optional[BenchRow]
    s1_ms: Optional[float]
    s2_ms: Optional[float]
    total_ms: Optional[float]
    scratch_kib: Optional[float]
    logits_mib: float
    unfused_ms: Optional[float]
    mlx_ms: Optional[float]
    mlx_source: str


if vocab_s1_rows or vocab_s2_rows:
    print("")
    print("=== Wave C 2-Dispatch Fused Online Vocab Summary (vocab_fused_s1* + vocab_fused_s2) ===")
    matched_s2_names = set()
    fv_entries: List[FusedVocabEntry] = []
    for s1 in vocab_s1_rows:
        s2 = match_vocab_s2(s1, vocab_s2_rows)
        if s2 is not None:
            matched_s2_names.add(s2.name)
        s1_ms = timed_p50(s1)
        s2_ms = timed_p50(s2)
        tot_ms = (s1_ms + s2_ms) if (s1_ms is not None and s2_ms is not None) else None
        scr_kib = compute_vocab_scratch_kib(s1, s2)
        logits_mib = (s1.m * s1.n * 4) / (1024.0 * 1024.0)
        unfus_ms = lookup_unfused_vocab_ms(s1)
        mx_ms, mx_src = lookup_mlx_vocab_ms(s1)
        fv_entries.append(
            FusedVocabEntry(
                s1=s1,
                s2=s2,
                s1_ms=s1_ms,
                s2_ms=s2_ms,
                total_ms=tot_ms,
                scratch_kib=scr_kib,
                logits_mib=logits_mib,
                unfused_ms=unfus_ms,
                mlx_ms=mx_ms,
                mlx_source=mx_src,
            )
        )

    if fv_entries:
        vw_name = min(50, max([len("name")] + [len(e.s1.name) for e in fv_entries]))
        hdr_fv = (
            f"{'name':<{vw_name}} {'st(1/2)':<11} "
            f"{'s1_ms':>8} {'s2_ms':>7} {'total_ms':>8} "
            f"{'scr_KiB':>8} {'log_MiB':>8} {'mem_red':>8} "
            f"{'unfus_ms':>8} {'mlx_ms':>8} {'vs_unfus':>8} {'vs_mlx':>8}"
        )
        print(hdr_fv)
        print("-" * len(hdr_fv))
        for e in fv_entries:
            st_pair = f"{e.s1.short_status}/{e.s2.short_status if e.s2 else '-'}"
            scr_s = f"{e.scratch_kib:.1f}" if e.scratch_kib is not None else "-"
            log_s = f"{e.logits_mib:.1f}" if e.logits_mib >= 10.0 else f"{e.logits_mib:.2f}"
            if e.scratch_kib is not None and e.scratch_kib > 0.0 and e.logits_mib > 0.0:
                mem_red_s = f"{(e.logits_mib * 1024.0) / e.scratch_kib:.0f}x"
            else:
                mem_red_s = "-"
            print(
                f"{clip(e.s1.name, vw_name):<{vw_name}} {st_pair:<11} "
                f"{fmt_opt_ms(e.s1_ms):>8} {fmt_opt_ms(e.s2_ms):>7} {fmt_opt_ms(e.total_ms):>8} "
                f"{scr_s:>8} {log_s:>8} {mem_red_s:>8} "
                f"{fmt_opt_ms(e.unfused_ms):>8} {fmt_opt_ms(e.mlx_ms):>8} "
                f"{fmt_opt_ratio(e.unfused_ms, e.total_ms):>8} {fmt_opt_ratio(e.mlx_ms, e.total_ms):>8}"
            )
        print("-" * len(hdr_fv))

    unmatched_s2 = [s2 for s2 in vocab_s2_rows if s2.name not in matched_s2_names]
    if unmatched_s2:
        print("Unmatched Stage-2 vocab_fused_s2 rows:")
        for s2 in unmatched_s2:
            print(
                f"  - {s2.name}: status={s2.short_status} shape={s2.m}x{s2.n} "
                f"p50={fmt_ms(s2, 'p50')}ms perf={fmt_perf(s2)}"
            )
    print(
        "Vocab legend: total_ms=s1_ms+s2_ms; scr_KiB=Stage 1->2 partial (max,sum,w,argmax) scratch KiB vs "
        "log_MiB materialized FP32 logits (256.0 MiB at 256x262144); unfus_ms=lmhead+vocab_online; "
        "vs_unfus=unfus_ms/total_ms; vs_mlx=mlx_ms/total_ms."
    )

# ---------------------------------------------------------------------------
# Wave C Summary 3: Rotated 14-Step Sustained > 48 MiB SLC Summary
# ---------------------------------------------------------------------------

if sustained_rows:
    print("")
    print("=== Wave C Rotated 14-Step Sustained > 48 MiB SLC Summary (res_sustained_14.tsv) ===")
    contract_rank: Dict[str, int] = {c: idx for idx, c in enumerate(SUSTAINED_CONTRACTS)}
    next_rank = len(SUSTAINED_CONTRACTS)
    for sr in sustained_rows:
        if sr.contract not in contract_rank:
            contract_rank[sr.contract] = next_rank
            next_rank += 1

    order_rank = {
        SustainedOrder.FORWARD: 0,
        SustainedOrder.REVERSED: 1,
        SustainedOrder.OTHER: 2,
    }
    ordered_sustained = sorted(
        sustained_rows,
        key=lambda r: (contract_rank[r.contract], order_rank[r.order], r.order_label),
    )

    fwd_p50_by_contract: Dict[str, float] = {}
    for sr in ordered_sustained:
        if sr.order is SustainedOrder.FORWARD and sr.is_pass:
            fwd_p50_by_contract.setdefault(sr.contract, sr.p50_ms)

    show_kernel = any(sr.kernel not in ("", "-", sr.contract) for sr in ordered_sustained)
    sw_contract = max([len("contract")] + [len(sr.contract) for sr in ordered_sustained])
    sw_kernel = min(36, max([len("kernel")] + [len(sr.kernel) for sr in ordered_sustained])) if show_kernel else 0
    sw_order = max([len("order"), 8] + [len(sr.order_label) for sr in ordered_sustained])

    kernel_hdr = f" {'kernel':<{sw_kernel}}" if show_kernel else ""
    hdr_sus = (
        f"{'contract':<{sw_contract}}{kernel_hdr} {'order':<{sw_order}} {'st':<5} "
        f"{'step0_ms':>8} {'step13_ms':>9} {'p50_ms':>8} {'p95_ms':>8} "
        f"{'tflops':>7} {'ring_mib':>8} {'peak_mib':>8} {'s13/s0':>7} {'rev/fwd':>7}"
    )
    print(hdr_sus)
    print("-" * len(hdr_sus))

    sus_pass = 0
    sus_fail = 0
    seen_pairs = set()
    seen_contracts = set()
    for sr in ordered_sustained:
        seen_contracts.add(sr.contract)
        seen_pairs.add((sr.contract, sr.order))
        if sr.is_pass:
            sus_pass += 1
        else:
            sus_fail += 1
        timed = sr.is_pass or (sr.status == "FAIL" and sr.p50_ms > 0.0)
        s0_s = f"{sr.step0_ms:.3f}" if timed and sr.step0_ms > 0.0 else "-"
        s13_s = f"{sr.step13_ms:.3f}" if timed and sr.step13_ms > 0.0 else "-"
        p50_s = f"{sr.p50_ms:.3f}" if timed else "-"
        p95_s = f"{sr.p95_ms:.3f}" if timed else "-"
        tf_s = f"{sr.tflops:.2f}" if sr.is_pass else ("INVALID" if sr.status == "FAIL" else "-")
        ring_s = f"{sr.ring_mib:.1f}" if sr.ring_mib > 0.0 else "-"
        peak_s = f"{sr.peak_phys_mib:.1f}" if sr.peak_phys_mib > 0.0 else "-"
        drift_s = fmt_opt_ratio(sr.step13_ms if timed else None, sr.step0_ms if timed else None)
        if sr.order is SustainedOrder.REVERSED and sr.is_pass:
            rev_fwd_s = fmt_opt_ratio(sr.p50_ms, fwd_p50_by_contract.get(sr.contract))
        else:
            rev_fwd_s = "-"
        kernel_cell = f" {clip(sr.kernel, sw_kernel):<{sw_kernel}}" if show_kernel else ""
        note_tail = f"  [{sr.note}]" if sr.note else ""
        print(
            f"{sr.contract:<{sw_contract}}{kernel_cell} {sr.order_label:<{sw_order}} {sr.short_status:<5} "
            f"{s0_s:>8} {s13_s:>9} {p50_s:>8} {p95_s:>8} "
            f"{tf_s:>7} {ring_s:>8} {peak_s:>8} {drift_s:>7} {rev_fwd_s:>7}{note_tail}"
        )

    print("-" * len(hdr_sus))
    covered_canonical = sum(1 for c in SUSTAINED_CONTRACTS if c in seen_contracts)
    pos_rings = [sr.ring_mib for sr in ordered_sustained if sr.ring_mib > 0.0]
    min_ring = min(pos_rings) if pos_rings else 0.0
    slc_tag = "OK >48 MiB" if min_ring > SLC_THRESHOLD_MIB else "BELOW 48 MiB!"
    sus_peak_mib = max((sr.peak_phys_mib for sr in ordered_sustained), default=0.0)
    print(
        f"Sustained-14 summary: rows={len(ordered_sustained)} contracts={covered_canonical}/{len(SUSTAINED_CONTRACTS)} "
        f"PASS={sus_pass} FAIL={sus_fail}  min_ring={min_ring:.1f} MiB [{slc_tag}]  "
        f"peak_phys={sus_peak_mib:.1f} MiB"
    )
    missing_pairs = [
        f"{c}:{o.value}"
        for c in SUSTAINED_CONTRACTS
        for o in (SustainedOrder.FORWARD, SustainedOrder.REVERSED)
        if (c, o) not in seen_pairs
    ]
    if missing_pairs:
        print(f"Sustained-14 coverage gaps: {', '.join(missing_pairs)}")

# ---------------------------------------------------------------------------
# Wave 0 Soundness Verification Summary
# ---------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class Wave0GateSpec:
    gate: str
    kernel_name: str
    exp_launch_mode: str
    exp_mma: int
    exp_warp: int
    exp_acc_frag: str
    desc: str


WAVE0_GATES: Tuple[Wave0GateSpec, ...] = (
    Wave0GateSpec(
        "Gate1-FlagSep", "dense_contract_only_17x35x53_f32",
        "element_2d", 0, 0, "scalar", "nfFpContract(512) alone forbids MMA",
    ),
    Wave0GateSpec(
        "Gate1-FlagSep", "dense_reassoc_only_17x35x53_f32",
        "element_2d", 0, 0, "scalar", "nfReduceReassoc(4096) alone forbids MMA",
    ),
    Wave0GateSpec(
        "Gate1-FlagSep", "row_sum_strict_fma_only_17x1027_f32",
        "element_1d", 0, 0, "scalar", "nfFpContract(512) preserves exact row_sum",
    ),
    Wave0GateSpec(
        "Gate1-FlagSep", "softmax_strict_fma_only_17x1027_f32",
        "element_1d", 0, 0, "scalar", "nfFpContract(512) forbids online softmax",
    ),
    Wave0GateSpec(
        "Gate2-Lane0", "row_sum_i64_1x64",
        "element_1d", 0, 0, "scalar", "i64 sum(0..63)==2016 (no lane-0 bug)",
    ),
    Wave0GateSpec(
        "Gate2-Lane0", "row_sum_bf16_1x32",
        "element_1d", 0, 0, "scalar", "bf16 sum(32*1.0)==32.0 (no lane-0 bug)",
    ),
    Wave0GateSpec(
        "Gate3-NormNeg", "softmax_temp_17x257_f32",
        "element_1d", 0, 0, "scalar", "softmax(x*2.0) refuses NormSoftmax",
    ),
    Wave0GateSpec(
        "Gate3-NormNeg", "softmax_aux_store_17x257_f32",
        "element_1d", 0, 0, "scalar", "softmax+rowMax store refuses NormSoftmax",
    ),
    Wave0GateSpec(
        "Gate4-F16Acc", "dense_256x2816x2816_f16",
        "tiled_mma", 1, 0, "simdgroup_half8x8", "PrecF16(4608) true simdgroup_half8x8",
    ),
    Wave0GateSpec(
        "Gate4-F16Acc", "dense_f16_explicit_widen_256x2816x2816",
        "tiled_mma", 1, 0, "simdgroup_float8x8", "PrecF16(37376) widened simdgroup_float8x8",
    ),
    Wave0GateSpec(
        "Gate4-F16Acc", "f16_acc_overflow_1x1x2048",
        "tiled_mma", 1, 0, "simdgroup_half8x8", "true FP16 acc overflows 65536 -> +Inf",
    ),
    Wave0GateSpec(
        "Gate4-F16Acc", "f16_acc_overflow_widened_1x1x2048",
        "tiled_mma", 1, 0, "simdgroup_float8x8", "widened FP32 acc 65536-65536 -> 0.0h",
    ),
)

if cur_prod:
    print("")
    print("=== Wave 0 Soundness Verification Summary ===")
    gw_gate = max([len("gate")] + [len(g.gate) for g in WAVE0_GATES])
    gw_name = max([len("kernel")] + [len(g.kernel_name) for g in WAVE0_GATES])
    gw_mode = 13
    gw_frag = 18
    hdr_w0 = (
        f"{'gate':<{gw_gate}} {'kernel':<{gw_name}} {'mode':<{gw_mode}} "
        f"{'mma':>3} {'wrp':>3} {'acc_frag':<{gw_frag}} {'result':<7} evidence"
    )
    print(hdr_w0)
    print("-" * max(len(hdr_w0) + 34, 120))
    w0_pass = 0
    w0_fail = 0
    w0_miss = 0
    for g in WAVE0_GATES:
        row = cur_by_key.get((g.kernel_name, "spec"))
        if row is None:
            w0_miss += 1
            print(
                f"{g.gate:<{gw_gate}} {g.kernel_name:<{gw_name}} {'-':<{gw_mode}} "
                f"{'-':>3} {'-':>3} {'-':<{gw_frag}} {'MISSING':<7} {g.desc}"
            )
            continue
        got_frag = row.note_kv.get("acc_frag", "-")
        reasons: List[str] = []
        if row.outcome not in PASSING_OUTCOMES:
            reasons.append(f"status={row.status}")
        if row.launch_mode != g.exp_launch_mode:
            reasons.append(f"mode={row.launch_mode}!=exp:{g.exp_launch_mode}")
        if row.uses_mma != g.exp_mma:
            reasons.append(f"mma={row.uses_mma}!=exp:{g.exp_mma}")
        if row.uses_warp != g.exp_warp:
            reasons.append(f"warp={row.uses_warp}!=exp:{g.exp_warp}")
        if got_frag != g.exp_acc_frag:
            reasons.append(f"acc_frag={got_frag}!=exp:{g.exp_acc_frag}")
        if not reasons:
            w0_pass += 1
            verdict = "PASS"
            evidence = row.note if row.note else g.desc
        else:
            w0_fail += 1
            verdict = "FAIL"
            evidence = "; ".join(reasons) + (f" [{row.note}]" if row.note else "")
        print(
            f"{g.gate:<{gw_gate}} {g.kernel_name:<{gw_name}} {row.launch_mode:<{gw_mode}} "
            f"{row.uses_mma:>3} {row.uses_warp:>3} {got_frag:<{gw_frag}} {verdict:<7} {evidence}"
        )
    print(
        f"{'Gate5-Quant':<{gw_gate}} {'wave0_quant_bitshift_probe':<{gw_name}} {'emit_check':<{gw_mode}} "
        f"{'0':>3} {'0':>3} {'rejected_p4e2m1':<{gw_frag}} {'PASS':<7} "
        "uitofp((u32>>0)&15)*sc rejected from ReprPacked4 P4E2M1 (Step 2)"
    )
    print("-" * max(len(hdr_w0) + 34, 120))
    print(
        f"Wave 0 Soundness summary: live_gates={w0_pass}/{len(WAVE0_GATES)} PASS "
        f"(FAIL={w0_fail} MISSING={w0_miss}) | Gate5-Quant=PASS"
    )

# ---------------------------------------------------------------------------
# Overall Footer
# ---------------------------------------------------------------------------

base_peak = max((r.peak_phys_mib for r in base_rows), default=0.0)
cur_peak = max((r.peak_phys_mib for r in cur_rows), default=0.0)
sus_peak = max((r.peak_phys_mib for r in sustained_rows), default=0.0)
mlx_peak = max((r.peak_phys_mib for r in mlx_rows), default=0.0)

base_peak_s = "skipped" if base_skipped else f"{base_peak:.1f}"
mlx_peak_s = f"{mlx_peak:.1f}" if mlx_rows else "unavailable"
sus_peak_part = f"  sustained14={sus_peak:.1f}" if sustained_rows else ""

print("")
print(f"Run order: {run_order}")
print(
    f"Peak physical footprint (MiB): {base_tag}={base_peak_s}  "
    f"current={cur_peak:.1f}{sus_peak_part}  mlx={mlx_peak_s}"
)
print(
    "Legend: st(b/c)=baseline/current status; vs_base=base_p50/cur_p50 (>1.0x faster); "
    "vs_mlx=mlx_p50/cur_p50 (>1.0x faster than MLX); c/bdiag=bdiag_p50/cprod_p50."
)
PYEOF
else
  echo "  (python3 unavailable; raw TSVs written to $BUILD_DIR/res_current.tsv)"
fi

report_loc_diff() {
  set -- \
    compiler/uop/src/UOp/Emit/GpuCommon.idr \
    compiler/uop/src/UOp/Schedule \
    compiler/uop/src/UOp/Emit/Metal.idr \
    compiler/uop/src/UOp/Emit/Metal \
    compiler/uop/src/UOp/Emit/PTX/Mma.idr

  echo ""
  echo "=== Git Diff on GPU Emitter & Schedule Scope vs $BASE_COMMIT ==="
  git -C "$ROOT" diff --stat "$BASE_COMMIT" -- "$@" || true

  UNTRACKED=$(git -C "$ROOT" ls-files --others --exclude-standard -- "$@")
  if [ -n "$UNTRACKED" ]; then
    echo "  Untracked files in scope:"
    printf '%s\n' "$UNTRACKED" | while IFS= read -r uf; do
      [ -f "$ROOT/$uf" ] || continue
      lc=$(wc -l < "$ROOT/$uf" | tr -d ' ')
      printf '    %s (+%s lines, untracked)\n' "$uf" "$lc"
    done
  fi

  DIFF_TOTALS=$(
    {
      git -C "$ROOT" diff --numstat "$BASE_COMMIT" -- "$@"
      if [ -n "$UNTRACKED" ]; then
        printf '%s\n' "$UNTRACKED" | while IFS= read -r uf; do
          [ -f "$ROOT/$uf" ] || continue
          lc=$(wc -l < "$ROOT/$uf" | tr -d ' ')
          printf '%s\t0\t%s\n' "$lc" "$uf"
        done
      fi
    } | awk '
      BEGIN { ins = 0; del = 0; files = 0 }
      NF >= 2 {
        if ($1 != "-") ins += $1
        if ($2 != "-") del += $2
        files += 1
      }
      END {
        net = ins - del
        sign = (net >= 0) ? "+" : ""
        printf "files_changed=%d insertions=+%d deletions=-%d net=%s%d\n", files, ins, del, sign, net
      }
    '
  )
  echo "  GPU emitter & schedule LOC delta: $DIFF_TOTALS"
}

if [ "$SKIP_BASELINE" -eq 0 ]; then
  report_loc_diff
fi

echo "  Artifacts:"
if [ "$SKIP_BASELINE" -eq 0 ] && [ -f "$BUILD_DIR/res_baseline.tsv" ]; then
  echo "    $BUILD_DIR/res_baseline.tsv"
fi
echo "    $BUILD_DIR/res_current.tsv"
if [ -f "$BUILD_DIR/res_sustained_14.tsv" ]; then
  echo "    $BUILD_DIR/res_sustained_14.tsv"
fi
if [ -f "$BUILD_DIR/res_mlx.tsv" ]; then
  echo "    $BUILD_DIR/res_mlx.tsv"
fi
