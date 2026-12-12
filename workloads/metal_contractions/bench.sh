#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# End-to-end Metal 3.2 contraction verification & benchmark orchestrator:
#   1. Compile Metal 3.2 runners (`runner` for current, `runner_baseline` from BASE_COMMIT)
#   2. Build & run `EmitContractions.idr` against current worktree -> build/current/
#   3. Stage untouched BASE_COMMIT (01e3f67) UOp + workload -> build/baseline_01e3f67/
#   4. Execute & verify first GPU target (baseline_01e3f67, or current with --rotate)
#   5. Execute & verify second GPU target (current, or baseline_01e3f67 with --rotate)
#   6. Execute matched MLX Metal GPU baseline (`mlx_baseline.py`)
#   7. Print 3-category comparison summary + exact GPU emitter/schedule git LOC diff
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
  "/Users/bjorn/.gemini/antigravity/brain/d086921c-d645-441e-9e68-3d49f36c4a76/scratch/venv/bin/python" \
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
  clang++ -O2 -std=c++20 -fobjc-arc -Wall -Wextra \
    -framework Metal -framework Foundation \
    "$1" -o "$2"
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
  "$BUILD_DIR/runner" "$BUILD_DIR/current/manifest.tsv" current \
    --warmups "$WARMUPS" --runs "$RUNS" --tsv-out "$BUILD_DIR/res_current.tsv"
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
    "$BASE_TAG" \
    "$RUN_ORDER" << 'PYEOF'
from __future__ import annotations

import csv
import dataclasses
from enum import Enum
import os
import sys
from typing import Dict, List, Optional, Sequence, Tuple

base_path, cur_path, mlx_path, base_tag, run_order = sys.argv[1:6]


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
    "FAIL": "FAIL",
    "COMPILE_FAIL": "CFAIL",
    "RUNTIME_FAIL": "RFAIL",
    "EMIT_ONLY": "EMIT",
    "EMIT_ONLY_FAIL": "EFAIL",
}

KIND_NORM: Dict[str, str] = {
    "dense_exact": "dense",
    "softmax_strict": "softmax",
    "row_sum_strict": "row_sum",
}

ZERO_K_KINDS = frozenset({"geglu", "softmax", "vocab_online", "row_sum"})
CONTRACTION_KINDS = frozenset({
    "dense",
    "dense_exact",
    "dense_bt",
    "gateup_geglu_fused",
    "gateup_geglu_fused_bt",
    "gateup_bad_const",
})
PASSING_OUTCOMES = frozenset({RowOutcome.PASS_TIMED, RowOutcome.PASS_EMPTY, RowOutcome.PASS_ZERO_MS})
FAILING_OUTCOMES = frozenset({RowOutcome.FAIL_TIMED, RowOutcome.ERR})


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
    note: str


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
        note=note,
    )


def load_tsv(path: str) -> List[BenchRow]:
    if not path or not os.path.exists(path):
        return []
    with open(path, "r", encoding="utf-8") as f:
        return [parse_row(r) for r in csv.DictReader(f, delimiter="\t")]


base_rows = load_tsv(base_path)
cur_rows = load_tsv(cur_path)
mlx_rows = load_tsv(mlx_path)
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


def fmt_ratio(num: Optional[BenchRow], den: Optional[BenchRow]) -> str:
    if num is not None and den is not None:
        if num.outcome is RowOutcome.PASS_TIMED and den.outcome is RowOutcome.PASS_TIMED:
            return f"{num.p50_ms / den.p50_ms:.2f}x"
    return "-"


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

# ---------------------------------------------------------------------------
# Overall Footer
# ---------------------------------------------------------------------------

base_peak = max((r.peak_phys_mib for r in base_rows), default=0.0)
cur_peak = max((r.peak_phys_mib for r in cur_rows), default=0.0)
mlx_peak = max((r.peak_phys_mib for r in mlx_rows), default=0.0)

base_peak_s = "skipped" if base_skipped else f"{base_peak:.1f}"
mlx_peak_s = f"{mlx_peak:.1f}" if mlx_rows else "unavailable"

print("")
print(f"Run order: {run_order}")
print(
    f"Peak physical footprint (MiB): {base_tag}={base_peak_s}  "
    f"current={cur_peak:.1f}  mlx={mlx_peak_s}"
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

report_loc_diff

echo "  Artifacts:"
if [ "$SKIP_BASELINE" -eq 0 ] && [ -f "$BUILD_DIR/res_baseline.tsv" ]; then
  echo "    $BUILD_DIR/res_baseline.tsv"
fi
echo "    $BUILD_DIR/res_current.tsv"
if [ -f "$BUILD_DIR/res_mlx.tsv" ]; then
  echo "    $BUILD_DIR/res_mlx.tsv"
fi
