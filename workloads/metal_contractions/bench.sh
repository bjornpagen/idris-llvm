#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# End-to-end Metal 3.2 contraction verification & benchmark orchestrator:
#   1. Compile Objective-C++ Metal 3.2 runner (`runner.mm`)
#   2. Build & run `EmitContractions.idr` against current worktree -> build/current/
#   3. Overlay exact base commit 11f6b7f's UOp/Emit/Metal* -> build/baseline_11f6b7f/
#   4. Execute & verify baseline_11f6b7f on Apple Silicon GPU
#   5. Execute & verify current on Apple Silicon GPU
#   6. Execute matched MLX Metal GPU baseline (`mlx_baseline.py`)
#   7. Print unified current vs baseline_11f6b7f vs MLX comparison + git LOC diff
set -eu

BASE_COMMIT="11f6b7f3e9b7347d5154e1e8d15d757360d512aa"
WARMUPS="${WARMUPS:-10}"
RUNS="${RUNS:-50}"

while [ $# -gt 0 ]; do
  case "$1" in
    --warmups)
      [ $# -ge 2 ] || { echo "bench.sh: --warmups requires an argument" >&2; exit 2; }
      WARMUPS="$2"; shift 2 ;;
    --runs)
      [ $# -ge 2 ] || { echo "bench.sh: --runs requires an argument" >&2; exit 2; }
      RUNS="$2"; shift 2 ;;
    -h|--help)
      echo "Usage: sh workloads/metal_contractions/bench.sh [--warmups 10] [--runs 50]"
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
# 3. Clean Workspace Setup & Trap for Temporary Overlay Staging Dirs
# ---------------------------------------------------------------------------

mkdir -p "$BUILD_DIR"
CUR_SRC="$BUILD_DIR/current_src"
BASE_SRC="$BUILD_DIR/base_11f6b7f_src"

cleanup() {
  rm -rf "$CUR_SRC" "$BASE_SRC"
}
trap cleanup EXIT INT TERM

echo "=== metal_contractions bench.sh ==="
echo "  ROOT       : $ROOT"
echo "  TOOLCHAIN  : $TOOLCHAIN ($IDRIS_API)"
echo "  BASE_COMMIT: $BASE_COMMIT"
echo "  MLX_PYTHON : ${MLX_PY:-<unavailable>}"
echo "  TIMING     : warmups=$WARMUPS runs=$RUNS"

# ---------------------------------------------------------------------------
# Step 1: Compile Objective-C++ Metal 3.2 Runner
# ---------------------------------------------------------------------------

echo ""
echo "[1/7] Compiling Metal 3.2 runner..."
clang++ -O2 -std=c++20 -fobjc-arc -Wall -Wextra \
  -framework Metal -framework Foundation \
  "$WORK_DIR/runner.mm" -o "$BUILD_DIR/runner"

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

  rm -rf "$_out_dir"
  mkdir -p "$_ttc_dir" "$_exec_dir" "$_out_dir"
  # Drop stale Metal/EmitContractions TTCs so every emission matches exact sources.
  rm -rf "$_ttc_dir/ttc/UOp/Emit/Metal" "$_ttc_dir/ttc/UOp/Emit/Metal.ttc" "$_ttc_dir/ttc/UOp/Emit/Metal.ttm" \
         "$_ttc_dir/ttc/EmitContractions.ttc" "$_ttc_dir/ttc/EmitContractions.ttm"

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
# Step 3: Build & Run EmitContractions.idr Against Exact 11f6b7f Metal Emitter
# ---------------------------------------------------------------------------

echo ""
echo "[3/7] Emitting Metal shaders for baseline_11f6b7f ($BASE_COMMIT)..."
if ! git -C "$ROOT" cat-file -e "${BASE_COMMIT}^{commit}" 2>/dev/null; then
  echo "bench.sh: fatal: base commit $BASE_COMMIT not found in git repository" >&2
  exit 1
fi

rm -rf "$BASE_SRC"
mkdir -p "$BASE_SRC/UOp/Emit/Metal"
for entry in "$ROOT/compiler/uop/src/UOp"/*; do
  base=$(basename -- "$entry")
  if [ "$base" != "Emit" ]; then
    ln -s "$entry" "$BASE_SRC/UOp/$base"
  fi
done
for entry in "$ROOT/compiler/uop/src/UOp/Emit"/*; do
  base=$(basename -- "$entry")
  if [ "$base" != "Metal.idr" ] && [ "$base" != "Metal" ]; then
    ln -s "$entry" "$BASE_SRC/UOp/Emit/$base"
  fi
done

git -C "$ROOT" ls-tree -r --name-only "$BASE_COMMIT" -- \
  compiler/uop/src/UOp/Emit/Metal.idr compiler/uop/src/UOp/Emit/Metal | \
while IFS= read -r relpath; do
  subpath=${relpath#compiler/uop/src/}
  mkdir -p "$BASE_SRC/$(dirname -- "$subpath")"
  git -C "$ROOT" show "$BASE_COMMIT:$relpath" > "$BASE_SRC/$subpath"
done
ln -s "$WORK_DIR/EmitContractions.idr" "$BASE_SRC/EmitContractions.idr"

build_and_emit "baseline" "$BASE_SRC" "$BUILD_DIR/ttc_baseline" "$BUILD_DIR/exec_baseline" "$BUILD_DIR/baseline_11f6b7f"

# ---------------------------------------------------------------------------
# Step 4: Execute & Verify baseline_11f6b7f on Apple Silicon Metal 3.2
# ---------------------------------------------------------------------------

echo ""
echo "[4/7] Running Metal 3.2 harness on baseline_11f6b7f..."
"$BUILD_DIR/runner" "$BUILD_DIR/baseline_11f6b7f/manifest.tsv" baseline_11f6b7f \
  --warmups "$WARMUPS" --runs "$RUNS" --tsv-out "$BUILD_DIR/res_baseline.tsv"

# ---------------------------------------------------------------------------
# Step 5: Execute & Verify current on Apple Silicon Metal 3.2
# ---------------------------------------------------------------------------

echo ""
echo "[5/7] Running Metal 3.2 harness on current..."
"$BUILD_DIR/runner" "$BUILD_DIR/current/manifest.tsv" current \
  --warmups "$WARMUPS" --runs "$RUNS" --tsv-out "$BUILD_DIR/res_current.tsv"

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
# Step 7: Unified Comparison Summary & Exact UOp/Emit/Metal* Git LOC Diff
# ---------------------------------------------------------------------------

echo ""
echo "[7/7] Unified Summary (current vs baseline_11f6b7f vs MLX) & Metal Emitter LOC Diff"

if [ -n "$REPORT_PY" ]; then
  "$REPORT_PY" - "$BUILD_DIR/res_baseline.tsv" "$BUILD_DIR/res_current.tsv" "$BUILD_DIR/res_mlx.tsv" << 'PYEOF'
import csv
import os
import sys

base_path, cur_path, mlx_path = sys.argv[1], sys.argv[2], sys.argv[3]

def load_tsv(path):
    if not path or not os.path.exists(path):
        return []
    with open(path, "r", encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))

base_rows = load_tsv(base_path)
cur_rows = load_tsv(cur_path)
mlx_rows = load_tsv(mlx_path)

base_by_name = {(r["name"], r["variant"]): r for r in base_rows}

def norm_kind(k):
    return "dense" if k == "dense_exact" else k

def norm_k(k, kval):
    return "0" if k in ("geglu", "softmax", "vocab_online") else kval

mlx_exact = {}
mlx_by_in = {}
for r in mlx_rows:
    if r.get("variant", "spec") != "spec":
        continue
    k = r["kind"]
    nk = norm_k(k, r["K"])
    mlx_exact[(k, r["in_ty"], r["out_ty"], r["M"], r["N"], nk)] = r
    mlx_by_in.setdefault((k, r["in_ty"], r["M"], r["N"], nk), r)

def lookup_mlx(r):
    k = norm_kind(r["kind"])
    nk = norm_k(k, r["K"])
    hit = mlx_exact.get((k, r["in_ty"], r["out_ty"], r["M"], r["N"], nk))
    if hit is not None:
        return hit, ""
    hit = mlx_by_in.get((k, r["in_ty"], r["M"], r["N"], nk))
    if hit is not None:
        return hit, f"({hit['out_ty']})"
    return None, ""

def fval(r, col):
    try:
        return float(r[col])
    except Exception:
        return 0.0

def is_contraction(k):
    return k in ("dense", "dense_exact", "gateup_geglu_fused")

def fmt_perf(r):
    if r["status"] != "PASS":
        return "INVALID" if r["status"] == "FAIL" else "-"
    if is_contraction(r["kind"]):
        return f"{fval(r, 'tflops'):.2f} TF"
    return f"{fval(r, 'gbps'):.1f} GB"

print("")
print(
    f"{'name':<50} {'geom(cur)':<14} {'st(b/c)':<11} "
    f"{'base_p50':>8} {'cur_p50':>8} {'cur_p95':>8} {'mlx_p50':>8} "
    f"{'cur_perf':>10} {'mlx_perf':>10} {'vs_base':>8} {'vs_mlx':>8} "
    f"{'maxAbs(c)':>10} {'relL2(c)':>10}"
)
print("-" * 176)

base_peak = 0.0
cur_peak = 0.0
mlx_peak = 0.0
for r in base_rows:
    base_peak = max(base_peak, fval(r, "peak_phys_mib"))
for r in cur_rows:
    cur_peak = max(cur_peak, fval(r, "peak_phys_mib"))
for r in mlx_rows:
    mlx_peak = max(mlx_peak, fval(r, "peak_phys_mib"))

# Union of (name, variant) preserving current order then any baseline-only rows (e.g. __1tg_per_row).
ordered_keys = []
seen = set()
for r in cur_rows:
    key = (r["name"], r["variant"])
    if key not in seen:
        seen.add(key)
        ordered_keys.append(key)
for r in base_rows:
    key = (r["name"], r["variant"])
    if key not in seen:
        seen.add(key)
        ordered_keys.append(key)

cur_by_name = {(r["name"], r["variant"]): r for r in cur_rows}

short_st = {
    "PASS": "PASS",
    "FAIL": "FAIL",
    "COMPILE_FAIL": "CFAIL",
    "RUNTIME_FAIL": "RFAIL",
    "EMIT_ONLY": "EMIT",
    "EMIT_ONLY_FAIL": "EFAIL",
}

for key in ordered_keys:
    c = cur_by_name.get(key)
    b = base_by_name.get(key)
    ref = c or b
    nm = ref["name"]
    if len(nm) > 49:
        nm = nm[:49]
    geom = f"{ref['gridX']}x{ref['gridY']}/{ref['blockX']}x{ref['blockY']}"
    st_b = short_st.get(b["status"], "-") if b else "-"
    st_c = short_st.get(c["status"], "-") if c else "-"
    st_pair = f"{st_b}/{st_c}"

    b_ran = b is not None and b["status"] in ("PASS", "FAIL") and fval(b, "p50_ms") > 0
    c_ran = c is not None and c["status"] in ("PASS", "FAIL") and fval(c, "p50_ms") > 0
    b_pass = b is not None and b["status"] == "PASS" and fval(b, "p50_ms") > 0
    c_pass = c is not None and c["status"] == "PASS" and fval(c, "p50_ms") > 0

    b_p50_s = f"{fval(b, 'p50_ms'):.3f}" if b_ran else "-"
    c_p50_s = f"{fval(c, 'p50_ms'):.3f}" if c_ran else "-"
    c_p95_s = f"{fval(c, 'p95_ms'):.3f}" if c_ran else "-"
    c_perf_s = fmt_perf(c) if c_ran else "-"

    mx_row, _ = lookup_mlx(ref)
    mx_ok = mx_row is not None and mx_row["status"] == "PASS" and fval(mx_row, "p50_ms") > 0
    mx_p50_s = f"{fval(mx_row, 'p50_ms'):.3f}" if mx_ok else "-"
    mx_perf_s = fmt_perf(mx_row) if mx_ok else "-"

    if b_pass and c_pass:
        vs_base_s = f"{fval(b, 'p50_ms') / fval(c, 'p50_ms'):.2f}x"
    elif (b is not None and b["status"] in ("FAIL", "COMPILE_FAIL", "RUNTIME_FAIL")) and c_pass:
        vs_base_s = "FIXED"
    elif b_pass and (c is not None and c["status"] in ("FAIL", "COMPILE_FAIL", "RUNTIME_FAIL")):
        vs_base_s = "REGR!"
    else:
        vs_base_s = "-"
    vs_mlx_s = f"{fval(mx_row, 'p50_ms') / fval(c, 'p50_ms'):.2f}x" if (mx_ok and c_pass) else "-"

    max_abs_s = f"{fval(c, 'max_abs_err'):.2e}" if c_ran else "-"
    rel_l2_s = f"{fval(c, 'rel_l2_err'):.2e}" if c_ran else "-"

    print(
        f"{nm:<50} {geom:<14} {st_pair:<11} "
        f"{b_p50_s:>8} {c_p50_s:>8} {c_p95_s:>8} {mx_p50_s:>8} "
        f"{c_perf_s:>10} {mx_perf_s:>10} {vs_base_s:>8} {vs_mlx_s:>8} "
        f"{max_abs_s:>10} {rel_l2_s:>10}"
    )

print("-" * 176)
print(
    f"Peak physical footprint (MiB): baseline_11f6b7f={base_peak:.1f}  "
    f"current={cur_peak:.1f}  mlx={mlx_peak:.1f}"
)
print(
    "Legend: st(b/c)=baseline/current status; vs_base=base_p50/cur_p50 (>1.0x faster); "
    "vs_mlx=mlx_p50/cur_p50 (>1.0x faster than MLX)."
)
PYEOF
else
  echo "  (python3 unavailable; raw TSVs written to $BUILD_DIR/res_baseline.tsv and $BUILD_DIR/res_current.tsv)"
fi

echo ""
echo "=== Git Diff on compiler/uop/src/UOp/Emit/Metal* vs $BASE_COMMIT ==="
git -C "$ROOT" diff --stat "$BASE_COMMIT" -- \
  compiler/uop/src/UOp/Emit/Metal.idr compiler/uop/src/UOp/Emit/Metal || true

DIFF_TOTALS=$(
  {
    git -C "$ROOT" diff --numstat "$BASE_COMMIT" -- \
      compiler/uop/src/UOp/Emit/Metal.idr compiler/uop/src/UOp/Emit/Metal
    git -C "$ROOT" ls-files --others --exclude-standard -- \
      compiler/uop/src/UOp/Emit/Metal.idr compiler/uop/src/UOp/Emit/Metal | \
    while IFS= read -r uf; do
      [ -f "$ROOT/$uf" ] || continue
      lc=$(wc -l < "$ROOT/$uf" | tr -d ' ')
      printf '%s\t0\t%s\n' "$lc" "$uf"
    done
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
echo "  Metal emitter LOC delta: $DIFF_TOTALS"
echo "  Artifacts:"
echo "    $BUILD_DIR/res_baseline.tsv"
echo "    $BUILD_DIR/res_current.tsv"
if [ -f "$BUILD_DIR/res_mlx.tsv" ]; then
  echo "    $BUILD_DIR/res_mlx.tsv"
fi
