#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
#
# Standalone PTX (sm_86) & TPU StableHLO production artifact generator and
# contract/tool verifier. Runnable from repository root:
#   timeout 600 sh workloads/ptx_tpu_codegen/emit.sh
#
# Builds ONLY the 33-module UOp emitter subset (bypassing broken unrelated
# tests) into an isolated build tree under workloads/ptx_tpu_codegen/build/,
# emits real verified UOp FnGraphs for all 4 production workloads, runs
# independent ISA/MLIR contract checks, and invokes ptxas / stablehlo-opt /
# mlir-opt when installed on the host.
set -eu

REPO_ROOT="$(pwd)"
WORK_DIR="${REPO_ROOT}/workloads/ptx_tpu_codegen"
BUILD_ROOT="${WORK_DIR}/build"
PKG_PREFIX="${BUILD_ROOT}/pkg"
OUT_DIR="${OUT_DIR:-${BUILD_ROOT}/out}"

STOCK="${REPO_ROOT}/.toolchain/idris2"
CHEZ_BIN="${REPO_ROOT}/.toolchain/chez/bin/scheme"
IDRIS2_BIN="${STOCK}/bin/idris2"

if [ ! -x "${IDRIS2_BIN}" ] || [ ! -x "${CHEZ_BIN}" ]; then
  echo "error: pinned toolchain missing (.toolchain/idris2 or .toolchain/chez)" >&2
  exit 2
fi

VERSION="$(awk '$1=="version" {print $3; exit}' "${STOCK}/src/libs/prelude/prelude.ipkg")"
API="idris2-${VERSION}"
PRIV_PKG_DIR="${PKG_PREFIX}/${API}"
if devices=$(cd "${REPO_ROOT}/build/hosted/devices" 2>/dev/null && pwd -P); then
  HOST_PKG_DIR="${devices}/host/${API}"
else
  HOST_PKG_DIR="${PRIV_PKG_DIR}"
fi

mkdir -p "${BUILD_ROOT}/uop-subset" "${BUILD_ROOT}/gen" "${PRIV_PKG_DIR}" "${OUT_DIR}"
rm -f "${OUT_DIR}"/*.ptx "${OUT_DIR}"/*.ptx.o "${OUT_DIR}"/*.mlir "${OUT_DIR}"/*.refusal.txt "${OUT_DIR}"/*.log "${OUT_DIR}/manifest.tsv"

now_sec() {
  date +%s
}

run_idris() {
  CHEZ="${CHEZ_BIN}" \
  PATH="${REPO_ROOT}/.toolchain/chez/bin:${PATH}" \
  IDRIS2_PREFIX="${PKG_PREFIX}" \
  IDRIS2_DATA="${STOCK}/${API}/support" \
  IDRIS2_LIBS="${STOCK}/${API}/lib" \
  IDRIS2_PACKAGE_PATH="${PRIV_PKG_DIR}:${HOST_PKG_DIR}:${STOCK}/${API}" \
  "${IDRIS2_BIN}" --quiet "$@"
}

# 1. Ensure idris-linear and idris-array exist (reuse device packages if
#    present; otherwise install into our private build/pkg prefix).
T0="$(now_sec)"
if [ ! -f "${HOST_PKG_DIR}/idris-linear-0.1.0/idris-linear.ipkg" ] && \
   [ ! -f "${PRIV_PKG_DIR}/idris-linear-0.1.0/idris-linear.ipkg" ]; then
  echo "[step 1/4] Installing idris-linear into private prefix..."
  (cd "${REPO_ROOT}/libs/idris-linear" && run_idris --build-dir "${BUILD_ROOT}/idris-linear" --install idris-linear.ipkg)
fi
if [ ! -f "${HOST_PKG_DIR}/idris-array-0.1.0/idris-array.ipkg" ] && \
   [ ! -f "${PRIV_PKG_DIR}/idris-array-0.1.0/idris-array.ipkg" ]; then
  echo "[step 1/4] Installing idris-array into private prefix..."
  (cd "${REPO_ROOT}/libs/idris-array" && run_idris --build-dir "${BUILD_ROOT}/idris-array" --install idris-array.ipkg)
fi

# 2. Build & install the 33-module UOp PTX/StableHLO subset (--total).
echo "[step 1/4] Building & installing uop-emit-subset (33 modules, --total)..."
T1="$(now_sec)"
if ! (cd "${WORK_DIR}" && run_idris --build-dir "${BUILD_ROOT}/uop-subset" --install uop-emit-subset.ipkg) >"${BUILD_ROOT}/uop-subset.log" 2>&1; then
  cat "${BUILD_ROOT}/uop-subset.log" >&2
  exit 1
fi
T2="$(now_sec)"
echo "  uop-emit-subset built & installed in $((T2 - T1))s"

# 3. Build the standalone artifact generator + contract checker (--total).
echo "[step 2/4] Building ptx-tpu-codegen (--total)..."
(cd "${WORK_DIR}" && run_idris --build-dir "${BUILD_ROOT}/gen" --build ptx-tpu-codegen.ipkg)
T3="$(now_sec)"
echo "  ptx-tpu-codegen built in $((T3 - T2))s"

# 4. Run generator to verify all FnGraphs, emit artifacts, and run contracts.
echo "[step 3/4] Running artifact generator & independent contract checks..."
GEN_RC=0
PATH="${REPO_ROOT}/.toolchain/chez/bin:${PATH}" \
  "${BUILD_ROOT}/gen/exec/ptx-tpu-codegen" "${OUT_DIR}" || GEN_RC=$?
T4="$(now_sec)"
echo "  generation & contract checks finished in $((T4 - T3))s (exit=${GEN_RC})"

# 5. External assembler / MLIR verifier checks (report UNAVAILABLE honestly).
echo ""
echo "[step 4/4] External tool verification & evidence separation"
PTX_COUNT=0
MLIR_COUNT=0
for f in "${OUT_DIR}"/*.ptx; do
  [ -f "${f}" ] && PTX_COUNT=$((PTX_COUNT + 1))
done
for f in "${OUT_DIR}"/*.mlir; do
  [ -f "${f}" ] && MLIR_COUNT=$((MLIR_COUNT + 1))
done
echo "  Emitted artifacts: ${PTX_COUNT} .ptx files, ${MLIR_COUNT} .mlir files in ${OUT_DIR}"

PTXAS_STATUS="UNAVAILABLE"
PTXAS_FAILS=0
if PTXAS_BIN="$(command -v ptxas 2>/dev/null)"; then
  PTXAS_VER="$("${PTXAS_BIN}" --version 2>&1 | tail -n 1 || true)"
  echo "  ptxas: ${PTXAS_BIN} (${PTXAS_VER})"
  PTXAS_PASS=0
  for f in "${OUT_DIR}"/*.ptx; do
    [ -f "${f}" ] || continue
    base="$(basename "${f}")"
    if "${PTXAS_BIN}" --gpu-name=sm_86 -c "${f}" -o "${f}.o" >"${f}.ptxas.log" 2>&1; then
      PTXAS_PASS=$((PTXAS_PASS + 1))
    else
      PTXAS_FAILS=$((PTXAS_FAILS + 1))
      echo "    [ptxas FAIL] ${base}: $(head -n 3 "${f}.ptxas.log" | tr '\n' ' ')"
    fi
  done
  PTXAS_STATUS="ASSEMBLED ${PTXAS_PASS}/${PTX_COUNT} (fails=${PTXAS_FAILS})"
else
  echo "  ptxas: UNAVAILABLE (command -v ptxas exited non-zero on $(uname -s)/$(uname -m))"
fi

SHLO_OPT_STATUS="UNAVAILABLE"
SHLO_FAILS=0
if SHLO_BIN="$(command -v stablehlo-opt 2>/dev/null)"; then
  SHLO_VER="$("${SHLO_BIN}" --version 2>&1 | head -n 1 || true)"
  echo "  stablehlo-opt: ${SHLO_BIN} (${SHLO_VER})"
  SHLO_PASS=0
  for f in "${OUT_DIR}"/*.mlir; do
    [ -f "${f}" ] || continue
    base="$(basename "${f}")"
    if "${SHLO_BIN}" --verify-diagnostics "${f}" >/dev/null 2>"${f}.shlo.log"; then
      SHLO_PASS=$((SHLO_PASS + 1))
    else
      SHLO_FAILS=$((SHLO_FAILS + 1))
      echo "    [stablehlo-opt FAIL] ${base}: $(head -n 3 "${f}.shlo.log" | tr '\n' ' ')"
    fi
  done
  SHLO_OPT_STATUS="VERIFIED ${SHLO_PASS}/${MLIR_COUNT} (fails=${SHLO_FAILS})"
elif MLIR_BIN="$(command -v mlir-opt 2>/dev/null)"; then
  MLIR_VER="$("${MLIR_BIN}" --version 2>&1 | head -n 1 || true)"
  echo "  stablehlo-opt: UNAVAILABLE; mlir-opt: ${MLIR_BIN} (${MLIR_VER})"
  SHLO_PASS=0
  for f in "${OUT_DIR}"/*.mlir; do
    [ -f "${f}" ] || continue
    base="$(basename "${f}")"
    if "${MLIR_BIN}" --allow-unregistered-dialect "${f}" >/dev/null 2>"${f}.mlir.log"; then
      SHLO_PASS=$((SHLO_PASS + 1))
    else
      SHLO_FAILS=$((SHLO_FAILS + 1))
      echo "    [mlir-opt FAIL] ${base}: $(head -n 3 "${f}.mlir.log" | tr '\n' ' ')"
    fi
  done
  SHLO_OPT_STATUS="MLIR-PARSED ${SHLO_PASS}/${MLIR_COUNT} (fails=${SHLO_FAILS})"
else
  echo "  stablehlo-opt: UNAVAILABLE (command -v stablehlo-opt exited non-zero)"
  echo "  mlir-opt:      UNAVAILABLE (command -v mlir-opt exited non-zero)"
fi

T5="$(now_sec)"
echo ""
echo "=== Evidence Matrix ==="
echo "  1. Emitted:            ${PTX_COUNT} .ptx, ${MLIR_COUNT} .mlir (+ refusal logs in ${OUT_DIR})"
echo "  2. Contract-verified:  $(if [ "${GEN_RC}" -eq 0 ]; then echo 'PASS (all UOp + PTX + StableHLO contracts)'; else echo 'FAIL (see contract diagnostics above)'; fi)"
echo "  3. External assembled: ptxas=${PTXAS_STATUS}; stablehlo-opt/mlir-opt=${SHLO_OPT_STATUS}"
echo "  4. Hardware-executed:  NOT EXECUTED (compile/emit/verify-only host: $(uname -s) $(uname -m))"
echo "  Total wall time:       $((T5 - T0))s (subset=$((T2 - T1))s, gen=$((T3 - T2))s, emit=$((T4 - T3))s, ext=$((T5 - T4))s)"

if [ "${GEN_RC}" -ne 0 ] || [ "${PTXAS_FAILS}" -ne 0 ] || [ "${SHLO_FAILS}" -ne 0 ]; then
  exit 1
fi
