#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Standalone PTX (sm_86) & TPU StableHLO/Mosaic artifact generator and verifier.
set -eu

REPO_ROOT="${REPO_ROOT:-$(cd "$(dirname "$0")/../.." && pwd -P)}"
WORK_DIR="${WORK_DIR:-${REPO_ROOT}/workloads/ptx_tpu_codegen}"
BUILD_ROOT="${BUILD_ROOT:-${WORK_DIR}/build}"

STOCK="${REPO_ROOT}/.toolchain/idris2"
CHEZ_BIN="${REPO_ROOT}/.toolchain/chez/bin/scheme"
IDRIS2_BIN="${STOCK}/bin/idris2"
if [ ! -x "${IDRIS2_BIN}" ] || [ ! -x "${CHEZ_BIN}" ]; then
  echo "error: pinned toolchain missing (.toolchain/idris2 or .toolchain/chez)" >&2
  exit 2
fi

VERSION="$(awk '$1=="version" {print $3; exit}' "${STOCK}/src/libs/prelude/prelude.ipkg")"
API="idris2-${VERSION}"
unset IDRIS2_PATH DESTDIR

run_idris() {
  CHEZ="${CHEZ_BIN}" PATH="${REPO_ROOT}/.toolchain/chez/bin:${PATH}" \
  IDRIS2_PREFIX="${PKG_PREFIX}" IDRIS2_DATA="${STOCK}/${API}/support" \
  IDRIS2_LIBS="${STOCK}/${API}/lib" IDRIS2_PACKAGE_PATH="${PRIV_PKG_DIR}:${STOCK}/${API}" \
  "${IDRIS2_BIN}" --quiet "$@"
}

manifest_of() {
  case "$1" in
    uop-emit-subset) echo "${WORK_DIR}/uop-emit-subset.ipkg" ;;
    idris-llvm-pipeline|idris-llvm-emit|idris-llvm-device|idris-llvm-uop) echo "${REPO_ROOT}/compiler/uop/$1.ipkg" ;;
    idris-llvm-checker) echo "${REPO_ROOT}/compiler/checker/$1.ipkg" ;;
    idris-llvm-front) echo "${REPO_ROOT}/compiler/front/$1.ipkg" ;;
    typecomb) echo "${REPO_ROOT}/third_party/typecomb/idris/$1.ipkg" ;;
    *) echo "${REPO_ROOT}/libs/$1/$1.ipkg" ;;
  esac
}

is_stock_pkg() {
  for d in "${STOCK}/${API}/$1-"*; do [ -f "${d}/$1.ipkg" ] && return 0; done
  return 1
}

ipkg_meta() {
  local json
  json="$(cd "$(dirname "$1")" && \
    CHEZ="${CHEZ_BIN}" PATH="${REPO_ROOT}/.toolchain/chez/bin:${PATH}" \
    IDRIS2_DATA="${STOCK}/${API}/support" IDRIS2_LIBS="${STOCK}/${API}/lib" \
    IDRIS2_PACKAGE_PATH="${STOCK}/${API}" "${IDRIS2_BIN}" --quiet --dump-ipkg-json "$(basename "$1")")" || return 1
  [ -n "${json}" ] || return 1
  printf '%s\n' "${json}" | awk -v want="$2" '
    want == "version" && match($0, /"version"[[:space:]]*:[[:space:]]*"[^"]+"/) {
      s = substr($0, RSTART, RLENGTH); sub(/^.*"version"[[:space:]]*:[[:space:]]*"/, "", s); sub(/"$/, "", s); print s
    }
    want == "depends" && match($0, /"depends"[[:space:]]*:[[:space:]]*\[[^]]*\]/) {
      s = substr($0, RSTART, RLENGTH)
      while (match(s, /\{[[:space:]]*"[^"]+"[[:space:]]*:[[:space:]]*\{/)) {
        k = substr(s, RSTART, RLENGTH); sub(/^\{[[:space:]]*"/, "", k); sub(/"[[:space:]]*:[[:space:]]*\{$/, "", k); print k
        s = substr(s, RSTART + RLENGTH)
      }
    }'
}

in_list() { case " $2 " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }

CLOSURE=""
CLOSURE_DIRS=""
VISITING=""
resolve_pkg() {
  local pkg="$1" req="$2" ipkg ver dep deps
  is_stock_pkg "${pkg}" && return 0
  in_list "${pkg}" "${CLOSURE}" && return 0
  if in_list "${pkg}" "${VISITING}"; then
    echo "error: dependency cycle involving '${pkg}' (via '${req}')" >&2; exit 1
  fi
  ipkg="$(manifest_of "${pkg}")"
  if [ ! -f "${ipkg}" ]; then
    echo "error: missing dependency '${pkg}' required by '${req}' (expected ${ipkg})" >&2; exit 1
  fi
  ver="$(ipkg_meta "${ipkg}" version)"
  [ -n "${ver}" ] || { echo "error: cannot read package version from ${ipkg}" >&2; exit 1; }
  VISITING="${VISITING} ${pkg}"
  deps="$(ipkg_meta "${ipkg}" depends)"
  for dep in ${deps}; do resolve_pkg "${dep}" "${pkg}"; done
  CLOSURE="${CLOSURE} ${pkg}"
  CLOSURE_DIRS="${CLOSURE_DIRS} ${pkg}-${ver}"
}

T0="$(date +%s)"
ROOT_IPKG="${WORK_DIR}/ptx-tpu-codegen.ipkg"
[ -f "${ROOT_IPKG}" ] || { echo "error: missing root manifest ${ROOT_IPKG}" >&2; exit 1; }
ROOT_DEPS="$(ipkg_meta "${ROOT_IPKG}" depends)"
[ -n "${ROOT_DEPS}" ] || { echo "error: failed to read dependencies from ${ROOT_IPKG}" >&2; exit 1; }
for dep in ${ROOT_DEPS}; do resolve_pkg "${dep}" "ptx-tpu-codegen"; done
[ -n "${CLOSURE}" ] || { echo "error: resolved empty package closure for ${ROOT_IPKG}" >&2; exit 1; }

check_out_dir() {
  [ -n "${OUT_DIR:-}" ] || return 0
  if [ -e "${OUT_DIR}" ] && [ ! -d "${OUT_DIR}" ]; then
    echo "error: custom OUT_DIR is not a directory (${OUT_DIR}); choose a new or empty directory" >&2; exit 1
  fi
  if [ -d "${OUT_DIR}" ] && [ -n "$(ls -A "${OUT_DIR}")" ]; then
    echo "error: custom OUT_DIR is non-empty (${OUT_DIR}); choose an empty directory to preserve existing files" >&2; exit 1
  fi
}

CLOSURE_ID="$(printf '%s\n' "${CLOSURE_DIRS}" | cksum | awk '{print $1 "-" $2}')"
STATE_DIR="${BUILD_ROOT}/closure-${CLOSURE_ID}"
PKG_PREFIX="${STATE_DIR}/pkg"
PRIV_PKG_DIR="${PKG_PREFIX}/${API}"
check_out_dir
mkdir -p "${STATE_DIR}/pkg-build" "${STATE_DIR}/gen" "${PRIV_PKG_DIR}"

T1="$(date +%s)"
for pkg in ${CLOSURE}; do
  ipkg="$(manifest_of "${pkg}")"
  echo "[step 1/4] Building & installing ${pkg}..."
  if ! (cd "$(dirname "${ipkg}")" && run_idris -Xcheck-hashes --build-dir "${STATE_DIR}/pkg-build/${pkg}" --install "$(basename "${ipkg}")") >"${STATE_DIR}/${pkg}.log" 2>&1; then
    cat "${STATE_DIR}/${pkg}.log" >&2; exit 1
  fi
done
T2="$(date +%s)"
echo "  package closure (${CLOSURE# }) installed in $((T2 - T1))s"

echo "[step 2/4] Building ptx-tpu-codegen (--total)..."
(cd "${WORK_DIR}" && run_idris -Xcheck-hashes --build-dir "${STATE_DIR}/gen" --build ptx-tpu-codegen.ipkg)
T3="$(date +%s)"
echo "  ptx-tpu-codegen built in $((T3 - T2))s"

check_out_dir
if [ -n "${OUT_DIR:-}" ]; then mkdir -p "${OUT_DIR}"; else OUT_DIR="$(mktemp -d "${STATE_DIR}/out.XXXXXXXX")"; fi
echo "[step 3/4] Running artifact generator & independent contract checks..."
GEN_RC=0
PATH="${REPO_ROOT}/.toolchain/chez/bin:${PATH}" "${STATE_DIR}/gen/exec/ptx-tpu-codegen" "${OUT_DIR}" || GEN_RC=$?
T4="$(date +%s)"
echo "  generation & contract checks finished in $((T4 - T3))s (exit=${GEN_RC})"

echo ""
echo "[step 4/4] External tool verification & evidence separation"
count_ext() { local n=0 f; for f in "$1"/*."$2"; do [ -f "${f}" ] && n=$((n + 1)); done; echo "${n}"; }
PTX_COUNT="$(count_ext "${OUT_DIR}" ptx)"
MLIR_COUNT="$(count_ext "${OUT_DIR}" mlir)"
echo "  Emitted artifacts: ${PTX_COUNT} .ptx files, ${MLIR_COUNT} .mlir files in ${OUT_DIR}"

check_ext_tool() {
  local tool="$1" dir="$2" ext="$3" total="$4" verb="$5" pass=0 fails=0 f; shift 5
  for f in "${dir}"/*."${ext}"; do
    [ -f "${f}" ] || continue
    if "$@" "${f}" >"${f}.${tool}.log" 2>&1; then pass=$((pass + 1))
    else fails=$((fails + 1)); echo "    [${tool} FAIL] $(basename "${f}"): $(head -n 3 "${f}.${tool}.log" | tr '\n' ' ')"; fi
  done
  EXT_STATUS="${verb} ${pass}/${total} (fails=${fails})"; EXT_FAILS="${fails}"
}

PTXAS_STATUS="UNAVAILABLE"; PTXAS_FAILS=0
if PTXAS_BIN="$(command -v ptxas 2>/dev/null)"; then
  echo "  ptxas: ${PTXAS_BIN} ($("${PTXAS_BIN}" --version 2>&1 | tail -n 1 || true))"
  ptx_wrap() { "${PTXAS_BIN}" --gpu-name=sm_86 -c "$1" -o "$1.o"; }
  check_ext_tool ptxas "${OUT_DIR}" ptx "${PTX_COUNT}" ASSEMBLED ptx_wrap
  PTXAS_STATUS="${EXT_STATUS}"; PTXAS_FAILS="${EXT_FAILS}"
else
  echo "  ptxas: UNAVAILABLE (command -v ptxas exited non-zero on $(uname -s)/$(uname -m))"
fi

SHLO_OPT_STATUS="UNAVAILABLE"; SHLO_FAILS=0
if SHLO_BIN="$(command -v stablehlo-opt 2>/dev/null)"; then
  echo "  stablehlo-opt: ${SHLO_BIN} ($("${SHLO_BIN}" --version 2>&1 | head -n 1 || true))"
  check_ext_tool shlo "${OUT_DIR}" mlir "${MLIR_COUNT}" VERIFIED "${SHLO_BIN}" --verify-diagnostics
  SHLO_OPT_STATUS="${EXT_STATUS}"; SHLO_FAILS="${EXT_FAILS}"
elif MLIR_BIN="$(command -v mlir-opt 2>/dev/null)"; then
  echo "  stablehlo-opt: UNAVAILABLE; mlir-opt: ${MLIR_BIN} ($("${MLIR_BIN}" --version 2>&1 | head -n 1 || true))"
  check_ext_tool mlir "${OUT_DIR}" mlir "${MLIR_COUNT}" MLIR-PARSED "${MLIR_BIN}" --allow-unregistered-dialect
  SHLO_OPT_STATUS="${EXT_STATUS}"; SHLO_FAILS="${EXT_FAILS}"
else
  echo "  stablehlo-opt: UNAVAILABLE (command -v stablehlo-opt exited non-zero)"
  echo "  mlir-opt:      UNAVAILABLE (command -v mlir-opt exited non-zero)"
fi

T5="$(date +%s)"
echo ""
echo "=== Evidence Matrix ==="
echo "  1. Emitted:            ${PTX_COUNT} .ptx, ${MLIR_COUNT} .mlir (+ refusal logs in ${OUT_DIR})"
echo "  2. Contract-verified:  $(if [ "${GEN_RC}" -eq 0 ]; then echo 'PASS (all UOp + PTX + StableHLO contracts)'; else echo 'FAIL (see contract diagnostics above)'; fi)"
echo "  3. External assembled: ptxas=${PTXAS_STATUS}; stablehlo-opt/mlir-opt=${SHLO_OPT_STATUS}"
echo "  4. Hardware-executed:  NOT EXECUTED (compile/emit/verify-only host: $(uname -s) $(uname -m))"
echo "  Total wall time:       $((T5 - T0))s (closure=$((T2 - T1))s, gen=$((T3 - T2))s, emit=$((T4 - T3))s, ext=$((T5 - T4))s)"
[ "${GEN_RC}" -eq 0 ] && [ "${PTXAS_FAILS}" -eq 0 ] && [ "${SHLO_FAILS}" -eq 0 ]
