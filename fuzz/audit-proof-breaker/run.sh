#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Reproducible adversarial proof-breaker runner covering:
#   Attack 1: C++23 runtime range-partition breaker (`libidris_rt_shard.a` + UBSan)
#             against a 128-bit oracle matching `tests/runtime-shard/PartitionProof.idr`
#             across [0..128] x [1..16], high shard counts up to 64, and near-UINT64_MAX limits.
#   Attack 2: Four negative Idris 2 typecheck attacks against `ValidatedIndices`
#             and `Linear.ST` (QTT linearity, private constructor, rank-2 skolem escape).
#   Attack 3: Pure `--total` Idris `GateBreaker` testing 6 compiler/schedule/IR/wire gates
#             (43 assertions across Megakernel, Legality, Arena/Perceus, and Wire).
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/../.." && pwd)
idris2="$root/.toolchain/idris2/bin/idris2"
cxx="$root/.toolchain/llvm/bin/clang++"
rt_shard="$root/build/dev/runtime/libidris_rt_shard.a"

for f in "$idris2" "$cxx" "$rt_shard" \
         "$root/tests/runtime-shard/PartitionProof.idr" \
         "$root/workloads/gemma_gather/ValidatedIndices.idr"; do
  if [ ! -e "$f" ]; then
    echo "missing prerequisite: $f" >&2
    exit 1
  fi
done

work=$(mktemp -d "${TMPDIR:-/tmp}/audit-proof-breaker.XXXXXX")
trap 'rm -rf "$work"' EXIT

case "$(uname -s)" in
  Darwin)
    sdk=$(xcrun --show-sdk-path)
    sys_flags="-isysroot $sdk"
    san_cxx="/usr/bin/clang++"
    pthread_flag=""
    ;;
  *)
    sys_flags=""
    san_cxx="$cxx"
    pthread_flag="-lpthread"
    ;;
esac

# Build a read-only temporary IDRIS2_PREFIX overlay that uses freshly compiled
# `compiler/uop/build/ttc/2025081600` (if present) alongside `build/idris2-host`.
mkdir -p "$work/prefix/idris2-0.8.0"
for d in "$root/build/idris2-host/idris2-0.8.0"/*; do
  [ -e "$d" ] || continue
  base=$(basename "$d")
  if [ "$base" != "idris-llvm-uop-0.2.0" ]; then
    ln -s "$d" "$work/prefix/idris2-0.8.0/$base"
  fi
done
if [ -d "$root/compiler/uop/build/ttc/2025081600" ] && \
   [ -f "$root/build/idris2-host/idris2-0.8.0/idris-llvm-uop-0.2.0/idris-llvm-uop.ipkg" ]; then
  mkdir -p "$work/prefix/idris2-0.8.0/idris-llvm-uop-0.2.0"
  ln -s "$root/compiler/uop/build/ttc/2025081600" "$work/prefix/idris2-0.8.0/idris-llvm-uop-0.2.0/2025081600"
  ln -s "$root/build/idris2-host/idris2-0.8.0/idris-llvm-uop-0.2.0/idris-llvm-uop.ipkg" \
        "$work/prefix/idris2-0.8.0/idris-llvm-uop-0.2.0/idris-llvm-uop.ipkg"
else
  ln -s "$root/build/idris2-host/idris2-0.8.0/idris-llvm-uop-0.2.0" \
        "$work/prefix/idris2-0.8.0/idris-llvm-uop-0.2.0"
fi

export CHEZ="$root/.toolchain/chez/bin/scheme"
export PATH="$root/.toolchain/chez/bin:$PATH"
export IDRIS2_PREFIX="$work/prefix"
export IDRIS2_DATA="$root/.toolchain/idris2/idris2-0.8.0/support"
export IDRIS2_LIBS="$root/.toolchain/idris2/idris2-0.8.0/lib"
export IDRIS2_PACKAGE_PATH="$work/prefix/idris2-0.8.0:$root/.toolchain/idris2/idris2-0.8.0"

echo "=== ATTACK 1: Runtime Range Partition vs 128-bit Oracle & PartitionProof ==="
(cd "$root/tests/runtime-shard" && \
  perl -e 'alarm 60; exec @ARGV' "$idris2" --build-dir "$work/partbuild" --check PartitionProof.idr)
echo "PartitionProof.idr --check: PASS"

# shellcheck disable=SC2086
"$cxx" -std=c++23 -O2 -g -UNDEBUG -Wall -Wextra -Werror $sys_flags \
  -I"$root/runtime" \
  -o "$work/range_breaker" "$here/range_breaker.cc" "$rt_shard" $pthread_flag
perl -e 'alarm 60; exec @ARGV' "$work/range_breaker"

if [ -x "$san_cxx" ]; then
  # shellcheck disable=SC2086
  "$san_cxx" -std=c++23 -O1 -g -UNDEBUG -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-omit-frame-pointer $sys_flags \
    -I"$root/runtime" \
    -o "$work/range_breaker_ubsan" "$here/range_breaker.cc" "$root/runtime/Shard/Shard.cc" $pthread_flag
  ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
    perl -e 'alarm 60; exec @ARGV' "$work/range_breaker_ubsan"
  echo "range_breaker ASan+UBSan: PASS"
fi

echo ""
echo "=== ATTACK 2: Four Negative QTT / Encapsulation / Rank-2 Escape Attacks ==="
mkdir -p "$work/neg_src"
cp "$root/workloads/gemma_gather/ValidatedIndices.idr" "$work/neg_src/"
cp "$here/neg"/*.idr "$work/neg_src/"

run_neg_check() {
  file="$1"
  pkg_flags="$2"
  expect_regex="$3"
  log="$work/neg_${file}.log"
  set +e
  # shellcheck disable=SC2086
  (cd "$work/neg_src" && \
    perl -e 'alarm 60; exec @ARGV' "$idris2" $pkg_flags --build-dir "$work/nb_${file}" --check "$file") \
    >"$log" 2>&1
  rc=$?
  set -e
  if [ "$rc" -eq 0 ]; then
    echo "BYPASS DETECTED: $file unexpectedly typechecked (exit 0)!" >&2
    cat "$log" >&2
    exit 1
  fi
  if ! tr '\n' ' ' < "$log" | grep -Eq "$expect_regex"; then
    echo "UNEXPECTED ERROR in $file (exit $rc, did not match /$expect_regex/):" >&2
    cat "$log" >&2
    exit 1
  fi
  echo "REJECTED OK: $file (exit $rc)"
  grep -Em 4 "Error:|Trying to|not accessible|is private|Mismatch between:" "$log" | sed 's/^/  /'
}

run_neg_check "NegMutableAlias.idr"   ""                             "linear name raw|raw is not accessible"
run_neg_check "NegReuseAfterThaw.idr" ""                             "linear name snap|snap is not accessible"
run_neg_check "NegForgedSnapshot.idr" ""                             "MkFrozenIndices is private"
run_neg_check "NegEscapeSTBorrow.idr" "-p idris-linear -p idris-array" "Mismatch between: s and t"
run_neg_check "NegEscapeReadOnly.idr" ""                             "Mismatch between: s and \\(\\)|Mismatch between: \\(\\) and s"

echo ""
echo "=== ATTACK 3: Compiler / Schedule / IR / Wire Gate-Breaker (43 Checks) ==="
(cd "$here" && \
  perl -e 'alarm 60; exec @ARGV' "$idris2" --build-dir "$work/gbuild" --build audit-proof-breaker.ipkg && \
  perl -e 'alarm 60; exec @ARGV' "$work/gbuild/exec/gate-breaker")

echo ""
echo "ALL ADVERSARIAL PROOF-BREAKER SUITES PASSED (Attack 1 + Attack 2 + Attack 3)"
