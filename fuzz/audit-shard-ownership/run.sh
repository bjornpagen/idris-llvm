#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Independent Shard Ownership, Concurrency, Teardown & Sanitizer Proof Audit.
#
# Runs ALL 6 audit configurations with explicit source-file & flag reporting:
#   A.  Pinned Clang 24 full runtime (`libidris_rt_shard.a` + `libidris_rt_threads.a` + `libgmp.a`)
#   B1. ASan + UBSan over FULL real runtime (including `Alloc/Cells.cc` snmalloc,
#       `Alloc/Frames.cc`, `Start/Threads.cc`, `Start/Runner.cc`, `Shard/Shard.cc`,
#       `Rc/Counting.cc`, `Alloc/Gmp.cc`, `Big/*.cc`, `End/End.cc`, `Platform/*.cc`)
#   B2. ASan + UBSan over real `Shard.cc` + real `Frames.cc` + real `Start/Threads.cc`
#       + real `Platform/*.cc` + real `End/End.cc` with ASan-instrumented `malloc`/`free`
#       allocator shim (redzones/quarantine + exact `Frames.cc` chunk leak verification)
#   C1. TSan over FULL real runtime (including `Alloc/Cells.cc` snmalloc, `Frames.cc`,
#       `Start/Threads.cc`, `Start/Runner.cc`, `Shard/Shard.cc`, `Big/*.cc`)
#   C2. TSan over real `Shard.cc` + real `Frames.cc` + real `Start/Threads.cc`
#       + real `Platform/*.cc` + real `End/End.cc` with TSan-instrumented `malloc`/`free` shim
#   D.  Dedicated minimal reproducers for discovered `Shard.cc` concurrency/lifecycle bugs
#   E.  Exhaustive Idris 2 `Test.Search.Interleave` model (`OwnershipInterleave.idr`)
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/../.." && pwd)

pinned_cxx="$root/.toolchain/llvm/bin/clang++"
rt_shard="$root/build/dev/runtime/libidris_rt_shard.a"
rt_threads="$root/build/dev/runtime/libidris_rt_threads.a"
rt_flags_file="$root/build/dev/runtime/libidris_rt_threads.c-flags"
page_file="$root/build/dev/runtime/page-size"
snmalloc_inc="$root/.toolchain/snmalloc/src/src"
simdutf_src="$root/.toolchain/simdutf/src/src/simdutf.cpp"
gmp_inc="$root/.toolchain/sysroot/usr/include"
gmp_lib="$root/.toolchain/sysroot/usr/lib/libgmp.a"
idris2_bin="$root/.toolchain/idris2/bin/idris2"

for f in "$pinned_cxx" "$rt_shard" "$rt_threads" "$rt_flags_file" "$page_file" "$snmalloc_inc" "$gmp_lib"; do
  if [ ! -e "$f" ]; then
    echo "missing prerequisite: $f" >&2
    exit 1
  fi
done

page_size=$(cat "$page_file")
rt_flags_raw=$(tr '\n' ' ' < "$rt_flags_file")
# Apple Clang 21's compiler-rt uses different __aarch64_cpu_features bit indices
# than LLVM 24's cpu_aarch64.h; pinned Clang 24 verifies CPU features natively,
# while Apple Clang 21 sanitizer builds override only the CPU feature check string.
rt_flags_san=$(printf '%s\n' "$rt_flags_raw" | sed 's/-DIDRIS_RT_PROGRAM_CPU_FEATURES=[^ ]*//')

snmalloc_flags="-DMALLOC_USABLE_SIZE_QUALIFIER=const -DSNMALLOC_CHECK_CLIENT_MITIGATIONS=pal_enforce_access -DSNMALLOC_MIN_ALLOC_STEP_SIZE=8 -DSNMALLOC_NO_REALLOCARR -DSNMALLOC_NO_REALLOCARRAY -DSNMALLOC_PAGESIZE=$page_size -DSNMALLOC_PLATFORM_HAS_GETENTROPY -DSNMALLOC_PTHREAD_ATFORK_WORKS -DSNMALLOC_USE_SELF_VENDORED_STL -DSNMALLOC_USE_WAIT_ON_ADDRESS=1"

case "$(uname -s)" in
  Darwin)
    sdk=$(xcrun --show-sdk-path)
    sys_flags="-isysroot $sdk"
    san_cxx="/usr/bin/clang++"
    pthread_flag=""
    os_platform_srcs="
      $root/runtime/Platform/Darwin/Host.cc
      $root/runtime/Platform/Aarch64/Darwin.cc
    "
    os_platform_shim_srcs="
      $root/runtime/Platform/Darwin/Host.cc
    "
    ;;
  *)
    sys_flags=""
    san_cxx="$pinned_cxx"
    pthread_flag="-lpthread"
    os_platform_srcs="
      $root/runtime/Platform/Linux/Host.cc
    "
    os_platform_shim_srcs="$os_platform_srcs"
    ;;
esac

work=$(mktemp -d "${TMPDIR:-/tmp}/idris-audit-shard.XXXXXX")
trap 'rm -rf "$work"' EXIT

full_rt_srcs="
  $root/runtime/Shard/Shard.cc
  $root/runtime/Alloc/Cells.cc
  $root/runtime/Alloc/Frames.cc
  $root/runtime/Alloc/Gmp.cc
  $root/runtime/Rc/Counting.cc
  $root/runtime/Big/Arithmetic.cc
  $root/runtime/Big/Bitwise.cc
  $root/runtime/Big/Compare.cc
  $root/runtime/Big/Conversions.cc
  $root/runtime/Big/Digits.cc
  $root/runtime/Big/Operands.cc
  $root/runtime/Big/Words.cc
  $root/runtime/Numerals/Reading.cc
  $root/runtime/Start/Runner.cc
  $root/runtime/Start/Threads.cc
  $root/runtime/End/End.cc
  $root/runtime/Strings/Show.cc
  $root/runtime/Strings/Making.cc
  $root/runtime/Strings/Replacement.cc
  $root/runtime/Strings/Simd.cc
  $root/runtime/Io/Buffer.cc
  $root/runtime/Io/Bytes.cc
  $root/runtime/Io/Channels.cc
  $root/runtime/Io/Files.cc
  $root/runtime/Io/Gathered.cc
  $root/runtime/Io/Handles.cc
  $root/runtime/Io/Output.cc
  $root/runtime/Io/Errors.cc
  $root/runtime/Platform/Posix/Memory.cc
  $root/runtime/Platform/Posix/Stacks.cc
  $root/runtime/Platform/Posix/Faults.cc
  $root/runtime/Platform/Posix/Process.cc
  $root/runtime/Platform/Posix/Files.cc
  $root/runtime/Platform/Posix/Cgroups.cc
  $root/runtime/Platform/Posix/Directories.cc
  $os_platform_srcs
  $simdutf_src
"

shim_rt_srcs="
  $root/runtime/Shard/Shard.cc
  $root/runtime/Alloc/Frames.cc
  $root/runtime/Start/Threads.cc
  $root/runtime/End/End.cc
  $root/runtime/Strings/Show.cc
  $root/runtime/Strings/Making.cc
  $root/runtime/Strings/Replacement.cc
  $root/runtime/Strings/Simd.cc
  $root/runtime/Io/Buffer.cc
  $root/runtime/Io/Bytes.cc
  $root/runtime/Io/Channels.cc
  $root/runtime/Io/Files.cc
  $root/runtime/Io/Gathered.cc
  $root/runtime/Io/Handles.cc
  $root/runtime/Io/Output.cc
  $root/runtime/Io/Errors.cc
  $root/runtime/Platform/Posix/Memory.cc
  $root/runtime/Platform/Posix/Stacks.cc
  $root/runtime/Platform/Posix/Faults.cc
  $root/runtime/Platform/Posix/Process.cc
  $root/runtime/Platform/Posix/Files.cc
  $root/runtime/Platform/Posix/Directories.cc
  $os_platform_shim_srcs
  $simdutf_src
"

echo "========================================================================"
echo "CONFIG A: Pinned Clang 24 Full Runtime (libidris_rt_shard.a + libidris_rt_threads.a + libgmp.a)"
echo "Compiler: $pinned_cxx ($("$pinned_cxx" --version | head -n 1))"
echo "Archives: $rt_shard $rt_threads $gmp_lib"
echo "========================================================================"
# shellcheck disable=SC2086
"$pinned_cxx" -std=c++23 -O2 -g -UNDEBUG -Wall -Wextra -Werror \
  $sys_flags $rt_flags_raw -DIDRIS_RT_PAGE_SIZE="$page_size" -isystem "$gmp_inc" \
  -o "$work/audit_pinned" "$here/audit_ownership.cc" \
  "$rt_shard" "$rt_threads" "$gmp_lib" $pthread_flag
set +e
perl -e 'alarm 90; exec @ARGV' "$work/audit_pinned"
rc_a=$?
echo "CONFIG A (pinned-full-runtime): EXIT $rc_a"
set -e

echo ""
echo "========================================================================"
echo "CONFIG B1: ASan + UBSan over FULL Real Runtime (INCLUDING Alloc/Cells.cc snmalloc)"
echo "Compiler: $san_cxx ($("$san_cxx" --version | head -n 1))"
echo "Flags: -std=c++23 -O1 -g -UNDEBUG -fno-strict-aliasing -fsanitize=address,undefined -fno-omit-frame-pointer"
echo "Sources: Shard.cc + Alloc/Cells.cc (snmalloc) + Alloc/Frames.cc + Start/Threads.cc + Start/Runner.cc + Rc/Counting.cc + Alloc/Gmp.cc + Big/*.cc + End/End.cc + Platform/* + Io/* + Strings/* + simdutf.cpp + libgmp.a"
echo "========================================================================"
# shellcheck disable=SC2086
"$san_cxx" -std=c++23 -O1 -g -UNDEBUG -fno-exceptions -fno-rtti -fno-strict-aliasing \
  -DAUDIT_MODE_FULL_SAN -fsanitize=address,undefined -fno-omit-frame-pointer \
  $sys_flags $rt_flags_san -DIDRIS_RT_PROGRAM_CPU_FEATURES=\"\" -DIDRIS_RT_PAGE_SIZE="$page_size" \
  -isystem "$snmalloc_inc" -isystem "$gmp_inc" $snmalloc_flags \
  -o "$work/audit_asan_full" "$here/audit_ownership.cc" $full_rt_srcs "$gmp_lib" $pthread_flag
set +e
ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
  perl -e 'alarm 90; exec @ARGV' "$work/audit_asan_full"
rc_b1=$?
echo "CONFIG B1 (asan-ubsan-full-snmalloc): EXIT $rc_b1"
set -e

echo ""
echo "========================================================================"
echo "CONFIG B2: ASan + UBSan over Real Shard.cc + Frames.cc + Threads.cc + Platform/* + End.cc"
echo "           with ASan-instrumented malloc/free allocator shim (heap redzones + exact chunk-leak check)"
echo "Compiler: $san_cxx ($("$san_cxx" --version | head -n 1))"
echo "========================================================================"
# shellcheck disable=SC2086
"$san_cxx" -std=c++23 -O1 -g -UNDEBUG -fno-exceptions -fno-rtti -fno-strict-aliasing \
  -DAUDIT_MODE_SHIM_SAN -fsanitize=address,undefined -fno-omit-frame-pointer \
  $sys_flags $rt_flags_san -DIDRIS_RT_PROGRAM_CPU_FEATURES=\"\" -DIDRIS_RT_PAGE_SIZE="$page_size" \
  -o "$work/audit_asan_shim" "$here/audit_ownership.cc" $shim_rt_srcs $pthread_flag
set +e
ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
  perl -e 'alarm 90; exec @ARGV' "$work/audit_asan_shim"
rc_b2=$?
echo "CONFIG B2 (asan-ubsan-shim-frames-threads): EXIT $rc_b2"
set -e

echo ""
echo "========================================================================"
echo "CONFIG C1: TSan over FULL Real Runtime (INCLUDING Alloc/Cells.cc snmalloc)"
echo "Compiler: $san_cxx ($("$san_cxx" --version | head -n 1))"
echo "Flags: -std=c++23 -O1 -g -UNDEBUG -fno-strict-aliasing -fsanitize=thread -fno-omit-frame-pointer"
echo "========================================================================"
# shellcheck disable=SC2086
"$san_cxx" -std=c++23 -O1 -g -UNDEBUG -fno-exceptions -fno-rtti -fno-strict-aliasing \
  -DAUDIT_MODE_FULL_SAN -fsanitize=thread -fno-omit-frame-pointer \
  $sys_flags $rt_flags_san -DIDRIS_RT_PROGRAM_CPU_FEATURES=\"\" -DIDRIS_RT_PAGE_SIZE="$page_size" \
  -isystem "$snmalloc_inc" -isystem "$gmp_inc" $snmalloc_flags \
  -o "$work/audit_tsan_full" "$here/audit_ownership.cc" $full_rt_srcs "$gmp_lib" $pthread_flag
set +e
TSAN_OPTIONS=halt_on_error=1 \
  perl -e 'alarm 120; exec @ARGV' "$work/audit_tsan_full"
rc_c1=$?
echo "CONFIG C1 (tsan-full-snmalloc): EXIT $rc_c1"
set -e

echo ""
echo "========================================================================"
echo "CONFIG C2: TSan over Real Shard.cc + Frames.cc + Threads.cc + Platform/* + End.cc"
echo "           with TSan-instrumented malloc/free allocator shim"
echo "========================================================================"
# shellcheck disable=SC2086
"$san_cxx" -std=c++23 -O1 -g -UNDEBUG -fno-exceptions -fno-rtti -fno-strict-aliasing \
  -DAUDIT_MODE_SHIM_SAN -fsanitize=thread -fno-omit-frame-pointer \
  $sys_flags $rt_flags_san -DIDRIS_RT_PROGRAM_CPU_FEATURES=\"\" -DIDRIS_RT_PAGE_SIZE="$page_size" \
  -o "$work/audit_tsan_shim" "$here/audit_ownership.cc" $shim_rt_srcs $pthread_flag
set +e
TSAN_OPTIONS=halt_on_error=1 \
  perl -e 'alarm 120; exec @ARGV' "$work/audit_tsan_shim"
rc_c2=$?
echo "CONFIG C2 (tsan-shim-frames-threads): EXIT $rc_c2"
set -e

echo ""
echo "========================================================================"
echo "CONFIG D: Regression Gates for All 3 Discovered Runtime Bugs (Must All Exit 0)"
echo "========================================================================"
set +e
echo "--- D1: Regression for Bug #1 (Darwin dyld TLV ordering vs endWorker frame teardown) ---"
ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 \
  perl -e 'alarm 10; exec @ARGV' "$work/audit_asan_shim" --repro-frames-tlv-leak
rc_d1=$?
echo "D1 exit=$rc_d1"

echo "--- D2: Regression for Bug #2 (contended external inline dispatch vs shutdown UAF under ASan) ---"
ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 \
  perl -e 'alarm 10; exec @ARGV' "$work/audit_asan_shim" --repro-contended-inline-uaf
rc_d2=$?
echo "D2 exit=$rc_d2"

echo "--- D3: Regression for Bug #3 (shutdown vs recv_wait AB/BA deadlock, 2s watchdog) ---"
perl -e 'alarm 2; exec @ARGV' "$work/audit_pinned" --repro-shutdown-recv-deadlock
rc_d3=$?
echo "D3 exit=$rc_d3"
set -e

echo ""
echo "========================================================================"
echo "CONFIG E: Idris 2 Exhaustive Test.Search.Interleave Model (OwnershipInterleave.idr)"
echo "========================================================================"
set +e
(
  cd "$here"
  CHEZ="$root/.toolchain/chez/bin/scheme" \
  PATH="$root/.toolchain/chez/bin:$PATH" \
  IDRIS2_PREFIX="$root/build/idris2-host" \
  IDRIS2_DATA="$root/.toolchain/idris2/idris2-0.8.0/support" \
  IDRIS2_LIBS="$root/.toolchain/idris2/idris2-0.8.0/lib" \
  IDRIS2_PACKAGE_PATH="$root/build/idris2-host/idris2-0.8.0:$root/.toolchain/idris2/idris2-0.8.0" \
    "$idris2_bin" --build audit-shard-ownership.ipkg
  perl -e 'alarm 60; exec @ARGV' ./build/exec/audit-ownership-interleave
  rm -rf ./build
)
rc_e=$?
echo "CONFIG E (idris-interleave): EXIT $rc_e"
set -e

echo ""
echo "========================================================================"
echo "AUDIT SUMMARY: A=$rc_a B1=$rc_b1 B2=$rc_b2 C1=$rc_c1 C2=$rc_c2 D1=$rc_d1 D2=$rc_d2 D3=$rc_d3 E=$rc_e"
echo "========================================================================"
if [ "$rc_a" -ne 0 ] || [ "$rc_b1" -ne 0 ] || [ "$rc_b2" -ne 0 ] || [ "$rc_c1" -ne 0 ] || [ "$rc_c2" -ne 0 ] || [ "$rc_d1" -ne 0 ] || [ "$rc_d2" -ne 0 ] || [ "$rc_d3" -ne 0 ] || [ "$rc_e" -ne 0 ]; then
  exit 1
fi
exit 0
