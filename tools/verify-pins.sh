#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# The pins: the Idris submodule at its staged gitlink,
# and the provenance stamps of the tools built under .toolchain/, which
# commands refuse when missing or stale.
#
#     tools/verify-pins.sh             the Idris source matches its pin
#     tools/verify-pins.sh CHECK...    each CHECK, silent when it passes:
#
#   source      the Idris checkout is the staged gitlink, without modifications
#   revision    the same, printing the revision
#   seed        the installed Idris 2 has the expected patches and Chez
#   idris       the local Idris 2 was built from that checkout, on the pinned
#               Chez Scheme
#   llvm        the stage-2 LLVM and clang were built at the lock's revision
#   simdjson    the pinned native JSON parser and its public header
#   sysroot     the target's C library, the LLVM runtimes, GMP and the
#               runtime dependency archive are the ones the toolchain
#               was built with: the lock's revisions, and the SDK the host
#               has now where libSystem is the C library
#   cmake, ninja, chez
#               the pinned tool's stamp names the lock's revision
#
# Idris, LLVM (its runtimes too), snmalloc, simdutf and Chez Scheme are
# also stale when their stamp records other patches than the step that
# built them builds with now: those of upstream/*/<project>.patch that
# write what it reads (tools/patches.sh).
#   built       the compiler and runtime from `./dev build`
#   prefix      the package manifests installed by ./dev compiler
#   test-tools  the pinned LLVM has FileCheck, not and count
#
#     tools/verify-pins.sh lock TOOL KEY    prints a string of the lock
#
# A check that fails prints `error: <why and what to run>` and exits 1.
# IDRIS_LLVM_TOOLCHAIN and IDRIS_LLVM_IDRIS_SOURCE stand for .toolchain and
# third_party/Idris2.

root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"
# The patches the tree carries now, which a stamp is held to.
patch_dir=$root/upstream
. "$root/tools/patches.sh"
idris_source=${IDRIS_LLVM_IDRIS_SOURCE:-$root/third_party/Idris2}
lock=$root/toolchain.lock.json

fail() {
  echo "error: $*" >&2
  exit 1
}

# patched STEP STAMP: the stamp records the patches STEP builds with now
# (tools/patches.sh); a tool built without one of them, or with one that
# has changed since, is stale. A patch the tree carries that STEP never
# reads changes nothing STEP built, so the stamp's record of one is not
# read; one the tree no longer carries is, since what it wrote is not
# known.
patched() {
  patched_got=$(sed -n 's/.*"patches"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' "$2" 2> /dev/null | head -n 1)
  patched_source=$(step_source "$1") || fail "no patched step $1"
  patched_project=${patched_source%% *}
  patched_want=$(patch_stamp "$1") || fail "cannot read upstream/*/$patched_project.patch"
  patched_carried=$(patches "$patched_project" | patch_lines) || fail "cannot read upstream/*/$patched_project.patch"
  patched_read=$(awk -v got="$patched_got" -v want="$patched_want" -v carried="$(printf '%s' "$patched_carried" | tr '\n' ' ')" 'BEGIN {
    n = split(carried, c, " "); for (i = 1; i < n; i += 2) unread[c[i] " " c[i + 1]] = 1
    n = split(want, w, " "); for (i = 1; i < n; i += 2) delete unread[w[i] " " w[i + 1]]
    n = split(got, g, " "); kept = ""
    for (i = 1; i < n; i += 2) if (!((g[i] " " g[i + 1]) in unread)) kept = kept (kept == "" ? "" : " ") g[i] " " g[i + 1]
    print kept
  }')
  [ "$patched_read" = "$patched_want" ] ||
    fail "Local $1 was not built with the patches upstream/*/$patched_project.patch carry now; rerun tools/bootstrap.sh $1"
}

# stamp_value FILE KEY: a string of a provenance stamp.
stamp_value() {
  sed -n "s/.*\"$2\"[[:space:]]*:[[:space:]]*\"\\([^\"]*\\)\".*/\\1/p" "$1" 2> /dev/null | head -n 1
}

# lock_field TOOL KEY: a string of toolchain.lock.json. Schemas 3 and 4 both
# have one object per tool, one field per line.
lock_field() {
  schema=$(sed -n 's/^[[:space:]]*"schema_version"[[:space:]]*:[[:space:]]*\([0-9][0-9]*\).*/\1/p' "$lock")
  case $schema in
    3 | 4) ;;
    *) fail "Unsupported toolchain lock schema" ;;
  esac
  awk -v tool="$1" -v key="$2" '
    /^[ \t]*"[^"]*"[ \t]*:[ \t]*\{/ { split($0, parts, "\""); object = parts[2]; next }
    /^[ \t]*\}/ { object = ""; next }
    object == tool {
      line = $0
      if (match(line, "^[ \t]*\"" key "\"[ \t]*:[ \t]*\"")) {
        value = substr(line, RLENGTH + 1)
        sub(/".*$/, "", value)
        print value
        exit
      }
    }' "$lock"
}

# The Idris checkout is the staged gitlink, unmodified; sets $revision.
source_revision() {
  [ -e "$idris_source/.git" ] || fail "Idris source missing; run: git submodule update --init"
  entry=$(git -C "$root" ls-files --stage -- third_party/Idris2) || fail "git ls-files failed"
  set -- $entry
  { [ $# -ge 2 ] && [ "$1" = 160000 ]; } || fail "third_party/Idris2 is not a submodule entry"
  pin=$2
  revision=$(git -C "$idris_source" rev-parse HEAD) || fail "git rev-parse failed in $idris_source"
  [ "$revision" = "$pin" ] || fail "Idris checkout is $revision; the staged pin is $pin"
  modified=$(git -C "$idris_source" status --porcelain --untracked-files=no) || fail "git status failed in $idris_source"
  [ -z "$modified" ] || fail "third_party/Idris2 has tracked modifications"
}

# A stock Chez image has the same filename. Check what the dynamic loader
# can resolve, including the pinned bootstrap and the runtime entry points.
check_support() (
  app=${idris_llvm}_app/libidris2_support
  case "$(stamp_field "$llvm_prefix" triple)" in
    *-apple-macosx*) image=$app.dylib; prefix=_; set -- ;;
    *-linux-gnu) image=$app.so; prefix=; set -- --dynamic ;;
    *) fail "unsupported Chez host" ;;
  esac
  symbols=$("$llvm_bin/llvm-nm" "$@" --extern-only --defined-only -j "$image") ||
    fail "cannot read $image; run: ./dev compiler"
  for entry in idris2_changeDir idris_rt_chez_jobs idris_rt_io_grant idris_rt_release \
               idris_rt_reactor_start idris_rt_shard_admit \
               idris_rt_chez_kt128_init idris_rt_chez_kt128_update \
               idris_rt_chez_kt128_finalize idris_rt_chez_kt128_oneshot; do
    printf '%s\n' "$symbols" | grep -Fxq "$prefix$entry" ||
      fail "$image does not export $entry; run: ./dev compiler"
  done
)

check() {
  case $1 in
    source) source_revision ;;
    revision) source_revision; echo "$revision" ;;
    idris)
      source_revision
      [ "$(stamp_field "$idris_prefix" idris2_revision)" = "$revision" ] ||
        fail "Local Idris toolchain is stale; rerun tools/bootstrap.sh idris"
      check seed
      ;;
    seed)
      prefix=$idris_prefix
      { [ -f "$prefix/provenance.json" ] && [ -f "$prefix/bin/idris2" ]; } ||
        fail "Build the local Idris 2 with tools/bootstrap.sh idris first"
      patched idris "$prefix/provenance.json"
      # Idris runs on the Chez Scheme it was built with: the pinned one.
      check chez
      [ "$(stamp_field "$prefix" chez_revision)" = "$(lock_field chez revision)" ] ||
        fail "Local Idris 2 was built on another Chez Scheme than the pinned one; rerun tools/bootstrap.sh idris"
      ;;
    llvm)
      prefix=${llvm_bin%/bin}
      [ -f "$prefix/provenance.json" ] ||
        fail "Build the pinned LLVM tools with tools/bootstrap.sh llvm first"
      [ "$(stamp_field "$prefix" llvm_revision)" = "$(lock_field llvm revision)" ] ||
        fail "Local LLVM tools are stale; rerun tools/bootstrap.sh llvm"
      patched stage2 "$prefix/provenance.json"
      llvm_stage2_current ||
        fail "LLVM needs $llvm_targets with working wasm64 SIMD128 tools; rerun tools/bootstrap.sh stage2"
      ;;
    sysroot)
      # What programs link against, as the steps that made it recorded it
      # (tools/bootstrap.sh): the system's C library, which must be the one
      # the host has now (glibc's version, or the macOS SDK's), the runtimes
      # beside the pinned clang, GMP in the sysroot, and the dependencies
      # linked into the native runtime.
      stamp=$sysroot/provenance/libc.json
      [ -f "$stamp" ] || fail "The sysroot has no C library; run: tools/bootstrap.sh libc"
      case $(stamp_value "$stamp" libc) in
        glibc) libc_now=$(getconf GNU_LIBC_VERSION) ;;
        *) libc_now="macOS SDK $(macos_sdk version)" ;;
      esac
      [ "$(stamp_value "$stamp" libc_version)" = "$libc_now" ] ||
        fail "The toolchain was built against another C library than the host's, $libc_now; rerun tools/bootstrap.sh libc"
      stamp=$toolchain/runtimes/provenance.json
      [ -f "$stamp" ] || fail "The LLVM runtimes are missing; run: tools/bootstrap.sh runtimes"
      [ "$(stamp_value "$stamp" revision)" = "$(lock_field llvm revision)" ] ||
        fail "The LLVM runtimes are stale; rerun tools/bootstrap.sh runtimes"
      patched runtimes "$stamp"
      stamp=$sysroot/provenance/gmp.json
      [ -f "$stamp" ] || fail "The sysroot has no gmp; run: tools/bootstrap.sh gmp"
      [ "$(stamp_value "$stamp" revision)" = "$(lock_field gmp revision)" ] ||
        fail "The sysroot's gmp is stale; rerun tools/bootstrap.sh gmp"
      # The patched sources the archive was built from.
      for exported in snmalloc simdutf; do
        eval "stamp=\$${exported}_prefix/provenance.json"
        [ -f "$stamp" ] || fail "The runtime's $exported is not exported; run: tools/bootstrap.sh $exported"
        [ "$(stamp_value "$stamp" revision)" = "$(lock_field "$exported" revision)" ] ||
          fail "The runtime's $exported is stale; rerun tools/bootstrap.sh $exported"
        patched "$exported" "$stamp"
      done
      recipe=$(recipe_deps) || fail "Cannot read native runtime dependencies"
      [ "$(stamp_field "$deps_prefix" inputs)" = "$(printf '%s\n' "$recipe" | digest)" ] &&
        deps_ready || fail "Native runtime dependencies missing or stale; rerun tools/bootstrap.sh deps"
      ;;
    simdjson)
      simdjson_revision=$(lock_field simdjson revision)
      recipe=$(recipe_simdjson) || fail "Cannot read the simdjson toolchain"
      [ "$(stamp_field "$simdjson_prefix" inputs)" = "$(printf '%s\n' "$recipe" | digest)" ] &&
        simdjson_ready || fail "Native JSON parser missing or stale; rerun tools/bootstrap.sh simdjson"
      ;;
    cmake | ninja | chez)
      want=$(lock_field "$1" revision)
      { [ -n "$want" ] && [ "$(stamp_field "$toolchain/$1" revision)" = "$want" ]; } ||
        fail "Pinned $1 missing or stale; run: tools/bootstrap.sh $1"
      if [ "$1" = chez ]; then patched chez "$toolchain/chez/provenance.json"; fi
      ;;
    built)
      [ -x "$idris_llvm" ] && [ -s "$idris_llvm" ] && [ -s "${idris_llvm}_app/idris-llvm.so" ] ||
        fail "$idris_llvm or its compiler image is missing; run: ./dev build"
      check_support || exit 1
      runtime=$IDRIS_LLVM_HOSTED/runtime
      for item in $runtime_inputs; do
        [ -s "$runtime/$item" ] || fail "$runtime/$item is missing or empty; run: ./dev runtime"
      done
      ;;
    prefix)
      "$root/dev" verify-prefix || exit 1
      ;;
    test-tools)
      for tool in FileCheck not count; do
        [ -f "$llvm_bin/$tool" ] ||
          fail "$tool is missing from the pinned LLVM; run: tools/bootstrap.sh llvm"
      done
      ;;
    *) fail "unknown check: $1 (see tools/verify-pins.sh)" ;;
  esac
}

if [ $# -eq 0 ]; then
  source_revision
  echo "Idris source matches its pin: $revision"
  exit 0
fi
if [ "$1" = lock ] && [ $# -eq 3 ]; then
  # tools/verify-pins.sh lock TOOL KEY: a field of the lock, for doctor.sh.
  value=$(lock_field "$2" "$3") || exit 1
  [ -n "$value" ] || fail "toolchain.lock.json has no $2.$3"
  echo "$value"
  exit 0
fi
for name in "$@"; do
  check "$name"
done
