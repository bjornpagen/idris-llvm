#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# What the build needs and what is built. This script
# reports problems and never fails. IDRIS_LLVM_TOOLCHAIN and
# IDRIS_LLVM_IDRIS_SOURCE are as in tools/verify-pins.sh.

root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/toolchain.sh"
pins=$root/tools/verify-pins.sh

lock_field() {
  "$pins" lock "$1" "$2" 2> /dev/null
}

# problem CHECK: the error of a verify-pins check, without `error: `.
problem() {
  "$pins" "$1" 2>&1 > /dev/null | sed 's/^error: //'
}

if revision=$("$pins" revision 2> /dev/null); then
  echo "Idris source: $revision"
else
  echo "Idris source: problem: $(problem source)"
fi
llvm_version=$(lock_field llvm version)
# A release is named by its tag, a commit of main by `git describe`.
llvm_name=$(lock_field llvm tag)
[ -n "$llvm_name" ] || llvm_name=$(lock_field llvm describe)
echo "LLVM pin: $llvm_name $(lock_field llvm revision)"
# What the host provides, only to build the pinned tools, and what the
# scripts run on it. Make builds upstream sources and LLVM's CMake
# configuration requires a Python interpreter.
for tool in git cc c++ m4 curl tar unzip; do
  echo "$tool: $(command -v "$tool" 2> /dev/null || echo 'not found')"
done
echo "upstream builds, make: $(command -v make || echo 'not found')"
echo "LLVM configuration, python3: $(command -v python3 || echo 'not found')"
echo "timeout: ${timeout_cmd:-not found: $timeout_missing}"
echo "ccache: $(host_path ccache || echo 'not found (sudo port install ccache)')"
echo "SHA-256: ${sha256_tool:-not found: sha256sum (coreutils)}"
echo "date: ${date_cmd:-not found: date (coreutils)}"
case $(uname -s) in
  Linux)
    echo "flock: $(command -v flock || echo 'not found (util-linux)')"
    [ -x /usr/bin/time ] || echo "GNU time: not found (install time)"
    echo "C library: $(getconf GNU_LIBC_VERSION 2> /dev/null || echo 'not found')"
    if [ -f /usr/include/stdio.h ] && [ -f /usr/include/linux/futex.h ]; then
      echo "C library and kernel headers: found"
    else
      echo "C library and kernel headers: not found (Fedora: glibc-devel, kernel-headers)"
    fi
    ;;
  Darwin)
    [ -x /usr/bin/lockf ] || echo "lockf: not found"
    if sdk=$(macos_sdk path 2> /dev/null) && [ -d "$sdk" ]; then
      echo "macOS SDK: $sdk"
    else
      echo "macOS SDK: not found (xcode-select --install)"
    fi
    # MacPorts' coreutils supply gtimeout, gsha256sum and gdate, which the
    # benchmarks and the tests need, and which a non-interactive shell's
    # PATH may not name. Homebrew's names are checked too, since it
    # installs the same.
    for gnu in gtimeout gsha256sum gdate gsort gmv; do
      echo "coreutils $gnu: $(command -v "$gnu" 2> /dev/null || { [ -x "/opt/local/bin/$gnu" ] && echo "/opt/local/bin/$gnu"; } || echo "not found (sudo port install coreutils)")"
    done
    ;;
esac
if [ -f "$idris_prefix/provenance.json" ]; then
  echo "Local Idris/API: built at $(stamp_field "$idris_prefix" idris2_revision) on Chez Scheme $(stamp_field "$idris_prefix" scheme_version)"
  "$pins" idris 2> /dev/null || echo "Local Idris/API: problem: $(problem idris)"
else
  echo "Local Idris/API: not built"
fi
for name in cmake ninja chez llvm sysroot simdjson; do
  if "$pins" "$name" 2> /dev/null; then
    case $name in
      llvm) echo "Pinned llvm: $llvm_version (clang, lld, $llvm_targets; ${llvm_prefix#"$root"/})" ;;
      sysroot) echo "Pinned sysroot: the target's C library, the LLVM runtimes, GMP $(lock_field gmp version), snmalloc $(lock_field snmalloc version), simdutf $(lock_field simdutf version)" ;;
      *) echo "Pinned $name: $(lock_field "$name" version)" ;;
    esac
  else
    echo "Pinned $name: $(problem "$name")"
  fi
done
proofs=$(selected_run "$root/build/hosted" proofs) || proofs=
for path in "${idris_llvm#"$root"/}" \
            "${proofs:+${proofs#"$root"/}/check/uop-check}"; do
  [ -n "$path" ] || { echo "hosted compiler: not built"; continue; }
  if [ -f "$root/$path" ]; then echo "$path: built"; else echo "$path: not built"; fi
done
# The two hosts install different packages. List what each actually
# finished installing, including the version, so stale installs are visible.
for prefix in "$host_prefix" "$checkout_prefix"; do
  packages=
  [ -n "$prefix" ] || continue
  for file in "$prefix"/idris2-*/*/*.ipkg; do
    [ -f "$file" ] || continue
    dir=${file%/*}
    packages="$packages ${dir##*/}"
  done
  echo "${prefix#"$root"/}:${packages:- no packages installed}"
done
if [ -f "${llvm_bin%/bin}/provenance.json" ]; then
  echo "Local LLVM tools: built at $(stamp_field "${llvm_bin%/bin}" llvm_revision)"
  for tool in clang ld.lld opt llc llvm-nm FileCheck \
              not count; do
    case $tool in
      not | count)
        # Test utilities without --version.
        if [ -f "$llvm_bin/$tool" ]; then echo "  $tool: present"; else echo "  $tool: MISSING"; fi
        ;;
      ld.lld)
        # lld's version has no `git` suffix where LLVM's has one.
        if "$llvm_bin/$tool" --version 2> /dev/null | grep -qF "LLD ${llvm_version%git}"; then
          echo "  $tool: matches lock"
        else
          echo "  $tool: VERSION MISMATCH"
        fi
        ;;
      *)
        if "$llvm_bin/$tool" --version 2> /dev/null | grep -qF "version $llvm_version"; then
          echo "  $tool: matches lock"
        else
          echo "  $tool: VERSION MISMATCH"
        fi
        ;;
    esac
  done
else
  echo "Local LLVM tools: not built"
fi
