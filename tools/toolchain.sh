# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Where the pinned tools are, in one place: sourced, with $root set to the
# repository, by the Makefile and by every script that runs a pinned tool.
# IDRIS_LLVM_TOOLCHAIN stands for .toolchain (the spec tests use it).

# The repository is the caller's to name: a file sourced by sh cannot name
# its own place, so a caller that has not set $root is told so here, before
# any path is made of an empty root.
: "${root:?tools/toolchain.sh is sourced with root set to the repository}"

# The toolchain by its physical path: what was built there records the
# paths it was built at (a step's inputs, a compiler's own directory), so a
# checkout whose .toolchain is a link to another's names it as the checkout
# that built it did. One not built yet is named as given.
toolchain=${IDRIS_LLVM_TOOLCHAIN:-$root/.toolchain}
if [ -d "$toolchain" ]; then toolchain=$(cd "$toolchain" && pwd -P); fi

# Bootstrap and Rust2Idris must agree on one compiler. Discovery never
# installs a toolchain or reads a user's default toolchain.
rust_channel() {
  sed -n 's/^channel = "\([^"]*\)"$/\1/p' "$root/tools/rust2idris/rust-toolchain.toml"
}

project_rustc() (
  export RUSTUP_HOME="$toolchain/rustup" RUSTUP_AUTO_INSTALL=0
  rustc=$(rustup which --toolchain "$(rust_channel)" rustc 2>/dev/null) || exit 1
  revision=$("$rustc" -vV | sed -n 's/^commit-hash: //p')
  [ -n "$revision" ] && [ "$revision" = "$(cat "$root/tools/rust2idris/rustc-commit")" ] || exit 1
  printf '%s\n' "$rustc"
)
# The runtime's snmalloc and simdutf, each exported with its patches
# (tools/bootstrap.sh snmalloc, simdutf): the source the runtime's build
# compiles, and its stamp.
snmalloc_prefix=$toolchain/snmalloc
# The exported repository's root, which the runtime's IDRIS_LLVM_SNMALLOC names.
snmalloc_source=$snmalloc_prefix/src
simdutf_prefix=$toolchain/simdutf
# The pinned Chez Scheme: Idris 2 runs on it, and so does bench/'s baseline.
chez_prefix=$toolchain/chez
# Idris 2 and its libraries, built from third_party/Idris2 on that Chez.
idris_prefix=$toolchain/idris2
idris2=$idris_prefix/bin/idris2
# That source with the Idris patches the toolchain carries applied
# (upstream/*/idris.patch), as the bootstrap's idris step exported and
# built it, kept beside what it built: the packages the frontend's prefix
# is made from, so the prelude and base our programs compile against are
# the ones the stock host runs.
idris_export=$idris_prefix/src
# The prefix the frontend runs with: this checkout's own, holding only
# what its frontend built, in the TTC format of compiler/checker:
# prelude, base, libs/, checker, and uop.
checkout_prefix=$root/build/idris2
# Where the pinned Idris installs the packages this checkout builds for it
# (checker, uop, libs/).
host_prefix=$root/build/idris2-host
# Prefix stamps checked by tools/verify-pins.sh.
installed_stamp=.installed-
prefix_stamp=.built
# The stage-2 LLVM: clang, lld, opt, llc, llvm-nm, FileCheck, not, count,
# with the runtimes beside them, their configuration file and the CMake
# toolchain file every preset reads. One prefix on every host (tools/bootstrap.sh).
llvm_prefix=$toolchain/llvm
llvm_bin=$llvm_prefix/bin
# The configure preset `make runtime` uses (CMakePresets.json) and its build dir.
dev_preset=dev
dev_prefix=$root/build/$dev_preset
# The sysroot programs link against: GMP, beside the system's C library.
sysroot=$toolchain/sysroot
cmake=$toolchain/cmake/bin/cmake
# Pure-Idris compiler executables: idris-llvm (LLVM 24 backend) and idris-llvm-front (frontend).
idris_llvm=$root/compiler/uop/build/exec/idris-llvm
idris_llvm_front=$root/compiler/front/build/exec/idris-llvm-front
self_idris_llvm=$idris_llvm
self_idris_llvm_front=$idris_llvm_front

# stamp_field PREFIX KEY: a string of PREFIX/provenance.json, the stamp a
# bootstrap writes once every step of it succeeded.
stamp_field() {
  sed -n "s/.*\"$2\"[[:space:]]*:[[:space:]]*\"\\([^\"]*\\)\".*/\\1/p" "$1/provenance.json" 2> /dev/null | head -n 1
}

# The host's tools where Linux and macOS differ: coreutils' timeout
# ($timeout_cmd), the nanosecond clock and SHA-256.
. "$root/tools/host.sh"
