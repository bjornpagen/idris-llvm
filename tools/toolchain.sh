# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Where the pinned tools are, in one place: sourced, with $root set to the
# repository, by the Makefile and by every script that runs a pinned tool.
# IDRIS_MLIR_TOOLCHAIN stands for .toolchain (the spec tests use it).

# The repository is the caller's to name: a file sourced by sh cannot name
# its own place, so a caller that has not set $root is told so here, before
# any path is made of an empty root.
: "${root:?tools/toolchain.sh is sourced with root set to the repository}"

# The toolchain by its physical path: what was built there records the
# paths it was built at (a step's inputs, a compiler's own directory), so a
# checkout whose .toolchain is a link to another's names it as the checkout
# that built it did. One not built yet is named as given.
toolchain=${IDRIS_MLIR_TOOLCHAIN:-$root/.toolchain}
if [ -d "$toolchain" ]; then toolchain=$(cd "$toolchain" && pwd -P); fi
# The runtime's snmalloc and simdutf, each exported with its patches
# (tools/bootstrap.sh snmalloc, simdutf): the source the runtime's build
# compiles, and its stamp.
snmalloc_prefix=$toolchain/snmalloc
# The exported repository's root, which the runtime's IDRIS_MLIR_SNMALLOC names.
snmalloc_source=$snmalloc_prefix/src
simdutf_prefix=$toolchain/simdutf
# The pinned Chez Scheme: Idris 2 runs on it, and so do the programs of
# Idris's Chez backend, the tests' runner and bench/'s baseline.
chez_prefix=$toolchain/chez
chez_scheme=$chez_prefix/bin/scheme
# Idris 2 and its libraries, built from third_party/Idris2 on that Chez.
idris_prefix=$toolchain/idris2
idris2=$idris_prefix/bin/idris2
# That source with the Idris patches the toolchain carries applied
# (upstream/*/idris.patch), as the bootstrap's idris step exported and
# built it, kept beside what it built: the packages the frontend's prefix
# is made from (compiler/CMakeLists.txt), so the prelude and base our
# programs compile against are the ones the stock host runs.
idris_export=$idris_prefix/src
# The prefix the frontend runs with (`make prefix`, `make libs`): this
# checkout's own, holding only what its frontend built, in the TTC format of
# the type checker it links (compiler/checker): the packages the pinned
# Idris source ships (prelude, base and the others) and those of libs/. No
# checkout (a worktree too) compiles against another's.
checkout_prefix=$root/build/idris2
# Where the pinned Idris installs the packages this checkout builds for it
# (`make checker`): the checker, which it builds the frontend against. Its
# format is the pinned Idris's, so it is never part of checkout_prefix, and
# the pinned prefix is shared by every checkout.
host_prefix=$root/build/idris2-host
# The files the Idris side's build graph (compiler/CMakeLists.txt) leaves
# in a prefix once a step is done, which it reads as that step's output and
# tools/verify-pins.sh and tools/doctor.sh read as what is built: each
# package installed into a prefix leaves <prefix>/<installed_stamp><package>
# (the checker in host_prefix, the packages of libs/ in both); the pinned
# Idris source's packages, which checkout_prefix is made from nothing with,
# leave <checkout_prefix>/<prefix_stamp>.
installed_stamp=.installed-
prefix_stamp=.built
# The Idris side's build directory (CMakePresets.json's preset idris), and
# what it builds outside it at fixed paths: the frontend Idris builds,
# which `make build` links beside idris-mlir (idris_mlir_front);
# knowngen, which `make check` runs; and specgen, which writes the
# specification's outputs and which `make build` runs to compare them.
idris_build=$root/build/idris
idris_mlir_front_built=$root/compiler/build/exec/idris-mlir-front
knowngen=$root/build/knowngen/exec/knowngen
specgen=$root/compiler/spec/build/exec/specgen
# The stage-2 LLVM/MLIR: clang, lld, mlir-opt, mlir-translate,
# opt, llc, llvm-nm, FileCheck, not, count, with the runtimes beside them,
# their configuration file and the CMake toolchain file every preset reads.
# One prefix on every host (tools/bootstrap.sh).
llvm_prefix=$toolchain/llvm
llvm_bin=$llvm_prefix/bin
# The configure preset `make build` uses (CMakePresets.json) and the
# directory it builds into, build/<preset>.
dev_preset=dev
dev_prefix=$root/build/$dev_preset
# The preset `make self` builds and runs the pipeline of (tools/self.sh):
# the self compile is a production compile of the largest program the
# compiler has, so its pipeline is the optimized build, while the tests run
# the dev build, which is not optimized.
self_preset=release
self_prefix=$root/build/$self_preset
# The C compiler that links programs (idris-mlir, whose build records it, the
# benchmarks' C, the tests that link by hand): the stage-2 clang, whose
# configuration file, read for the target its callers name, gives the
# target's C library, the runtimes, lld and the kind of executable.
pinned_cc=$llvm_bin/clang
# The sysroot programs link against: GMP, beside the system's C library.
sysroot=$toolchain/sysroot
cmake=$toolchain/cmake/bin/cmake
# What `make build` makes: idris-mlir, the one command, with its frontend
# beside it, where idris-mlir runs it (a link to the frontend Idris
# builds, idris_mlir_front_built), and the dialect's tools.
idris_mlir=$dev_prefix/foreign/idr/idris-mlir
idris_mlir_front=$dev_prefix/foreign/idr/idris-mlir-front
idris_mlir_opt=$dev_prefix/foreign/idr/idris-mlir-opt
self_idris_mlir=$self_prefix/foreign/idr/idris-mlir
self_idris_mlir_front=$self_prefix/foreign/idr/idris-mlir-front
idris_mlir_tblgen=$dev_prefix/foreign/idr/idris-mlir-tblgen

# stamp_field PREFIX KEY: a string of PREFIX/provenance.json, the stamp a
# bootstrap writes once every step of it succeeded.
stamp_field() {
  sed -n "s/.*\"$2\"[[:space:]]*:[[:space:]]*\"\\([^\"]*\\)\".*/\\1/p" "$1/provenance.json" 2> /dev/null | head -n 1
}

# The host's tools where Linux and macOS differ: coreutils' timeout
# ($timeout_cmd), the nanosecond clock and SHA-256.
. "$root/tools/host.sh"
