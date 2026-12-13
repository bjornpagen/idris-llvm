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
rust_project=$root/packages/rust2idris
rust_channel() {
  sed -n 's/^channel = "\([^"]*\)"$/\1/p' "$rust_project/rust-toolchain.toml"
}

project_rustc() (
  export RUSTUP_HOME="$toolchain/rustup" RUSTUP_AUTO_INSTALL=0
  rustc=$(rustup which --toolchain "$(rust_channel)" rustc 2>/dev/null) || exit 1
  revision=$("$rustc" -vV | sed -n 's/^commit-hash: //p')
  [ -n "$revision" ] && [ "$revision" = "$(cat "$rust_project/rustc-commit")" ] || exit 1
  printf '%s\n' "$rustc"
)

# The patched exports used to build the native runtime's dependencies.
snmalloc_prefix=$toolchain/snmalloc
# The exported repository's root, which the runtime's IDRIS_LLVM_SNMALLOC names.
snmalloc_source=$snmalloc_prefix/src
simdutf_prefix=$toolchain/simdutf
deps_prefix=$toolchain/runtime-libs
deps_archive=$deps_prefix/lib/libidris_deps.a

digest() {
  sha256 | cut -c1-64
}

# The stage-2 inputs include the target, page size and CMake toolchain.
# Hash relative file names so a copied installation can be verified.
recipe_deps() (
  cd "$root/tools/runtime-libs" || exit 1
  for dep in "$llvm_prefix" "$snmalloc_prefix" "$simdutf_prefix"; do
    key=$(stamp_field "$dep" inputs)
    [ -n "$key" ] || exit 1
    printf '%s %s\n' "${dep##*/}" "$key"
  done
  sha256 CMakeLists.txt Target.cmake Simd.cc Simd.h Snmalloc.cc
)

deps_ready() {
  [ -s "$deps_archive" ] &&
    [ "$(stamp_field "$deps_prefix" archive)" = "$(digest < "$deps_archive")" ]
}

# Native JSON consumers link this archive separately from the runtime.
simdjson_prefix=$toolchain/simdjson
simdjson_archive=$simdjson_prefix/lib/libsimdjson.a

simdjson_flags() {
  printf '%s\n' -DBUILD_SHARED_LIBS=OFF -DCMAKE_INSTALL_LIBDIR=lib \
    -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_STANDARD=23 -DCMAKE_POSITION_INDEPENDENT_CODE=ON \
    '-DCMAKE_CXX_FLAGS_RELEASE=-O3 -UNDEBUG -fno-exceptions -fstack-clash-protection' \
    -DSIMDJSON_EXCEPTIONS=OFF -DSIMDJSON_DEVELOPMENT_CHECKS=ON \
    -DSIMDJSON_DEVELOPER_MODE=OFF -DSIMDJSON_ENABLE_THREADS=OFF
}

recipe_simdjson() {
  simdjson_compiler=$(stamp_field "$llvm_prefix" inputs)
  [ -n "$simdjson_compiler" ] || return 1
  printf '%s\n' "simdjson $simdjson_revision" "stage2 $simdjson_compiler"
  simdjson_flags
}

# The CMake target publishes the ABI options used to compile the archive.
simdjson_installation() (
  cd "$simdjson_prefix" || exit 1
  pkg=lib/cmake/simdjson
  files=$(sha256 lib/libsimdjson.a include/simdjson.h \
    "$pkg/simdjson-config.cmake" "$pkg/simdjson-config-version.cmake" \
    "$pkg/simdjsonTargets.cmake" "$pkg/simdjsonTargets-release.cmake") || exit 1
  printf '%s\n' "$files" | digest
)

simdjson_ready() {
  [ "$(stamp_field "$simdjson_prefix" revision)" = "$simdjson_revision" ] || return 1
  installed=$(simdjson_installation 2>/dev/null) || return 1
  [ "$(stamp_field "$simdjson_prefix" installed)" = "$installed" ]
}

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
# The stage-2 LLVM: clang, lld, opt, llc, llvm-nm, FileCheck, not, count,
# with the runtimes beside them, their configuration file and the CMake
# toolchain file every preset reads. One prefix on every host (tools/bootstrap.sh).
llvm_prefix=$toolchain/llvm
llvm_bin=$llvm_prefix/bin
# Stage 1 builds the native runtimes. Only the shipped LLVM needs WebAssembly.
stage1_targets='AArch64;X86;NVPTX'
llvm_targets="$stage1_targets;WebAssembly"

# A stamp can outlive a replaced tool. Check the installed pipeline on the
# memory and vector operations the compiler needs.
llvm_targets_ready() (
  [ "$("$llvm_bin/llvm-config" --targets-built | tr ' ' ';')" = "$llvm_targets" ] || exit 1
  d=$(mktemp -d "${TMPDIR:-/tmp}/idris-llvm.XXXXXXXX") || exit 1
  trap 'rm -rf "$d"' EXIT
  "$llvm_bin/clang" --target=wasm64-unknown-unknown -msimd128 -ffreestanding -O1 \
    -x c -c -emit-llvm - -o "$d/add.bc" <<'C' || exit 1
typedef float lanes __attribute__((vector_size(16)));
void add(lanes *out, const lanes *a, const lanes *b) { *out = *a + *b; }
C
  # opt warns and exits successfully if it cannot create a target machine.
  msg=$("$llvm_bin/opt" -passes='default<O2>' "$d/add.bc" -o "$d/opt.bc" 2>&1) || { echo "$msg" >&2; exit 1; }
  [ -z "$msg" ] || { echo "$msg" >&2; exit 1; }
  "$llvm_bin/llc" -filetype=obj "$d/opt.bc" -o "$d/add.o" || exit 1
  "$llvm_bin/wasm-ld" -mwasm64 --no-entry --export=add "$d/add.o" -o "$d/add.wasm" || exit 1
  "$llvm_bin/llvm-readobj" --file-headers "$d/add.wasm" | grep -q '^Arch: wasm64$' &&
    "$llvm_bin/llvm-objdump" -d "$d/add.wasm" | grep -q 'f32x4\.add'
)

llvm_stage2_current() {
  [ "$(stamp_field "$llvm_prefix" targets)" = "$llvm_targets" ] && llvm_targets_ready
}

# The configure preset `make runtime` uses (CMakePresets.json) and its build dir.
dev_preset=dev
dev_prefix=$root/build/$dev_preset
# The sysroot programs link against: GMP, beside the system's C library.
sysroot=$toolchain/sysroot
cmake=$toolchain/cmake/bin/cmake
# Hosted compilers are inputs to the build. Applications use the last
# complete self-host, including its own prefix and Rust archives.
idris_llvm=$root/compiler/uop/build/exec/idris-llvm
idris_llvm_front=$root/compiler/front/build/exec/idris-llvm-front
runtime_inputs="libidris_rt.a libidris_rt_checked.a idris_rt.thin.o idris-llvm-jobs reactor-stack wasm64-unknown-unknown/libidris_rt.a"

native_ready() {
  case "$native" in "$root"/build/self/run.*/stage3) ;; *) return 1 ;; esac
  release=${native%/*}
  [ -s "$release/identity" ] && cmp -s "$release/identity" "$release/finished" &&
    cmp -s "$root/toolchain.lock.json" "$release/client/toolchain.lock.json" &&
    [ -d "$release/prefix" ] && [ -x "$release/build/dev/runtime/idris-llvm-jobs" ] || return 1
  for tool in idris-llvm-front idris-llvm; do
    [ -x "$native/$tool" ] && [ -s "$native/$tool" ] &&
      [ "$(head -c 2 "$native/$tool")" != '#!' ] || return 1
  done
  for input in $runtime_inputs; do
    [ -s "$release/build/dev/runtime/$input" ] || return 1
  done
}

use_native_compiler() {
  # Resolve the link once. A concurrent publication cannot change the
  # backend between reading an application's source and linking it.
  native=$(cd "$root/build/self/native" 2>/dev/null && pwd -P) && native_ready ||
    { echo "error: no matching native compiler, run make self" >&2; return 1; }
  idris_llvm_front=$native/idris-llvm-front
  idris_llvm=$native/idris-llvm
  checkout_prefix=$release/prefix
  export IDRIS_LLVM_ROOT=$release
  export IDRIS_LLVM_RUNTIME_DIR=$IDRIS_LLVM_ROOT/build/dev/runtime
}

# The two hosted compilers, their packages and the runtime must belong to
# one build throughout a self-host. Hash contents only at publication time.
compiler_identity() (
  cd "$root" || exit 1
  python3 -I - "$idris_llvm_front" "$idris_llvm" "$checkout_prefix" "$1" $runtime_inputs <<'PY'
import hashlib, pathlib, sys
front, emit, prefix, runtime, *archives = map(pathlib.Path, sys.argv[1:])
inputs = [pathlib.Path("toolchain.lock.json")]
for seed in (front, emit):
    inputs.append(seed)
    inputs.extend(seed.with_name(seed.name + "_app").iterdir())
for tree in ("compiler", "libs"):
    for path in pathlib.Path(tree).rglob("*"):
        if path.suffix in (".idr", ".ipkg") and not any(p.startswith("build") for p in path.parts):
            inputs.append(path)
inputs.extend(p for p in prefix.rglob("*") if p.is_file())
inputs.extend(runtime / name for name in archives)
digest = hashlib.sha256()
for path in sorted(inputs):
    digest.update(bytes(path) + b"\0")
    digest.update(hashlib.sha256(path.read_bytes()).digest())
print(digest.hexdigest())
PY
)

# stamp_field PREFIX KEY: a string of PREFIX/provenance.json, the stamp a
# bootstrap writes once every step of it succeeded.
stamp_field() {
  sed -n "s/.*\"$2\"[[:space:]]*:[[:space:]]*\"\\([^\"]*\\)\".*/\\1/p" "$1/provenance.json" 2> /dev/null | head -n 1
}

# The host's tools where Linux and macOS differ: coreutils' timeout
# ($timeout_cmd), the nanosecond clock and SHA-256.
. "$root/tools/host.sh"
