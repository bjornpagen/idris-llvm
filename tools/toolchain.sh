# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Where the pinned tools are, in one place: sourced, with $root set to the
# repository, by every script that runs a pinned tool.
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
snmalloc_source=$snmalloc_prefix/src
simdutf_prefix=$toolchain/simdutf
deps_prefix=$toolchain/runtime-libs
deps_archive=$deps_prefix/lib/libidris_deps.a

digest() {
  sha256 | cut -c1-64
}

# The stage-2 inputs include the target and page size. Hash the driver's
# sources with relative names so a copied installation can be verified.
recipe_deps() (
  cd "$root" || exit 1
  for dep in "$llvm_prefix" "$snmalloc_prefix" "$simdutf_prefix" "$idris_prefix"; do
    key=$(stamp_field "$dep" inputs)
    [ -n "$key" ] || exit 1
    printf '%s %s\n' "${dep##*/}" "$key"
  done
  sha256 tools/idris/Platform.idr tools/idris/Dependencies.idr \
    tools/runtime-libs/Simd.cc tools/runtime-libs/Simd.h tools/runtime-libs/Snmalloc.cc || exit 1
  json=$(find libs/idris-json/Language libs/idris-json/Text -name '*.idr' -exec "$sha256_tool" {} +) || exit 1
  printf '%s\n' "$json" | LC_ALL=C sort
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

# Pinned Scheme for the bootstrap compiler.
chez_prefix=$toolchain/chez
# Idris 2 and its libraries, built from third_party/Idris2 on that Chez.
idris_prefix=$toolchain/idris2
idris2=$idris_prefix/bin/idris2
# The compiler and its caller must share a PID across the launcher.
idris_exec='exec "$DIR/idris2_app/idris2.so" "$@"'
idris_launcher_ready() { [ -x "$1" ] && [ "$(tail -n 1 "$1")" = "$idris_exec" ]; }
# Build the frontend's prefix from the same patched sources as the stock host.
idris_export=$idris_prefix/src
# A selector is one immutable run name. A reader resolves it once, before
# opening any member of the release, so a publish cannot mix generations.
selected_run() (
  ref=$1/$2.run
  [ -f "$ref" ] && [ ! -L "$ref" ] || exit 1
  IFS= read -r name < "$ref" || exit 1
  case "$name" in run.????????) ;; *) exit 1 ;; esac
  case "$name" in *[!A-Za-z0-9.]*) exit 1 ;; esac
  [ -d "$1/$name" ] && [ ! -L "$1/$name" ] || exit 1
  printf '%s\n' "$1/$name"
)

# Resolve one generation for this invocation, including all child tools.
# Bootstrap may run before the first generation has been published.
if [ -n "${IDRIS_LLVM_HOSTED:-}" ]; then
  IDRIS_LLVM_HOSTED=$(cd "$IDRIS_LLVM_HOSTED" && pwd -P) || exit 1
else
  IDRIS_LLVM_HOSTED=$(selected_run "$root/build/hosted" current) || IDRIS_LLVM_HOSTED=
fi
export IDRIS_LLVM_HOSTED
if [ -z "${IDRIS_LLVM_DEVICE_PREFIX:-}" ] && devices=$(selected_run "$root/build/hosted" devices); then
  export IDRIS_LLVM_DEVICE_PREFIX="$devices/host"
fi
checkout_prefix=${IDRIS_LLVM_HOSTED:+$IDRIS_LLVM_HOSTED/prefix}
host_prefix=${IDRIS_LLVM_HOSTED:+$IDRIS_LLVM_HOSTED/host}
idris_llvm=${IDRIS_LLVM_HOSTED:+$IDRIS_LLVM_HOSTED/exec/idris-llvm}
# The stage-2 LLVM: clang, wasm-ld, opt, llc, llvm-nm, FileCheck, not, count,
# with the runtimes beside them and their configuration file. Upstream
# projects using CMake read the installed toolchain file.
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
  # An early grep match can close the pipe while LLVM is still writing.
  "$llvm_bin/llvm-readobj" --file-headers "$d/add.wasm" > "$d/headers" &&
    grep -q '^Arch: wasm64$' "$d/headers" &&
    "$llvm_bin/llvm-objdump" -d "$d/add.wasm" > "$d/disassembly" &&
    grep -q 'f32x4\.add' "$d/disassembly"
)

llvm_stage2_current() {
  [ "$(stamp_field "$llvm_prefix" targets)" = "$llvm_targets" ] && llvm_targets_ready
}

# Include the adapter, static binding and patch in the installed linker's identity.
mold_identity() (
  cd "$root" || exit 1
  sha256 tools/mold/build.sh tools/mold/main.rs tools/mold/elf.h \
    upstream/181-mold-static/mold.patch upstream/181-mold-static/mold-llvm.patch \
    packages/rust2idris/rustc-commit
)

mold_ready() (
  stamp=$llvm_prefix/mold.json
  case $(stamp_field "$llvm_prefix" libc) in
    libSystem) selector=ld64.mold ;;
    glibc) selector=ld.mold ;;
    *) exit 1 ;;
  esac
  cfg=$llvm_bin/$(stamp_field "$llvm_prefix" triple).cfg
  [ -x "$llvm_bin/idris-mold" ] && [ -s "$stamp" ] &&
    [ "$(readlink "$llvm_bin/$selector")" = idris-mold ] &&
    grep -qxF -- -fuse-ld=mold "$cfg" &&
    [ "$(stamp_value "$stamp" revision)" = "$(lock_value mold revision)" ] &&
    [ "$(stamp_value "$stamp" llvm_revision)" = "$(lock_value llvm revision)" ] &&
    [ "$(stamp_value "$stamp" sources)" = "$(mold_identity | tr '\n' ' ')" ] &&
    [ "$(stamp_value "$stamp" binary)" = "$(sha256 < "$llvm_bin/idris-mold")" ]
)

# Build outputs consumed by the self-host and the developer commands.
dev_prefix=$root/build/dev
# Host sysroot (C library headers/libs; GMP is used only by host C++ property test oracles, never linked into shipped binaries).
sysroot=$toolchain/sysroot
cmake=$toolchain/cmake/bin/cmake
# The hosted compiler seeds the build. Applications use the last
# complete self-host, including its own prefix and Rust archives.
runtime_inputs="libidris_rt.a libidris_rt_checked.a idris_rt.thin.o idris_rt.r2i reactor-stack rust-target wasm64-unknown-unknown/libidris_rt.a wasm64-unknown-unknown/idris_rt.r2i runtime-manifest.sha256"
# Native tests use the platform facts, compiler flags and link checks from the same runtime build.
runtime_inputs="$runtime_inputs page-size symbol-prefix libidris_rt.a.c-flags libidris_rt_checked.a.c-flags idris_rt_link_check_release idris_rt_link_check_checked"

compiler_plan() {
  { read -r compiler compiler_main compiler_packages && ! read -r extra; } < "$1/plan" &&
    [ "$compiler" = idris-llvm ] && [ "$compiler_main" = Front/Main.idr ]
}

native_ready() {
  case "$native" in "$root"/build/self/run.*/stage3) ;; *) return 1 ;; esac
  release=${native%/*}
  [ -s "$release/identity" ] && cmp -s "$release/identity" "$release/staged" &&
    cmp -s "$release/staged" "$release/finished" &&
    cmp -s "$root/toolchain.lock.json" "$release/client/toolchain.lock.json" &&
    [ -d "$native/prefix" ] || return 1
  compiler_plan "$release" && [ -x "$native/$compiler" ] && [ -s "$native/$compiler" ] &&
    [ "$(head -c 2 "$native/$compiler")" != '#!' ] || return 1
  for input in $runtime_inputs; do
    [ -s "$release/build/dev/runtime/$input" ] || return 1
  done
}

use_native_compiler() {
  # Resolve the run once. A concurrent publication cannot change the
  # backend between reading an application's source and linking it.
  native=$(selected_run "$root/build/self" native)/stage3 && native_ready ||
    { echo "error: no matching native compiler, run ./dev self" >&2; return 1; }
  idris_llvm=$native/$compiler
  checkout_prefix=$native/prefix
  export IDRIS_LLVM_ROOT=$root
  export IDRIS_LLVM_RUNTIME_DIR=$release/build/dev/runtime
}

# stamp_value FILE KEY: a string field of a provenance stamp.
stamp_value() {
  sed -n "s/.*\"$2\"[[:space:]]*:[[:space:]]*\"\\([^\"]*\\)\".*/\\1/p" "$1" 2> /dev/null | head -n 1
}

# stamp_field PREFIX KEY: a string of PREFIX/provenance.json, the stamp a
# bootstrap writes once every step of it succeeded.
stamp_field() {
  stamp_value "$1/provenance.json" "$2"
}

# lock_get TOOL KEY: a string field of toolchain.lock.json (schema 4 only).
lock_get() {
  lock_file=${lock:-$root/toolchain.lock.json}
  lock_schema=$(sed -n 's/^[[:space:]]*"schema_version"[[:space:]]*:[[:space:]]*\([0-9][0-9]*\).*/\1/p' "$lock_file" 2> /dev/null)
  [ "$lock_schema" = 4 ] || { printf 'error: unsupported toolchain lock schema %s (expected 4)\n' "${lock_schema:-none}" >&2; return 1; }
  awk -v tool="$1" -v key="$2" '
    /^[ \t]*"[^"]*"[ \t]*:[ \t]*\{/ { split($0, part, "\""); object = part[2]; next }
    /^[ \t]*\}/ { object = ""; next }
    object == tool && match($0, "^[ \t]*\"" key "\"[ \t]*:[ \t]*\"") {
      value = substr($0, RLENGTH + 1); sub(/".*$/, "", value); print value; found = 1; exit
    }
    END { exit !found }' "$lock_file"
}

# lock_value TOOL KEY: like lock_get, dying on missing/empty fields.
lock_value() {
  if ! lock_value_out=$(lock_get "$1" "$2") || [ -z "$lock_value_out" ]; then
    printf 'error: toolchain.lock.json has no %s.%s\n' "$1" "$2" >&2
    exit 1
  fi
  printf '%s\n' "$lock_value_out"
}

# lock_name_key TOOL: `tag` for a release, `describe` for a commit no tag names.
lock_name_key() {
  if lock_get "$1" tag > /dev/null; then
    echo tag
  elif lock_get "$1" describe > /dev/null; then
    echo describe
  else
    printf 'error: toolchain.lock.json has neither %s.tag nor %s.describe\n' "$1" "$1" >&2
    exit 1
  fi
}

# The host's tools where Linux and macOS differ: coreutils' timeout
# ($timeout_cmd), the nanosecond clock and SHA-256.
. "$root/tools/host.sh"
