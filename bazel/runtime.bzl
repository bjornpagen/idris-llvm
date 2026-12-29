# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
load("//bazel:settings.bzl", "BuildIntSettingInfo")

NativeArchiveInfo = provider(
    doc = "Verified native and wasm64 runtime archives plus CPU metadata files.",
    fields = {
        "target_triple": "str",
        "platform_kind": "str",
        "page_size": "int",
        "outside_stack_bytes": "int",
        "release_archive": "File",
        "checked_archive": "File",
        "thin_object": "File",
        "wasm64_archive": "File",
        "reactor_stack": "File",
        "rust_target": "File",
        "manifest_sha256": "File",
        "runtime_dir": "File (tree artifact containing all archives and metadata)",
        "runtime_files": "depset[File]",
    },
)

_WARNINGS = (
    "-Werror -Wall -Wextra -Wpedantic -Wconversion -Wsign-conversion " +
    "-Wshadow -Wold-style-cast -Wcast-align -Wnull-dereference " +
    "-Wdouble-promotion -Wformat -Wformat=2 -Werror=format-security -Wimplicit-fallthrough"
)

def _idris_runtime_deps_impl(ctx):
    llvm = ctx.toolchains["//bazel/toolchains:llvm_toolchain_type"].llvm
    out = ctx.actions.declare_file("libidris_deps.a")
    is_darwin = llvm.platform_kind == "apple"
    std_flags = "-std=c++26 -O2 -fno-exceptions -fno-rtti -D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_EXTENSIVE"
    arch_flags = "-mcpu=apple-m1+nossbs" if is_darwin else (
        "-march=x86-64-v3" if llvm.platform_kind == "linux_x64" else "-mcpu=generic"
    )
    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-deps.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
CLANGXX="$1"; AR="$2"; TRIPLE="$3"; PAGE="$4"; SN_CC="$5"; SIMD_CC="$6"; SIMD_H="$7"; OUT="$8"
SN_INC=""
"$CLANGXX" --target="$TRIPLE" {std} {arch} {warn} -DIDRIS_RT_PAGE_SIZE="$PAGE" \
  -isystem "$SNMALLOC_DIR" -c "$SN_CC" -o "$WORK/Snmalloc.cc.o"
"$CLANGXX" --target="$TRIPLE" {std} {arch} {warn} -I"$(dirname "$SIMD_H")" \
  -isystem "$SIMDUTF_DIR" -c "$SIMD_CC" -o "$WORK/Simd.cc.o"
"$CLANGXX" --target="$TRIPLE" {std} {arch} {warn} \
  -c "$SIMDUTF_DIR/simdutf.cpp" -o "$WORK/simdutf.cpp.o"
"$AR" rcsD "$WORK/libidris_deps.a" "$WORK/Snmalloc.cc.o" "$WORK/Simd.cc.o" "$WORK/simdutf.cpp.o"
cp "$WORK/libidris_deps.a" "$OUT"
""".format(std = std_flags, arch = arch_flags, warn = _WARNINGS)
    sn_dir = ""
    for f in llvm.snmalloc_hdrs.to_list():
        if f.path.endswith("/snmalloc/snmalloc_core.h"):
            sn_dir = f.dirname[:-len("/snmalloc")]
            break
    if not sn_dir and llvm.snmalloc_hdrs:
        sn_dir = llvm.snmalloc_hdrs.to_list()[0].dirname
    simdutf_dir = ""
    for f in llvm.simdutf_srcs.to_list():
        if f.basename == "simdutf.cpp":
            simdutf_dir = f.dirname
            break
    if not simdutf_dir and llvm.simdutf_srcs:
        simdutf_dir = llvm.simdutf_srcs.to_list()[0].dirname
    ctx.actions.run_shell(
        mnemonic = "IdrisRuntimeDeps",
        inputs = depset(
            direct = [ctx.file.snmalloc_cc, ctx.file.simd_cc, ctx.file.simd_h],
            transitive = [llvm.llvm_tree_files, llvm.snmalloc_hdrs, llvm.simdutf_srcs],
        ),
        outputs = [out],
        env = {
            "SNMALLOC_DIR": sn_dir,
            "SIMDUTF_DIR": simdutf_dir,
        },
        command = script,
        arguments = [
            llvm.clangxx.path,
            llvm.llvm_ar.path,
            llvm.triple,
            str(llvm.page_size),
            ctx.file.snmalloc_cc.path,
            ctx.file.simd_cc.path,
            ctx.file.simd_h.path,
            out.path,
        ],
    )
    return [DefaultInfo(files = depset([out]))]

idris_runtime_deps = rule(
    implementation = _idris_runtime_deps_impl,
    attrs = {
        "snmalloc_cc": attr.label(mandatory = True, allow_single_file = True),
        "simd_cc": attr.label(mandatory = True, allow_single_file = True),
        "simd_h": attr.label(mandatory = True, allow_single_file = True),
    },
    toolchains = ["//bazel/toolchains:llvm_toolchain_type"],
)

def _idris_native_runtime_impl(ctx):
    llvm = ctx.toolchains["//bazel/toolchains:llvm_toolchain_type"].llvm
    rust = ctx.toolchains["//bazel/toolchains:rust_rt_toolchain_type"].rust
    outside = ctx.attr._outside_stack_bytes[BuildIntSettingInfo].value
    rt_dir = ctx.actions.declare_directory(ctx.label.name)

    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-rt.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
OUT="$1"; CLANG="$2"; OPT="$3"; AR="$4"; NM="$5"; OBJDUMP="$6"; RUSTC="$7"; CARGO="$8"
TRIPLE="$9"; PKIND="${10}"; PAGE="${11}"; OUTSIDE="${12}"; VER="${13}"
CARGO_TOML="${14}"; CPU_C="${15}"; LINK_CHECK_C="${16}"; STACK_SH="${17}"; DEPS_A="${18}"; ARCHIVE_ORACLE="${19}"

mkdir -p "$OUT/wasm64-unknown-unknown" "$WORK/rust" "$WORK/cargo-target" "$WORK/release" "$WORK/checked"
RT_SRC=$(dirname "$(dirname "$CARGO_TOML")")
CARGO_DIR=$(dirname "$CARGO_TOML")

# 1. CPU probe and all 6 required runtime metadata files.
printf 'void cpu_probe(void) {}\\n' > "$WORK/cpu-probe.c"
if [ "$PKIND" = "apple" ]; then
  BASE_FLAGS="-mcpu=apple-m1+nossbs"
  PROG_FLAGS="$BASE_FLAGS"
  SYM_PREFIX="_"
  CODEGEN="memcpy\\nmemset\\nmemmove\\nbzero\\nmemset_pattern16\\n__sincos_stret\\n__sincosf_stret\\n__exp10\\n__exp10f\\n"
  TLS="__thread_vars\\n__thread_data\\n__thread_bss\\n"
  RUST_FLAGS="-Ctarget-feature=-ssbs -Zbranch-protection=bti,pac-ret"
  CPU_HDR="cpu_aarch64.h"
  OS_NAME="Darwin"
  MAC_ENV="MACOSX_DEPLOYMENT_TARGET=$VER"
elif [ "$PKIND" = "linux_x64" ]; then
  BASE_FLAGS="-march=x86-64-v3"
  PROG_FLAGS="$BASE_FLAGS"
  SYM_PREFIX=""
  CODEGEN="memcpy\\nmemset\\nmemmove\\n"
  TLS=".tdata\\n.tbss\\n"
  RUST_FLAGS="-Ctarget-feature=+cmpxchg16b"
  CPU_HDR="cpu_x86_64.h"
  OS_NAME="Linux"
  MAC_ENV=""
else
  BASE_FLAGS="-mcpu=generic"
  PROG_FLAGS="$BASE_FLAGS"
  SYM_PREFIX=""
  CODEGEN="memcpy\\nmemset\\nmemmove\\n"
  TLS=".tdata\\n.tbss\\n"
  RUST_FLAGS="-Ctarget-feature=-outline-atomics"
  CPU_HDR="cpu_aarch64.h"
  OS_NAME="Linux"
  MAC_ENV=""
fi
IR=$("$CLANG" --target="$TRIPLE" $BASE_FLAGS -O3 -S -emit-llvm -o - "$WORK/cpu-probe.c")
CPU_NAME=$(printf '%s\\n' "$IR" | tr ' ' '\\n' | sed -n 's/^"target-cpu"="\\(.*\\)"$/\\1/p' | head -n 1)
FEATURES=$(printf '%s\\n' "$IR" | tr ' ' '\\n' | sed -n 's/^"target-features"="\\(.*\\)"$/\\1/p' | head -n 1)
printf '%s\\n' "$PAGE" > "$OUT/page-size"
printf '%s\\n' "$SYM_PREFIX" > "$OUT/symbol-prefix"
printf '%s\\n' "$BASE_FLAGS" > "$OUT/baseline-cpu-flags"
printf '%s\\n' "$FEATURES" | tr ',' '\\n' > "$OUT/baseline-cpu-features"
printf "$CODEGEN" > "$OUT/codegen-symbols"
printf "$TLS" > "$OUT/thread-local-sections"

# 2. Build Rust runtime members in an isolated per-action CARGO_TARGET_DIR.
CARGO_HOME=$(dirname "$(dirname "$CARGO")")/../cargo
export RUSTC CARGO_TARGET_DIR="$WORK/cargo-target" CARGO_HOME
if [ -n "$MAC_ENV" ]; then export "$MAC_ENV"; fi
HOST=$("$RUSTC" -vV | sed -n 's/^host: //p')
build_member() {
  local crate="$1"; shift
  local out_bc="$1"; shift
  (cd "$CARGO_DIR" && "$CARGO" rustc --release --frozen --message-format=json-render-diagnostics "$@") > "$WORK/cargo.json"
  local arch=$(grep -oE "\"[^\"]*/lib${crate}(-[0-9a-f]+)?[.](a|rlib)\"" "$WORK/cargo.json" | tr -d '"' | sort -u | head -n 1)
  local unit=$("$AR" t "$arch" | awk -v name="${crate}-" 'index($0,name)==1 && /[.]o$/ {print; n++} END {exit n!=1}')
  "$AR" p "$arch" "$unit" > "$WORK/rust/${out_bc}.bc"
}
export RUSTFLAGS="-Dwarnings -Cpanic=abort -Ccodegen-units=1 -Cembed-bitcode=yes -Ctarget-cpu=$CPU_NAME $RUST_FLAGS"
build_member idris_rt idris_rt -p idris-rt --target "$HOST" -Zbuild-std=core,alloc -Zbuild-std-features= --crate-type staticlib -- -Clto=fat -Clinker-plugin-lto -Zllvm-module-flag=ThinLTO:u32:1:override
build_member idris_rt_entry idris_rt_entry -p idris-rt-entry --target "$HOST" -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto
build_member idris_rt idris_rt_checked -p idris-rt --target "$HOST" -Zbuild-std=core,alloc -Zbuild-std-features= --crate-type staticlib -- -Clto=fat -Clinker-plugin-lto -Zllvm-module-flag=ThinLTO:u32:1:override --cfg idris_rt_checked
build_member idris_rt_entry idris_rt_checked_entry -p idris-rt-entry --target "$HOST" -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto --cfg idris_rt_checked
build_member idris_rt_shard idris_rt_shard -p idris-rt-shard --target "$HOST" -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto
build_member idris_rt_reactor_native idris_rt_reactor_native -p idris-rt-reactor-native --target "$HOST" -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto -Cno-redzone=yes

"$OPT" -passes=verify --thinlto-bc "$WORK/rust/idris_rt.bc" -o "$OUT/idris_rt.thin.o"
for m in idris_rt idris_rt_entry idris_rt_checked idris_rt_checked_entry idris_rt_shard idris_rt_reactor_native; do
  SRC_IR="$WORK/rust/$m.bc"
  [ "$m" = "idris_rt" ] && SRC_IR="$OUT/idris_rt.thin.o"
  "$CLANG" --target="$TRIPLE" $BASE_FLAGS -O3 -Wno-override-module -x ir -c "$SRC_IR" -o "$WORK/rust/$m.o"
done
sh "$STACK_SH" "$(dirname "$CLANG")" "$WORK/rust/idris_rt_reactor_native.o" "$OUT/reactor-stack" "$OS_NAME" 8
printf '["%s",{"page_size_bytes":%s,"cpu":"%s"}]\\n' "$HOST" "$PAGE" "$CPU_NAME" > "$OUT/rust-target"

# 3. Build wasm64 archive.
export RUSTFLAGS="-Dwarnings -Ctarget-feature=+simd128,+bulk-memory,+tail-call"
(cd "$CARGO_DIR" && "$CARGO" rustc --release --frozen --message-format=json-render-diagnostics -p idris-rt --target wasm64-unknown-unknown -Zbuild-std=core,alloc --crate-type staticlib) > "$WORK/wasm.json"
WARCH=$(grep -oE '"[^"]*/libidris_rt(-[0-9a-f]+)?[.]a"' "$WORK/wasm.json" | tr -d '"' | sort -u | head -n 1)
cp "$WARCH" "$OUT/wasm64-unknown-unknown/libidris_rt.a"

# 4. Assemble release and checked archives with cpu.c and libidris_deps.a.
for mode in release checked; do
  CHK=0; SFX=""
  [ "$mode" = "checked" ] && CHK=1 && SFX="_checked"
  HDRS="-I$RT_SRC -I$RT_SRC/Tables -DIDRIS_RT_CPU_FEATURES_FILE=\\"$CPU_HDR\\" -DIDRIS_RT_CHECKED=$CHK -DIDRIS_RT_PAGE_SIZE=$PAGE -DIDRIS_RT_OUTSIDE_STACK_BYTES=$OUTSIDE -DIDRIS_RT_PROGRAM_CPU_FEATURES=\\"$FEATURES\\""
  eval "$CLANG" --target="$TRIPLE" $BASE_FLAGS {warn} $HDRS -c "$CPU_C" -o "$WORK/$mode/cpu.c.o"
  "$AR" rcsD "$OUT/libidris_rt${SFX}.a" \
    "$WORK/rust/idris_rt${SFX}.o" "$WORK/rust/idris_rt${SFX}_entry.o" \
    "$WORK/rust/idris_rt_shard.o" "$WORK/rust/idris_rt_reactor_native.o" "$WORK/$mode/cpu.c.o"
  "$AR" qLsD "$OUT/libidris_rt${SFX}.a" "$DEPS_A"
done

# 5. Verify with link_check.c AND compiled Archive.idr oracle.
if [ "$PKIND" = "apple" ]; then
  WHOLE="-Wl,-force_load,$OUT/libidris_rt.a"
else
  WHOLE="-Wl,--whole-archive $OUT/libidris_rt.a -Wl,--no-whole-archive --unwindlib=none -lpthread"
fi
"$CLANG" --target="$TRIPLE" -I"$RT_SRC" -I"$RT_SRC/Tables" -fuse-ld=lld "$LINK_CHECK_C" $WHOLE "$(dirname "$(dirname "$CLANG")")/../sysroot/usr/lib/libgmp.a" -o "$WORK/link_check"
"$WORK/link_check"
"$ARCHIVE_ORACLE" wrapper "$OUT/libidris_rt.a"

# 6. Portable manifest digest + physical-file-only check (no symlinks/hardlinks/empty).
H=$(command -v sha256sum >/dev/null 2>&1 && echo sha256sum || echo 'shasum -a 256')
(cd "$OUT" && $H libidris_rt.a libidris_rt_checked.a idris_rt.thin.o reactor-stack rust-target wasm64-unknown-unknown/libidris_rt.a > "$WORK/manifest.sha256" && cp "$WORK/manifest.sha256" runtime-manifest.sha256)
BAD=$(find "$OUT" ! -type d ! \\( -type f -links 1 -size +0c \\))
[ -z "$BAD" ] || { echo "invalid runtime outputs: $BAD" >&2; exit 1; }
""".format(warn = _WARNINGS)

    ctx.actions.run_shell(
        mnemonic = "IdrisNativeRuntime",
        inputs = depset(
            direct = [
                ctx.file.cargo_toml,
                ctx.file.cpu_c,
                ctx.file.link_check_c,
                ctx.file.stack_sh,
                ctx.file.deps_archive,
                ctx.executable.archive_oracle,
            ] + ctx.files.rust_srcs + ctx.files.runtime_hdrs,
            transitive = [llvm.llvm_tree_files, rust.toolchain_files],
        ),
        outputs = [rt_dir],
        command = script,
        arguments = [
            rt_dir.path,
            llvm.clang.path,
            llvm.opt.path,
            llvm.llvm_ar.path,
            llvm.llvm_nm.path,
            llvm.llvm_objdump.path,
            rust.rustc.path,
            rust.cargo.path,
            llvm.triple,
            llvm.platform_kind,
            str(llvm.page_size),
            str(outside),
            llvm.apple_deployment_target,
            ctx.file.cargo_toml.path,
            ctx.file.cpu_c.path,
            ctx.file.link_check_c.path,
            ctx.file.stack_sh.path,
            ctx.file.deps_archive.path,
            ctx.executable.archive_oracle.path,
        ],
    )

    info = NativeArchiveInfo(
        target_triple = llvm.triple,
        platform_kind = llvm.platform_kind,
        page_size = llvm.page_size,
        outside_stack_bytes = outside,
        release_archive = rt_dir,
        checked_archive = rt_dir,
        thin_object = rt_dir,
        wasm64_archive = rt_dir,
        reactor_stack = rt_dir,
        rust_target = rt_dir,
        manifest_sha256 = rt_dir,
        runtime_dir = rt_dir,
        runtime_files = depset([rt_dir]),
    )
    return [info, DefaultInfo(files = depset([rt_dir]))]

idris_native_runtime = rule(
    implementation = _idris_native_runtime_impl,
    attrs = {
        "cargo_toml": attr.label(mandatory = True, allow_single_file = True),
        "rust_srcs": attr.label_list(allow_files = True, mandatory = True),
        "runtime_hdrs": attr.label_list(allow_files = True, mandatory = True),
        "cpu_c": attr.label(mandatory = True, allow_single_file = True),
        "link_check_c": attr.label(mandatory = True, allow_single_file = True),
        "stack_sh": attr.label(mandatory = True, allow_single_file = True),
        "deps_archive": attr.label(mandatory = True, allow_single_file = True),
        "archive_oracle": attr.label(mandatory = True, executable = True, cfg = "exec"),
        "_outside_stack_bytes": attr.label(default = "//bazel/settings:outside_stack_bytes"),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:rust_rt_toolchain_type",
    ],
)
