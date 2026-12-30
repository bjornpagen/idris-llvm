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
        "r2i_descriptor": "File",
        "wasm64_archive": "File",
        "wasm64_r2i_descriptor": "File",
        "reactor_stack": "File",
        "rust_target": "File",
        "manifest_sha256": "File",
        "runtime_dir": "str (directory path containing all declared outputs)",
        "runtime_files": "depset[File]",
    },
)

def _parent_before(files, suffix, strip):
    for f in files:
        if f.path.endswith(suffix):
            return f.path[:-len(strip)]
    fail("missing expected toolchain file ending in %r" % suffix)

def _idris_runtime_deps_impl(ctx):
    llvm = ctx.toolchains["//bazel/toolchains:llvm_toolchain_type"].llvm
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    out = ctx.actions.declare_file("libidris_deps.a")
    sn_src = _parent_before(llvm.snmalloc_hdrs.to_list(), "/snmalloc/snmalloc_core.h", "/src/snmalloc/snmalloc_core.h")
    utf_src = _parent_before(llvm.simdutf_srcs.to_list(), "/src/simdutf.cpp", "/src/simdutf.cpp")

    ctx.actions.run_shell(
        mnemonic = "IdrisRuntimeDeps",
        inputs = depset(
            direct = [ctx.file.snmalloc_cc, ctx.file.simd_cc, ctx.file.simd_h, seed.chez_scheme],
            transitive = [llvm.llvm_tree_files, llvm.snmalloc_hdrs, llvm.simdutf_srcs],
        ),
        tools = [ctx.attr.deps_builder[DefaultInfo].files_to_run],
        outputs = [out],
        env = {"IDRIS_BAZEL_SCHEME": seed.chez_scheme.path},
        command = 'exec "$1" --explicit "$2" "$3" "$4" "$5" "$6" "$7" "$8" "$9"',
        arguments = [
            ctx.executable.deps_builder.path,
            llvm.triple,
            str(llvm.page_size),
            llvm.clangxx.path,
            llvm.llvm_ar.path,
            ctx.file.snmalloc_cc.dirname,
            sn_src,
            utf_src,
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
        "deps_builder": attr.label(mandatory = True, executable = True, cfg = "exec"),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:idris_seed_toolchain_type",
    ],
)

def _idris_rust2idris_binary_impl(ctx):
    rust = ctx.toolchains["//bazel/toolchains:rust_rt_toolchain_type"].rust
    out = ctx.actions.declare_file(ctx.label.name)
    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-r2i.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
unset CARGO_ENCODED_RUSTFLAGS RUSTFLAGS
export RUSTC="$PWD/$1" CARGO_HOME="$PWD/$3" CARGO_TARGET_DIR="$WORK/target"
"$PWD/$2" build --release --frozen --offline --manifest-path "$PWD/$4" --bin rust2idris
cp "$WORK/target/release/rust2idris" "$5"
chmod +x "$5"
"""
    ctx.actions.run_shell(
        mnemonic = "IdrisRust2Idris",
        inputs = depset(
            direct = [ctx.file.cargo_toml, ctx.file.cargo_lock, rust.cargo_home_marker] + ctx.files.srcs,
            transitive = [rust.toolchain_files],
        ),
        outputs = [out],
        command = script,
        arguments = [
            rust.rustc.path,
            rust.cargo.path,
            rust.cargo_home_marker.dirname,
            ctx.file.cargo_toml.path,
            out.path,
        ],
    )
    return [DefaultInfo(files = depset([out]), executable = out)]

idris_rust2idris_binary = rule(
    implementation = _idris_rust2idris_binary_impl,
    executable = True,
    attrs = {
        "cargo_toml": attr.label(mandatory = True, allow_single_file = True),
        "cargo_lock": attr.label(mandatory = True, allow_single_file = True),
        "srcs": attr.label_list(allow_files = True, mandatory = True),
    },
    toolchains = [
        "//bazel/toolchains:rust_rt_toolchain_type",
    ],
)

def _idris_native_runtime_impl(ctx):
    llvm = ctx.toolchains["//bazel/toolchains:llvm_toolchain_type"].llvm
    rust = ctx.toolchains["//bazel/toolchains:rust_rt_toolchain_type"].rust
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    outside = ctx.attr._outside_stack_bytes[BuildIntSettingInfo].value
    base = ctx.label.name

    f_rel = ctx.actions.declare_file(base + "/libidris_rt.a")
    f_chk = ctx.actions.declare_file(base + "/libidris_rt_checked.a")
    f_thin = ctx.actions.declare_file(base + "/idris_rt.thin.o")
    f_r2i = ctx.actions.declare_file(base + "/idris_rt.r2i")
    f_wasm = ctx.actions.declare_file(base + "/wasm64-unknown-unknown/libidris_rt.a")
    f_wasm_r2i = ctx.actions.declare_file(base + "/wasm64-unknown-unknown/idris_rt.r2i")
    f_stack = ctx.actions.declare_file(base + "/reactor-stack")
    f_rt_tgt = ctx.actions.declare_file(base + "/rust-target")
    f_manifest = ctx.actions.declare_file(base + "/runtime-manifest.sha256")
    meta_files = [
        ctx.actions.declare_file(base + "/" + name)
        for name in [
            "page-size",
            "symbol-prefix",
            "baseline-cpu-flags",
            "baseline-cpu-features",
            "codegen-symbols",
            "thread-local-sections",
            "libidris_rt.a.c-flags",
            "libidris_rt_checked.a.c-flags",
        ]
    ]
    all_outputs = [f_rel, f_chk, f_thin, f_r2i, f_wasm, f_wasm_r2i, f_stack, f_rt_tgt, f_manifest] + meta_files
    rt_dir = f_rel.dirname

    # Thin launcher delegating ALL policy, Rust builds, bitcode/stack-usage flags,
    # R2I v6 sealing, link checks, archive verification, and 8-file manifests to tools/idris/Native.idr.
    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-rt.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/cargo-target" "$2/wasm64-unknown-unknown"
# Native changes into the crate before invoking Cargo and extracting members.
"$1" --explicit "$3" "$4" "$5" "$PWD" "$PWD/$2" "$PWD/$6" "$PWD/$7" "$PWD/$8" "$PWD/$9" "$WORK/cargo-target" "${10}" "${11}" "${12}" "${13}" "${14}" "$PWD/${15}"
BAD=$(find "$2" ! -type d ! \\( -type f -links 1 -size +0c \\))
[ -z "$BAD" ] || { echo "invalid runtime outputs: $BAD" >&2; exit 1; }
"""
    ctx.actions.run_shell(
        mnemonic = "IdrisNativeRuntime",
        inputs = depset(
            direct = [
                ctx.file.cargo_toml,
                ctx.file.cpu_c,
                ctx.file.link_check_c,
                ctx.file.stack_sh,
                ctx.file.deps_archive,
                rust.cargo_home_marker,
                seed.chez_scheme,
            ] + ctx.files.rust_srcs + ctx.files.runtime_hdrs,
            transitive = [llvm.llvm_tree_files, rust.toolchain_files],
        ),
        tools = [
            ctx.attr.runtime_builder[DefaultInfo].files_to_run,
            ctx.attr.rust2idris[DefaultInfo].files_to_run,
        ],
        outputs = all_outputs,
        env = {"IDRIS_BAZEL_SCHEME": seed.chez_scheme.path},
        command = script,
        arguments = [
            ctx.executable.runtime_builder.path,
            rt_dir,
            llvm.triple,
            str(llvm.page_size),
            str(outside),
            llvm.clang.dirname,
            rust.rustc.path,
            rust.cargo.path,
            rust.cargo_home_marker.dirname,
            ctx.file.deps_archive.path,
            ctx.file.link_check_c.dirname,
            ctx.file.cargo_toml.path,
            ctx.file.stack_sh.path,
            ctx.file.link_check_c.path,
            ctx.executable.rust2idris.path,
        ],
    )

    info = NativeArchiveInfo(
        target_triple = llvm.triple,
        platform_kind = llvm.platform_kind,
        page_size = llvm.page_size,
        outside_stack_bytes = outside,
        release_archive = f_rel,
        checked_archive = f_chk,
        thin_object = f_thin,
        r2i_descriptor = f_r2i,
        wasm64_archive = f_wasm,
        wasm64_r2i_descriptor = f_wasm_r2i,
        reactor_stack = f_stack,
        rust_target = f_rt_tgt,
        manifest_sha256 = f_manifest,
        runtime_dir = rt_dir,
        runtime_files = depset(all_outputs),
    )
    return [info, DefaultInfo(files = depset(all_outputs))]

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
        "runtime_builder": attr.label(mandatory = True, executable = True, cfg = "exec"),
        "rust2idris": attr.label(mandatory = True, executable = True, cfg = "exec"),
        "_outside_stack_bytes": attr.label(default = "//bazel/settings:outside_stack_bytes"),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:rust_rt_toolchain_type",
        "//bazel/toolchains:idris_seed_toolchain_type",
    ],
)
