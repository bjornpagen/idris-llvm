# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
load("//bazel:runtime.bzl", "NativeArchiveInfo")
load("//bazel:settings.bzl", "BuildIntSettingInfo", "BuildStrSettingInfo")
load("//bazel:transitions.bzl", "runtime_mode_transition", "stage_transition")

IdrisPackageInfo = provider(
    doc = "Installed Idris 2 package prefix containing TTCs and manifest.",
    fields = {
        "package_name": "str",
        "version": "str",
        "install_dir_name": "str",
        "compiler_mode": "str: 'seed' or 'native'",
        "prefix_dir": "File (tree artifact)",
        "transitive_prefixes": "depset[File]",
    },
)

def _copy_preserving_rel_script(src_dir_expr, dst_dir_expr):
    # Preserves relative paths beneath source_dir (never flattens with basename).
    return """copy_rel() {
  local src="$1"; local sdir="$2"; local dst="$3"
  local rel="${src#${sdir}/}"
  [ "$rel" != "$src" ] || rel="${src##*/}"
  mkdir -p "$dst/$(dirname "$rel")"
  cp -L "$src" "$dst/$rel"
}
""" + ("# stage base=%s dst=%s\n" % (src_dir_expr, dst_dir_expr))

def _idris_seed_stdlib_impl(ctx):
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    out_pfx = ctx.actions.declare_directory(ctx.label.name + "_prefix")
    ver = ctx.attr.version
    pkg = ctx.attr.package_name
    dep_dirs = depset(transitive = [d[IdrisPackageInfo].transitive_prefixes for d in ctx.attr.deps])
    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-stdlib.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
OUT="$1"; SCHEME="$2"; SO="$3"; PKG="$4"; VER="$5"; SUPP="$6"
shift 6
IDRIS_ROOT=$(dirname "$(dirname "$(dirname "$SO")")")
PKG_DIR="$IDRIS_ROOT/src/libs/$PKG"
PKG_PATH="$OUT/idris2-$VER"
mkdir -p "$OUT/idris2-$VER"
for d in "$@"; do PKG_PATH="$d/idris2-$VER:$PKG_PATH"; done
cp -RL "$PKG_DIR" "$WORK/$PKG"
export CHEZ="$SCHEME" IDRIS2_PREFIX="$OUT" IDRIS2_PACKAGE_PATH="$PKG_PATH"
export IDRIS2_DATA="$IDRIS_ROOT/idris2-$VER/support"
export IDRIS2_LIBS="$IDRIS_ROOT/idris2-$VER/lib"
(cd "$WORK/$PKG" && "$SCHEME" --program "$SO" --quiet --build-dir "$WORK/build" --install "$PKG.ipkg")
BAD=$(find "$OUT" ! -type d ! \\( -type f -links 1 -size +0c \\))
[ -z "$BAD" ] || { echo "invalid stdlib outputs: $BAD" >&2; exit 1; }
"""
    ctx.actions.run_shell(
        mnemonic = "IdrisSeedStdlib",
        inputs = depset(
            transitive = [seed.seed_tree_files, dep_dirs],
        ),
        outputs = [out_pfx],
        command = script,
        arguments = [
            out_pfx.path,
            seed.chez_scheme.path,
            seed.idris2_so.path,
            pkg,
            ver,
            seed.support_archive.path,
        ] + [d.path for d in dep_dirs.to_list()],
    )
    return [
        IdrisPackageInfo(
            package_name = pkg,
            version = ver,
            install_dir_name = "%s-%s" % (pkg, ver),
            compiler_mode = "seed",
            prefix_dir = out_pfx,
            transitive_prefixes = depset([out_pfx], transitive = [dep_dirs]),
        ),
        DefaultInfo(files = depset([out_pfx])),
    ]

idris_seed_stdlib = rule(
    implementation = _idris_seed_stdlib_impl,
    attrs = {
        "package_name": attr.string(mandatory = True),
        "version": attr.string(default = "0.8.0"),
        "deps": attr.label_list(providers = [IdrisPackageInfo]),
    },
    toolchains = ["//bazel/toolchains:idris_seed_toolchain_type"],
)

def _idris_library_impl(ctx):
    mode = ctx.attr.compiler_mode
    llvm = ctx.toolchains["//bazel/toolchains:llvm_toolchain_type"].llvm
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    native_tc = ctx.toolchains["//bazel/toolchains:idris_compiler_toolchain_type"].compiler if mode == "native" else None
    out_pfx = ctx.actions.declare_directory(ctx.label.name + "_prefix")
    ver = ctx.attr.version
    pkg = ctx.attr.package_name
    idris_ver = seed.idris_version
    dep_dirs = depset(transitive = [d[IdrisPackageInfo].transitive_prefixes for d in ctx.attr.deps])

    stage_root = ctx.file.ipkg.dirname
    src_base = stage_root + ("/" + ctx.attr.source_dir if ctx.attr.source_dir else "")

    copy_fn = _copy_preserving_rel_script("SRC_BASE", "WORK/pkg")
    if mode == "seed":
        run_cmd = (
            'if [ -n "$TTC_VER_FILE" ] && [ -f "$WORK/pkg/src/Core/Identity.idr" ]; then\n' +
            '  printf "ttcVersion = %s\\n" "$(cat "$TTC_VER_FILE")" >> "$WORK/pkg/src/Core/Identity.idr"\n' +
            'fi\n' +
            'export CHEZ="$SCHEME" IDRIS2_PREFIX="$OUT" IDRIS2_PACKAGE_PATH="$PKG_PATH"\n' +
            'export IDRIS2_DATA="$IDRIS_ROOT/idris2-$IDRIS_VER/support"\n' +
            'export IDRIS2_LIBS="$IDRIS_ROOT/idris2-$IDRIS_VER/lib"\n' +
            '(cd "$WORK/pkg" && "$SCHEME" --program "$SO" --quiet --build-dir "$WORK/build" --install "$(basename "$IPKG")")\n'
        )
        inputs = depset(
            direct = [ctx.file.ipkg] + ctx.files.srcs + ([ctx.file.ttc_version_file] if ctx.file.ttc_version_file else []),
            transitive = [seed.seed_tree_files, dep_dirs],
        )
        extra_args = [seed.chez_scheme.path, seed.idris2_so.path]
    elif mode == "native":
        rt = ctx.attr.runtime[NativeArchiveInfo] if ctx.attr.runtime else None
        rt_dir_path = rt.runtime_dir if rt else ""
        run_cmd = (
            'LLVM_BIN=$(cd "$(dirname "$CLANG")" && pwd -P)\n' +
            'GMP_ABS=$(cd "$(dirname "$GMP")" && pwd -P)/$(basename "$GMP")\n' +
            'RT_ABS=$(cd "$RT_DIR" && pwd -P)\n' +
            'DEP_FLAGS=""\n' +
            'for d in $DEP_DIRS; do DEP_FLAGS="$DEP_FLAGS --package-path $d/idris2-$IDRIS_VER"; done\n' +
            '(cd "$WORK/pkg" && "$COMPILER" --no-lto-cache --llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" --prefix "$OUT" $DEP_FLAGS --install-pkg "$(basename "$IPKG")")\n'
        )
        inputs = depset(
            direct = [ctx.file.ipkg] + ctx.files.srcs,
            transitive = [llvm.llvm_tree_files, dep_dirs, native_tc.compiler_files] + ([rt.runtime_files] if rt else []),
        )
        extra_args = [
            llvm.clang.path,
            llvm.gmp_archive.path,
            rt_dir_path,
            native_tc.compiler.path,
        ]
    else:
        fail("unsupported compiler_mode %r (expected 'seed' or 'native')" % mode)

    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-lib.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
OUT="$1"; IPKG="$2"; SRC_BASE="$3"; STAGE_ROOT="$4"; IDRIS_VER="$5"; PKG_PATH_LIST="$6"
shift 6
mkdir -p "$OUT/idris2-$IDRIS_VER" "$WORK/pkg" "$WORK/build"
cp -L "$IPKG" "$WORK/pkg/$(basename "$IPKG")"
""" + copy_fn + """
# Copy sources preserving relative paths under STAGE_ROOT.
for f in $SRCS; do copy_rel "$f" "$STAGE_ROOT" "$WORK/pkg"; done
PKG_PATH="$OUT/idris2-$IDRIS_VER"
for d in $DEP_DIRS; do PKG_PATH="$d/idris2-$IDRIS_VER:$PKG_PATH"; done
""" + (
        'SCHEME="$1"; SO="$2"; IDRIS_ROOT=$(dirname "$(dirname "$(dirname "$SO")")")\n'
        if mode == "seed" else
        'CLANG="$1"; GMP="$2"; RT_DIR="$3"; COMPILER="$4"\n'
    ) + run_cmd + """
BAD=$(find "$OUT" ! -type d ! \\( -type f -links 1 -size +0c \\))
[ -z "$BAD" ] || { echo "invalid package outputs: $BAD" >&2; exit 1; }
"""
    dep_paths = [d.path for d in dep_dirs.to_list()]
    ctx.actions.run_shell(
        mnemonic = "IdrisCompilePackage",
        inputs = inputs,
        outputs = [out_pfx],
        env = {
            "SRCS": " ".join([f.path for f in ctx.files.srcs]),
            "DEP_DIRS": " ".join(dep_paths),
            "TTC_VER_FILE": ctx.file.ttc_version_file.path if ctx.file.ttc_version_file else "",
        },
        command = script,
        arguments = [
            out_pfx.path,
            ctx.file.ipkg.path,
            src_base,
            stage_root,
            idris_ver,
            ":".join(dep_paths),
        ] + extra_args,
    )
    return [
        IdrisPackageInfo(
            package_name = pkg,
            version = ver,
            install_dir_name = "%s-%s" % (pkg, ver),
            compiler_mode = mode,
            prefix_dir = out_pfx,
            transitive_prefixes = depset([out_pfx], transitive = [dep_dirs]),
        ),
        DefaultInfo(files = depset([out_pfx])),
    ]

_idris_library_seed = rule(
    implementation = _idris_library_impl,
    attrs = {
        "package_name": attr.string(mandatory = True),
        "version": attr.string(mandatory = True),
        "source_dir": attr.string(default = ""),
        "ipkg": attr.label(mandatory = True, allow_single_file = True),
        "modules": attr.string_list(default = []),
        "srcs": attr.label_list(allow_files = True, mandatory = True),
        "deps": attr.label_list(providers = [IdrisPackageInfo]),
        "compiler_mode": attr.string(default = "seed", values = ["seed"]),
        "runtime": attr.label(providers = [NativeArchiveInfo]),
        "ttc_version_file": attr.label(allow_single_file = True),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:idris_seed_toolchain_type",
    ],
)

_idris_library_native = rule(
    implementation = _idris_library_impl,
    attrs = {
        "package_name": attr.string(mandatory = True),
        "version": attr.string(mandatory = True),
        "source_dir": attr.string(default = ""),
        "ipkg": attr.label(mandatory = True, allow_single_file = True),
        "modules": attr.string_list(default = []),
        "srcs": attr.label_list(allow_files = True, mandatory = True),
        "deps": attr.label_list(providers = [IdrisPackageInfo]),
        "compiler_mode": attr.string(default = "native", values = ["native"]),
        "runtime": attr.label(providers = [NativeArchiveInfo]),
        "ttc_version_file": attr.label(allow_single_file = True),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:idris_seed_toolchain_type",
        "//bazel/toolchains:idris_compiler_toolchain_type",
    ],
)

def idris_library(compiler_mode = "native", **kwargs):
    # Separate seed vs native rule avoids a circular dependency when building
    # the native compiler toolchain itself with the stage-0 seed.
    if compiler_mode == "seed":
        _idris_library_seed(compiler_mode = "seed", **kwargs)
    elif compiler_mode == "native":
        _idris_library_native(compiler_mode = "native", **kwargs)
    else:
        fail("unsupported compiler_mode %r (expected 'seed' or 'native')" % compiler_mode)

def _idris_binary_impl(ctx):
    mode = ctx.attr.compiler_mode
    llvm = ctx.toolchains["//bazel/toolchains:llvm_toolchain_type"].llvm
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    native_tc = ctx.toolchains["//bazel/toolchains:idris_compiler_toolchain_type"].compiler if mode == "native" else None
    rt = ctx.attr.runtime[NativeArchiveInfo] if ctx.attr.runtime else None
    out = ctx.actions.declare_file(ctx.label.name)
    out_so = ctx.actions.declare_file(ctx.label.name + ".so") if mode == "seed" else None
    out_uirm = ctx.actions.declare_file(ctx.label.name + ".uirm") if ctx.attr.save_request else None
    idris_ver = seed.idris_version
    dep_dirs = depset(transitive = [d[IdrisPackageInfo].transitive_prefixes for d in ctx.attr.deps])
    pkg_names = [d[IdrisPackageInfo].package_name for d in ctx.attr.deps]
    src_base = (ctx.label.package + "/" + ctx.attr.source_dir) if ctx.attr.source_dir else ctx.file.main.dirname
    proc_budget = ctx.attr._tool_processes[BuildIntSettingInfo].value
    rt_mode = ctx.attr.runtime_mode if ctx.attr.runtime_mode else ctx.attr._runtime_mode[BuildStrSettingInfo].value

    flags = []
    if ctx.attr.total:
        flags.append("--total")
    if rt_mode == "checked":
        flags.append("--checked")
    if not ctx.attr.optimize:
        flags.append("--no-opt")
    if not ctx.attr.enable_lto:
        flags.append("--no-lto")
    flags.append("--cgu=%d" % ctx.attr.cgu_count)
    flags.append("--no-lto-cache")
    flags.append("--tool-processes=%d" % proc_budget)
    for pn in pkg_names:
        flags.extend(["-p", pn])
    if out_uirm:
        flags.append("--save-request=$OUT_UIRM")

    copy_fn = _copy_preserving_rel_script("SRC_BASE", "WORK/src")
    if mode == "seed":
        build_step = (
            'export CHEZ="$SCHEME" IDRIS2_PACKAGE_PATH="$PKG_PATH"\n' +
            'export IDRIS2_DATA="$IDRIS_ROOT/idris2-$IDRIS_VER/support"\n' +
            'export IDRIS2_LIBS="$IDRIS_ROOT/idris2-$IDRIS_VER/lib"\n' +
            '(cd "$WORK/src" && "$SCHEME" --program "$SO" --quiet --build-dir "$WORK/build" --output-dir "$WORK/out" ' +
            (' '.join(["-p " + p for p in pkg_names])) +
            (' --total' if ctx.attr.total else '') +
            ' -o prog "$MAIN_REL")\n' +
            'SO_SRC=$(ls "$WORK"/out/prog_app/*.so | head -n 1)\n' +
            'cp -L "$SO_SRC" "$OUT_SO"\n' +
            'cat > "$OUT" <<\'EOF\'\n' +
            '#!/bin/sh\n' +
            'set -eu\n' +
            'DIR=$(cd "$(dirname "$0")" && pwd)\n' +
            'SO="$DIR/$(basename "$0").so"\n' +
            'SCHEME="${IDRIS_BAZEL_SCHEME:-}"\n' +
            '[ -n "$SCHEME" ] || SCHEME="${CHEZ:-scheme}"\n' +
            'exec "$SCHEME" --program "$SO" "$@"\n' +
            'EOF\n' +
            'chmod 755 "$OUT"\n'
        )
        inputs = depset(
            direct = [ctx.file.main] + ctx.files.srcs,
            transitive = [seed.seed_tree_files, dep_dirs],
        )
        extra_args = [seed.chez_scheme.path, seed.idris2_so.path]
    elif mode == "native":
        build_step = (
            'LLVM_BIN=$(cd "$(dirname "$CLANG")" && pwd -P)\n' +
            'GMP_ABS=$(cd "$(dirname "$GMP")" && pwd -P)/$(basename "$GMP")\n' +
            'RT_ABS=$(cd "$RT_DIR" && pwd -P)\n' +
            'DEP_FLAGS=""\n' +
            'for d in $DEP_DIRS; do DEP_FLAGS="$DEP_FLAGS --package-path $d/idris2-$IDRIS_VER"; done\n' +
            'OUT_ABS=$(cd "$(dirname "$OUT")" && pwd -P)/$(basename "$OUT")\n' +
            'OUT_UIRM_ABS=""\n' +
            '[ -n "$OUT_UIRM" ] && OUT_UIRM_ABS=$(cd "$(dirname "$OUT_UIRM")" && pwd -P)/$(basename "$OUT_UIRM")\n' +
            '(cd "$WORK/src" && "$COMPILER" --source-dir "$WORK/src" $DEP_FLAGS ' +
            '--llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" ' +
            ' '.join(flags).replace("$OUT_UIRM", "$OUT_UIRM_ABS") +
            ' "$WORK/src/$MAIN_REL" -o "$OUT_ABS")\n'
        )
        inputs = depset(
            direct = [ctx.file.main] + ctx.files.srcs,
            transitive = [llvm.llvm_tree_files, dep_dirs, native_tc.compiler_files] + ([rt.runtime_files] if rt else []),
        )
        extra_args = [
            llvm.clang.path,
            llvm.gmp_archive.path,
            rt.runtime_dir if rt else "",
            native_tc.compiler.path,
        ]
    else:
        fail("unsupported compiler_mode %r (expected 'seed' or 'native')" % mode)

    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-bin.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
OUT="$1"; OUT_UIRM="$2"; MAIN="$3"; SRC_BASE="$4"; IDRIS_VER="$5"
shift 5
mkdir -p "$WORK/src" "$WORK/build" "$WORK/out"
""" + copy_fn + """
for f in $SRCS; do copy_rel "$f" "$SRC_BASE" "$WORK/src"; done
copy_rel "$MAIN" "$SRC_BASE" "$WORK/src"
MAIN_REL="${MAIN#${SRC_BASE}/}"
[ "$MAIN_REL" != "$MAIN" ] || MAIN_REL="${MAIN##*/}"
PKG_PATH=""
for d in $DEP_DIRS; do PKG_PATH="${PKG_PATH:+$PKG_PATH:}$d/idris2-$IDRIS_VER"; done
""" + (
        'SCHEME="$1"; SO="$2"; IDRIS_ROOT=$(dirname "$(dirname "$(dirname "$SO")")")\n'
        if mode == "seed" else
        'CLANG="$1"; GMP="$2"; RT_DIR="$3"; COMPILER="$4"\n'
    ) + build_step + """
BAD=$(find "$OUT" ! -type d ! \\( -type f -links 1 -size +0c \\))
[ -z "$BAD" ] || { echo "invalid binary output: $BAD" >&2; exit 1; }
"""
    dep_paths = [d.path for d in dep_dirs.to_list()]
    outputs = [out] + ([out_so] if out_so else []) + ([out_uirm] if out_uirm else [])
    ctx.actions.run_shell(
        mnemonic = "IdrisLinkBinary",
        inputs = inputs,
        outputs = outputs,
        env = {
            "SRCS": " ".join([f.path for f in ctx.files.srcs]),
            "DEP_DIRS": " ".join(dep_paths),
            "OUT_SO": out_so.path if out_so else "",
        },
        command = script,
        arguments = [
            out.path,
            out_uirm.path if out_uirm else "",
            ctx.file.main.path,
            src_base,
            idris_ver,
        ] + extra_args,
    )
    rf = ctx.runfiles(files = ([out_so, seed.chez_scheme] if out_so else []))
    return [DefaultInfo(executable = out, files = depset(outputs), runfiles = rf)]

_idris_binary_seed = rule(
    implementation = _idris_binary_impl,
    executable = True,
    attrs = {
        "main": attr.label(mandatory = True, allow_single_file = True),
        "source_dir": attr.string(default = ""),
        "srcs": attr.label_list(allow_files = True, mandatory = True),
        "deps": attr.label_list(providers = [IdrisPackageInfo]),
        "runtime": attr.label(providers = [NativeArchiveInfo]),
        "compiler_mode": attr.string(default = "seed", values = ["seed"]),
        "runtime_mode": attr.string(default = "", values = ["", "release", "checked"]),
        "cgu_count": attr.int(default = 1),
        "optimize": attr.bool(default = True),
        "enable_lto": attr.bool(default = True),
        "total": attr.bool(default = False),
        "save_request": attr.bool(default = False),
        "_tool_processes": attr.label(default = "//bazel/settings:tool_processes"),
        "_runtime_mode": attr.label(default = "//bazel/settings:runtime_mode"),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:idris_seed_toolchain_type",
    ],
)

_idris_binary_native = rule(
    implementation = _idris_binary_impl,
    executable = True,
    attrs = {
        "main": attr.label(mandatory = True, allow_single_file = True),
        "source_dir": attr.string(default = ""),
        "srcs": attr.label_list(allow_files = True, mandatory = True),
        "deps": attr.label_list(providers = [IdrisPackageInfo]),
        "runtime": attr.label(providers = [NativeArchiveInfo]),
        "compiler_mode": attr.string(default = "native", values = ["native"]),
        "runtime_mode": attr.string(default = "", values = ["", "release", "checked"]),
        "cgu_count": attr.int(default = 1),
        "optimize": attr.bool(default = True),
        "enable_lto": attr.bool(default = True),
        "total": attr.bool(default = False),
        "save_request": attr.bool(default = False),
        "_tool_processes": attr.label(default = "//bazel/settings:tool_processes"),
        "_runtime_mode": attr.label(default = "//bazel/settings:runtime_mode"),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:idris_seed_toolchain_type",
        "//bazel/toolchains:idris_compiler_toolchain_type",
    ],
)

def idris_binary(compiler_mode = "native", **kwargs):
    # Separate seed vs native rule avoids a circular dependency when building
    # the native compiler toolchain itself with the stage-0 seed.
    if compiler_mode == "seed":
        _idris_binary_seed(compiler_mode = "seed", **kwargs)
    elif compiler_mode == "native":
        _idris_binary_native(compiler_mode = "native", **kwargs)
    else:
        fail("unsupported compiler_mode %r (expected 'seed' or 'native')" % compiler_mode)

def _stage_artifact_impl(ctx):
    return [DefaultInfo(files = ctx.attr.target[0].files)]

_stage_artifact = rule(
    implementation = _stage_artifact_impl,
    attrs = {
        "target": attr.label(mandatory = True, cfg = stage_transition),
        "target_stage": attr.string(mandatory = True, values = ["seed", "stage1", "stage2", "stage3"]),
    },
)

def _runtime_variant_impl(ctx):
    return [DefaultInfo(files = ctx.attr.target[0].files)]

runtime_variant = rule(
    implementation = _runtime_variant_impl,
    attrs = {
        "target": attr.label(mandatory = True, cfg = runtime_mode_transition),
        "target_runtime_mode": attr.string(mandatory = True, values = ["release", "checked"]),
    },
)

def _self_host_parity_test_impl(ctx):
    runner = ctx.actions.declare_file(ctx.label.name + ".sh")
    s2 = ctx.files.stage2
    s3 = ctx.files.stage3
    oracle_sp = ctx.executable.parity_oracle.short_path
    s2_sp = s2[0].short_path if s2 else ""
    s3_sp = s3[0].short_path if s3 else ""
    ctx.actions.write(
        output = runner,
        content = """#!/bin/sh
set -eu
ORACLE="${{1:-{oracle}}}"
STAGE2="${{2:-{s2}}}"
STAGE3="${{3:-{s3}}}"
"$ORACLE" --self-test
test -s "$STAGE2" && test -s "$STAGE3"
cmp "$STAGE2" "$STAGE3"
""".format(oracle = oracle_sp, s2 = s2_sp, s3 = s3_sp),
        is_executable = True,
    )
    return [DefaultInfo(
        executable = runner,
        runfiles = ctx.runfiles(files = [ctx.executable.parity_oracle] + s2 + s3),
    )]

_self_host_parity_test_rule = rule(
    implementation = _self_host_parity_test_impl,
    test = True,
    attrs = {
        "stage2": attr.label(mandatory = True),
        "stage3": attr.label(mandatory = True),
        "parity_oracle": attr.label(mandatory = True, executable = True, cfg = "exec"),
    },
)

def self_host_parity_test(name, compiler_target, parity_oracle):
    _stage_artifact(name = name + "_stage2", target = compiler_target, target_stage = "stage2")
    _stage_artifact(name = name + "_stage3", target = compiler_target, target_stage = "stage3")
    _self_host_parity_test_rule(
        name = name,
        stage2 = ":" + name + "_stage2",
        stage3 = ":" + name + "_stage3",
        parity_oracle = parity_oracle,
    )
