# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
load("//bazel:runtime.bzl", "NativeArchiveInfo")
load("//bazel:settings.bzl", "BuildIntSettingInfo", "BuildStrSettingInfo")
load("//bazel:toolchain.bzl", "IdrisStageInfo")

IdrisPackageInfo = provider(
    doc = "Installed Idris 2 package prefix and declared raw sources for stage-local rebuilds.",
    fields = {
        "package_name": "str",
        "version": "str",
        "install_dir_name": "str",
        "compiler_mode": "str: 'seed' or 'native'",
        "prefix_dir": "File (tree artifact)",
        "transitive_prefixes": "depset[File]",
        "ipkg_file": "File (or None for stdlib packages sourced from seed toolchain)",
        "stage_root": "str",
        "raw_srcs": "depset[File]",
        "ttc_version_file": "File (or None)",
        "transitive_packages": "depset[IdrisPackageInfo]",
    },
)

# Preserves relative paths beneath source_dir (never flattens with basename)
# and provides abs_path() for resolving execroot paths BEFORE any cd.
# Declared package copying delegates to `self_plan_tool` (`--dump-ipkg-json`),
# eliminating every duplicate awk .ipkg parser.
_SHA256_RESOLVE = 'if [ "$(uname -s)" = Darwin ]; then if [ -x /opt/local/bin/gsha256sum ]; then echo /opt/local/bin/gsha256sum; elif command -v gsha256sum >/dev/null 2>&1; then command -v gsha256sum; else echo "shasum -a 256"; fi; else command -v sha256sum; fi'

_STAGE_HELPERS = """EXECROOT="$PWD"
abs_path() { case "$1" in /*) printf '%s\\n' "$1";; *) printf '%s/%s\\n' "$EXECROOT" "$1";; esac; }
seed_env() {
  SCHEME=$(abs_path "$1"); SO=$(abs_path "$2")
  app=$(dirname "$SO"); IDRIS_ROOT=$(dirname "$(dirname "$app")")
  export CHEZ="$SCHEME" LD_LIBRARY_PATH="$app" DYLD_LIBRARY_PATH="$app" IDRIS2_INC_SRC="$app"
  export IDRIS2_DATA="$IDRIS_ROOT/idris2-$IDRIS_VER/support" IDRIS2_LIBS="$IDRIS_ROOT/idris2-$IDRIS_VER/lib"
}
copy_rel() {
  local src="$1"; local sdir="$2"; local dst="$3"
  local rel="${src#${sdir}/}"
  [ "$rel" != "$src" ] || rel="${src##*/}"
  mkdir -p "$dst/$(dirname "$rel")"
  cp -L "$src" "$dst/$rel"
}
"""

_RESOLVE_NATIVE_TOOLS = (
    'LLVM_BIN=$(cd "$(dirname "$CLANG")" && pwd -P)\n' +
    'GMP_ABS=$(cd "$(dirname "$GMP")" && pwd -P)/$(basename "$GMP")\n' +
    'RT_ABS=$(cd "$RT_DIR" && pwd -P)\n' +
    'COMPILER_ABS=$(abs_path "$COMPILER")\n' +
    'DEP_FLAGS=""\n' +
    'for d in $DEP_DIRS; do DEP_FLAGS="$DEP_FLAGS --package-path $(abs_path "$d")/idris2-$IDRIS_VER"; done\n'
)

def _assert_clean_outputs(targets, label):
    return (
        'BAD=$(find ' + targets + ' ! -type d ! \\( -type f -links 1 -size +0c \\))\n' +
        '[ -z "$BAD" ] || { echo "invalid ' + label + ': $BAD" >&2; exit 1; }\n'
    )

_SEED_TOOLCHAINS = [
    "//bazel/toolchains:llvm_toolchain_type",
    "//bazel/toolchains:idris_seed_toolchain_type",
]

_NATIVE_TOOLCHAINS = _SEED_TOOLCHAINS + [
    "//bazel/toolchains:idris_compiler_toolchain_type",
]

_LIBRARY_ATTRS = {
    "package_name": attr.string(mandatory = True),
    "version": attr.string(mandatory = True),
    "source_dir": attr.string(default = ""),
    "ipkg": attr.label(mandatory = True, allow_single_file = True),
    "srcs": attr.label_list(allow_files = True, mandatory = True),
    "deps": attr.label_list(providers = [IdrisPackageInfo]),
    "runtime": attr.label(providers = [NativeArchiveInfo]),
    "ttc_version_file": attr.label(allow_single_file = True),
    "manifest_tool": attr.label(executable = True, cfg = "exec"),
}

_BINARY_ATTRS = {
    "main": attr.label(mandatory = True, allow_single_file = True),
    "source_dir": attr.string(default = ""),
    "srcs": attr.label_list(allow_files = True, mandatory = True),
    "deps": attr.label_list(providers = [IdrisPackageInfo]),
    "runtime": attr.label(providers = [NativeArchiveInfo]),
    "runtime_mode": attr.string(default = "", values = ["", "release", "checked"]),
    "cgu_count": attr.int(default = 1),
    "total": attr.bool(default = False),
    "save_request": attr.bool(default = False),
    "chez_support_builder": attr.label(executable = True, cfg = "exec"),
    "_tool_processes": attr.label(default = "//bazel/settings:tool_processes"),
    "_runtime_mode": attr.label(default = "//bazel/settings:runtime_mode"),
}

def _idris_seed_stdlib_impl(ctx):
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    out_pfx = ctx.actions.declare_directory(ctx.label.name + "_prefix")
    ver = ctx.attr.version
    pkg = ctx.attr.package_name
    dep_dirs = depset(transitive = [d[IdrisPackageInfo].transitive_prefixes for d in ctx.attr.deps])
    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-stdlib.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
""" + _STAGE_HELPERS + """
OUT=$(abs_path "$1"); PKG="$4"; IDRIS_VER="$5"
seed_env "$2" "$3"
shift 5
PKG_DIR="$IDRIS_ROOT/src/libs/$PKG"
PKG_PATH="$OUT/idris2-$IDRIS_VER"
mkdir -p "$PKG_PATH"
for d in "$@"; do PKG_PATH="$(abs_path "$d")/idris2-$IDRIS_VER:$PKG_PATH"; done
cp -RL "$PKG_DIR" "$WORK/$PKG"
export IDRIS2_PREFIX="$OUT" IDRIS2_PACKAGE_PATH="$PKG_PATH"
(cd "$WORK/$PKG" && "$SCHEME" --program "$SO" --quiet --build-dir "$WORK/build" --install "$PKG.ipkg")
""" + _assert_clean_outputs('"$OUT"', "stdlib outputs")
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
            ipkg_file = None,
            stage_root = "",
            raw_srcs = depset(),
            ttc_version_file = None,
            transitive_packages = depset(),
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

    if mode == "seed":
        run_cmd = (
            'if [ -n "$TTC_VER_FILE" ] && [ -f "$WORK/pkg/src/Core/Identity.idr" ]; then\n' +
            '  chmod u+w "$WORK/pkg/src/Core/Identity.idr"\n' +
            '  printf "ttcVersion = %s\\n" "$(cat "$TTC_VER_FILE")" >> "$WORK/pkg/src/Core/Identity.idr"\n' +
            'fi\n' +
            'export IDRIS2_PREFIX="$OUT" IDRIS2_PACKAGE_PATH="$PKG_PATH"\n' +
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
            _RESOLVE_NATIVE_TOOLS +
            '(cd "$WORK/pkg" && "$COMPILER_ABS" --no-lto-cache --llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" --prefix "$OUT" $DEP_FLAGS --install-pkg "$(basename "$IPKG")")\n'
        )
        inputs = depset(
            direct = [ctx.file.ipkg, native_tc.parity_receipt] + ctx.files.srcs,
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

    if ctx.attr.manifest_tool != None:
        inputs = depset(transitive = [inputs, ctx.attr.manifest_tool[DefaultInfo].files, ctx.attr.manifest_tool[DefaultInfo].default_runfiles.files, seed.seed_tree_files])
        stage_pkg_cmd = (
            'IDRIS_ROOT_PLAN=$(dirname "$(dirname "$(dirname "$(abs_path "$PLAN_SO")")")")\n' +
            'IDRIS_BAZEL_SCHEME="$(abs_path "$PLAN_SCHEME")" IDRIS_BAZEL_IDRIS2_SO="$(abs_path "$PLAN_SO")" ' +
            'IDRIS2_DATA="$IDRIS_ROOT_PLAN/idris2-$IDRIS_VER/support" IDRIS2_LIBS="$IDRIS_ROOT_PLAN/idris2-$IDRIS_VER/lib" ' +
            '"$(abs_path "$MANIFEST_TOOL")" copy-pkg "$WORK/plan" "$(abs_path "$IPKG")" "$(abs_path "$STAGE_ROOT")" "$WORK/pkg"\n'
        )
    else:
        stage_pkg_cmd = (
            'cp -L "$(abs_path "$IPKG")" "$WORK/pkg/$(basename "$IPKG")"\n' +
            'for f in $SRCS; do copy_rel "$f" "$STAGE_ROOT" "$WORK/pkg"; done\n'
        )

    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-lib.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
OUT="$1"; IPKG="$2"; SRC_BASE="$3"; STAGE_ROOT="$4"; IDRIS_VER="$5"; PKG_PATH_LIST="$6"
shift 6
mkdir -p "$OUT/idris2-$IDRIS_VER" "$WORK/pkg" "$WORK/build" "$WORK/plan"
""" + _STAGE_HELPERS + """
OUT=$(abs_path "$OUT")
""" + stage_pkg_cmd + """
PKG_PATH="$OUT/idris2-$IDRIS_VER"
for d in $DEP_DIRS; do PKG_PATH="$(abs_path "$d")/idris2-$IDRIS_VER:$PKG_PATH"; done
""" + (
        'seed_env "$1" "$2"\n'
        if mode == "seed" else
        'CLANG="$(abs_path "$1")"; GMP="$(abs_path "$2")"; RT_DIR="$(abs_path "$3")"; COMPILER="$(abs_path "$4")"\n'
    ) + run_cmd + _assert_clean_outputs('"$OUT"', "package outputs")
    dep_paths = [d.path for d in dep_dirs.to_list()] + ([native_tc.prefix_dir.path] if mode == "native" else [])
    ctx.actions.run_shell(
        mnemonic = "IdrisCompilePackage",
        inputs = inputs,
        outputs = [out_pfx],
        env = {
            "SRCS": " ".join([f.path for f in ctx.files.srcs]),
            "DEP_DIRS": " ".join(dep_paths),
            "TTC_VER_FILE": ctx.file.ttc_version_file.path if ctx.file.ttc_version_file else "",
            "MANIFEST_TOOL": ctx.executable.manifest_tool.path if ctx.attr.manifest_tool != None else "",
            "PLAN_SCHEME": seed.chez_scheme.path,
            "PLAN_SO": seed.idris2_so.path,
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
    dep_pkgs = depset(transitive = [d[IdrisPackageInfo].transitive_packages for d in ctx.attr.deps])
    info = IdrisPackageInfo(
        package_name = pkg,
        version = ver,
        install_dir_name = "%s-%s" % (pkg, ver),
        compiler_mode = mode,
        prefix_dir = out_pfx,
        transitive_prefixes = depset([out_pfx], transitive = [dep_dirs]),
        ipkg_file = ctx.file.ipkg,
        stage_root = stage_root,
        raw_srcs = depset(ctx.files.srcs),
        ttc_version_file = ctx.file.ttc_version_file,
        transitive_packages = depset(direct = [d[IdrisPackageInfo] for d in ctx.attr.deps if d[IdrisPackageInfo].ipkg_file != None], transitive = [dep_pkgs]),
    )
    return [info, DefaultInfo(files = depset([out_pfx]))]

_idris_library_seed = rule(
    implementation = _idris_library_impl,
    attrs = dict(_LIBRARY_ATTRS, compiler_mode = attr.string(default = "seed", values = ["seed"])),
    toolchains = _SEED_TOOLCHAINS,
)

_idris_library_native = rule(
    implementation = _idris_library_impl,
    attrs = dict(_LIBRARY_ATTRS, compiler_mode = attr.string(default = "native", values = ["native"])),
    toolchains = _NATIVE_TOOLCHAINS,
)

def idris_library(compiler_mode = "native", **kwargs):
    # Separate seed vs native rule avoids a circular dependency when building
    # the native compiler toolchain itself with the stage-0 seed.
    # `idris-json` bootstraps `self_plan_tool` directly (no awk, no cycle).
    if kwargs.get("package_name") != "idris-json":
        kwargs.setdefault("manifest_tool", "//tools/idris:self_plan_tool")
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
    app = ctx.label.name + "_app/"
    out_so = ctx.actions.declare_file(app + "prog.so") if mode == "seed" else None
    compose_support = (mode == "seed" and ctx.attr.chez_support_builder != None and rt != None)
    support_name = "libidris2_support." + ("dylib" if llvm.platform_kind == "apple" else "so")
    out_support = ctx.actions.declare_file(app + support_name) if mode == "seed" else None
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
    flags.append("--cgu=%d" % ctx.attr.cgu_count)
    flags.append("--no-lto-cache")
    flags.append("--tool-processes=%d" % proc_budget)
    for pn in pkg_names:
        flags.extend(["-p", pn])
    if out_uirm:
        flags.append("--save-request=$OUT_UIRM")

    if mode == "seed":
        if ctx.attr.runtime_mode != "":
            fail("seed binary %s must not set runtime_mode=%r" % (ctx.label.name, ctx.attr.runtime_mode))
        if ctx.attr.cgu_count != 1:
            fail("seed binary %s must not set cgu_count=%d" % (ctx.label.name, ctx.attr.cgu_count))
        if ctx.attr.save_request:
            fail("seed binary %s must not set save_request=True" % ctx.label.name)
        support_step = 'cp -L "$IDRIS2_INC_SRC/' + support_name + '" "$(abs_path "$OUT_SUPPORT")"\n'
        seed_direct = [ctx.file.main] + ctx.files.srcs
        seed_trans = [seed.seed_tree_files, dep_dirs]
        extra_args = [seed.chez_scheme.path, seed.idris2_so.path]
        if compose_support:
            support_step = (
                'SUPPORT_BUILDER_ABS="$(abs_path "$SUPPORT_BUILDER")"\n' +
                'LLVM_BIN=$(cd "$(dirname "$(abs_path "$CLANG")")" && pwd -P)\n' +
                'GMP_ABS="$(abs_path "$GMP")"\n' +
                'RT_ABS="$(abs_path "$RT_DIR")"\n' +
                'STOCK_A_ABS="$(abs_path "$STOCK_A")"\n' +
                'mkdir -p "$WORK/support"\n' +
                'IDRIS_BAZEL_SCHEME="$SCHEME" "$SUPPORT_BUILDER_ABS" --chez-support "$TRIPLE" "$PAGE_SIZE" "$WORK/support" "$LLVM_BIN" "$GMP_ABS" "$RT_ABS" "$STOCK_A_ABS"\n' +
                'cp -L "$WORK/support/' + support_name + '" "$(abs_path "$OUT_SUPPORT")"\n'
            )
            seed_trans.extend([
                llvm.llvm_tree_files,
                rt.runtime_files,
                ctx.attr.chez_support_builder[DefaultInfo].files,
                ctx.attr.chez_support_builder[DefaultInfo].default_runfiles.files,
            ])
            extra_args.extend([
                ctx.executable.chez_support_builder.path,
                llvm.clang.path,
                llvm.gmp_archive.path,
                rt.runtime_dir,
                seed.support_archive.path,
                llvm.triple,
                str(llvm.page_size),
            ])
        build_step = (
            'export IDRIS2_PACKAGE_PATH="$PKG_PATH"\n' +
            '(cd "$WORK/src" && "$SCHEME" --program "$SO" --quiet --build-dir "$WORK/build" --output-dir "$WORK/out" ' +
            (' '.join(["-p " + p for p in pkg_names])) +
            (' --total' if ctx.attr.total else '') +
            ' -o prog "$MAIN_REL")\n' +
            'cp -L "$WORK/out/prog_app/prog.so" "$(abs_path "$OUT_SO")"\n' +
            support_step +
            'cat > "$(abs_path "$OUT")" <<\'EOF\'\n' +
            '#!/bin/sh\n' +
            'set -eu\n' +
            'DIR=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")_app\n' +
            'export LD_LIBRARY_PATH="$DIR" DYLD_LIBRARY_PATH="$DIR" IDRIS2_INC_SRC="$DIR"\n' +
            'SCHEME="${IDRIS_BAZEL_SCHEME:-}"\n' +
            '[ -n "$SCHEME" ] || { echo "missing IDRIS_BAZEL_SCHEME" >&2; exit 1; }\n' +
            'exec "$SCHEME" --program "$DIR/prog.so" "$@"\n' +
            'EOF\n' +
            'chmod 755 "$(abs_path "$OUT")"\n'
        )
        inputs = depset(direct = seed_direct, transitive = seed_trans)
    elif mode == "native":
        build_step = (
            _RESOLVE_NATIVE_TOOLS +
            'OUT_ABS=$(cd "$(dirname "$OUT")" && pwd -P)/$(basename "$OUT")\n' +
            'OUT_UIRM_ABS=""\n' +
            '[ -n "$OUT_UIRM" ] && OUT_UIRM_ABS=$(cd "$(dirname "$OUT_UIRM")" && pwd -P)/$(basename "$OUT_UIRM")\n' +
            '(cd "$WORK/src" && "$COMPILER_ABS" --source-dir "$WORK/src" $DEP_FLAGS ' +
            '--llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" ' +
            ' '.join(flags).replace("$OUT_UIRM", "$OUT_UIRM_ABS") +
            ' "$WORK/src/$MAIN_REL" -o "$OUT_ABS")\n'
        )
        inputs = depset(
            direct = [ctx.file.main, native_tc.parity_receipt] + ctx.files.srcs,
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
""" + _STAGE_HELPERS + """
for f in $SRCS; do copy_rel "$f" "$SRC_BASE" "$WORK/src"; done
copy_rel "$MAIN" "$SRC_BASE" "$WORK/src"
MAIN_REL="${MAIN#${SRC_BASE}/}"
[ "$MAIN_REL" != "$MAIN" ] || MAIN_REL="${MAIN##*/}"
PKG_PATH=""
for d in $DEP_DIRS; do PKG_PATH="${PKG_PATH:+$PKG_PATH:}$(abs_path "$d")/idris2-$IDRIS_VER"; done
""" + (
        'seed_env "$1" "$2"\n' +
        ('SUPPORT_BUILDER="$3"; CLANG="$4"; GMP="$5"; RT_DIR="$6"; STOCK_A="$7"; TRIPLE="$8"; PAGE_SIZE="$9"\n' if compose_support else '')
        if mode == "seed" else
        'CLANG="$(abs_path "$1")"; GMP="$(abs_path "$2")"; RT_DIR="$(abs_path "$3")"; COMPILER="$(abs_path "$4")"\n'
    ) + build_step + _assert_clean_outputs('"$OUT"', "binary output")
    dep_paths = [d.path for d in dep_dirs.to_list()] + ([native_tc.prefix_dir.path] if mode == "native" else [])
    outputs = [out] + ([out_so] if out_so else []) + ([out_support] if out_support else []) + ([out_uirm] if out_uirm else [])
    ctx.actions.run_shell(
        mnemonic = "IdrisLinkBinary",
        inputs = inputs,
        outputs = outputs,
        env = {
            "SRCS": " ".join([f.path for f in ctx.files.srcs]),
            "DEP_DIRS": " ".join(dep_paths),
            "OUT_SO": out_so.path if out_so else "",
            "OUT_SUPPORT": out_support.path if out_support else "",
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
    rf = ctx.runfiles(files = ([out_so, seed.chez_scheme] if out_so else []) + ([out_support] if out_support else []))
    return [DefaultInfo(executable = out, files = depset(outputs), runfiles = rf)]

_idris_binary_seed = rule(
    implementation = _idris_binary_impl,
    executable = True,
    attrs = dict(_BINARY_ATTRS, compiler_mode = attr.string(default = "seed", values = ["seed"])),
    toolchains = _SEED_TOOLCHAINS,
)

_idris_binary_native = rule(
    implementation = _idris_binary_impl,
    executable = True,
    attrs = dict(_BINARY_ATTRS, compiler_mode = attr.string(default = "native", values = ["native"])),
    toolchains = _NATIVE_TOOLCHAINS,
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

def _collect_packages(direct_pkgs):
    ordered = []
    seen = {}
    for p in direct_pkgs:
        for t in p.transitive_packages.to_list() + [p]:
            if t.ipkg_file != None and t.package_name not in seen:
                seen[t.package_name] = True
                ordered.append(t)
    return ordered

def _checker_ttc_version_impl(ctx):
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    out = ctx.actions.declare_file(ctx.label.name + ".txt")
    pkgs = _collect_packages([d[IdrisPackageInfo] for d in ctx.attr.deps])
    direct = [ctx.file.ipkg] + ctx.files.srcs
    trans = [
        seed.seed_tree_files,
        seed.prelude_srcs,
        seed.base_srcs,
        ctx.attr.self_plan_tool[DefaultInfo].files,
        ctx.attr.self_plan_tool[DefaultInfo].default_runfiles.files,
    ]
    map_args = []
    for p in pkgs:
        direct.append(p.ipkg_file)
        trans.append(p.raw_srcs)
        map_args.extend([p.package_name, p.stage_root])
    script = """set -eu
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-chk-id.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
""" + _STAGE_HELPERS + """
OUT="$(abs_path "$1")"; IPKG="$(abs_path "$2")"; TOOL="$(abs_path "$3")"
SCHEME="$(abs_path "$4")"; SO="$(abs_path "$5")"; IDRIS_VER="$6"
shift 6
IDRIS_ROOT=$(dirname "$(dirname "$(dirname "$SO")")")
export IDRIS_BAZEL_SCHEME="$SCHEME"
export IDRIS_BAZEL_IDRIS2_SO="$SO"
export IDRIS2_DATA="$IDRIS_ROOT/idris2-$IDRIS_VER/support"
export IDRIS2_LIBS="$IDRIS_ROOT/idris2-$IDRIS_VER/lib"
export IDRIS_LLVM_SHA256=$(""" + _SHA256_RESOLVE + """)
IPKG_DIR=$(dirname "$IPKG")
set -- "$TOOL" checker-identity "$WORK" "$IPKG_DIR/src" \\
  --map "idris-llvm-checker=$IPKG_DIR" \\
  --map "prelude=$IDRIS_ROOT/src/libs/prelude" \\
  --map "base=$IDRIS_ROOT/src/libs/base"
while [ -n "${MAP_PAIRS:-}" ]; do
  name="${MAP_PAIRS%%|*}"; rest="${MAP_PAIRS#*|}"
  dir="${rest%%||*}"; if [ "$dir" = "$rest" ]; then MAP_PAIRS=""; else MAP_PAIRS="${rest#*||}"; fi
  set -- "$@" --map "$name=$(abs_path "$dir")"
done
"$@" > "$OUT"
[ -s "$OUT" ] || { echo "empty checker ttcVersion output" >&2; exit 1; }
"""
    pair_str = "||".join([map_args[i] + "|" + map_args[i + 1] for i in range(0, len(map_args), 2)])
    ctx.actions.run_shell(
        mnemonic = "IdrisCheckerIdentity",
        inputs = depset(direct = direct, transitive = trans),
        outputs = [out],
        env = {"MAP_PAIRS": pair_str},
        command = script,
        arguments = [
            out.path,
            ctx.file.ipkg.path,
            ctx.executable.self_plan_tool.path,
            seed.chez_scheme.path,
            seed.idris2_so.path,
            seed.idris_version,
        ],
    )
    return [DefaultInfo(files = depset([out]))]

checker_ttc_version = rule(
    implementation = _checker_ttc_version_impl,
    attrs = {
        "ipkg": attr.label(mandatory = True, allow_single_file = True),
        "srcs": attr.label_list(allow_files = True, mandatory = True),
        "deps": attr.label_list(providers = [IdrisPackageInfo]),
        "self_plan_tool": attr.label(mandatory = True, executable = True, cfg = "exec"),
    },
    toolchains = ["//bazel/toolchains:idris_seed_toolchain_type"],
)

def _idris_self_host_stage_impl(ctx):
    if (ctx.attr.prev_stage == None) == (ctx.attr.seed_compiler == None):
        fail("idris_self_host_stage %s requires exactly one of prev_stage or seed_compiler" % ctx.label.name)

    stage_name = ctx.attr.stage_name
    llvm = ctx.toolchains["//bazel/toolchains:llvm_toolchain_type"].llvm
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    rt = ctx.attr.runtime[NativeArchiveInfo]
    proc_budget = ctx.attr._tool_processes[BuildIntSettingInfo].value
    is_seed = ctx.attr.prev_stage == None

    out_bin = ctx.actions.declare_file(ctx.label.name)
    out_uirm = ctx.actions.declare_file(ctx.label.name + ".uirm")
    out_build = ctx.actions.declare_directory(ctx.label.name + ".idris-build")
    out_pfx = ctx.actions.declare_directory(ctx.label.name + "_prefix")
    out_expected = ctx.actions.declare_file(ctx.label.name + ".interfaces")

    pkgs = _collect_packages([d[IdrisPackageInfo] for d in ctx.attr.packages + ctx.attr.clients])
    src_base = (ctx.label.package + "/" + ctx.attr.source_dir) if ctx.attr.source_dir else ctx.file.main.dirname

    # Every stage installs prelude, base, and all declared packages from raw
    # source into its own fresh prefix using ONLY the preceding stage's compiler.
    # No TTC or prefix directory is ever shared between stages.
    pkg_steps = []
    input_depsets = [
        llvm.llvm_tree_files,
        rt.runtime_files,
        seed.seed_tree_files,
        seed.prelude_srcs,
        seed.base_srcs,
        ctx.attr._payload_oracle[DefaultInfo].files,
        ctx.attr._payload_oracle[DefaultInfo].default_runfiles.files,
        ctx.attr._self_plan_tool[DefaultInfo].files,
        ctx.attr._self_plan_tool[DefaultInfo].default_runfiles.files,
    ]
    direct_inputs = [ctx.file.main, ctx.file.front_ipkg] + ctx.files.srcs

    if is_seed:
        prev_exe = ctx.executable.seed_compiler
        input_depsets.append(ctx.attr.seed_compiler[DefaultInfo].files)
        input_depsets.append(ctx.attr.seed_compiler[DefaultInfo].default_runfiles.files)
    else:
        prev_info = ctx.attr.prev_stage[IdrisStageInfo]
        prev_exe = prev_info.executable
        direct_inputs.append(prev_info.payload)

    # Determine stdlib source roots from seed toolchain raw sources (no TTCs).
    # Order is strictly prelude -> base -> topological package list.
    for std_name in ["prelude", "base"]:
        pkg_steps.append(
            """mkdir -p "$WORK/pkgs/{name}"
cp -RL "$IDRIS_ROOT/src/libs/{name}/." "$WORK/pkgs/{name}/"
"$PLAN_TOOL" interfaces "$WORK/pkgs/{name}/{name}.ipkg" "$WORK/ifaces/{name}.interfaces"
install_pkg "{name}" "$WORK/pkgs/{name}/{name}.ipkg"
""".format(name = std_name)
        )

    for p in pkgs:
        direct_inputs.append(p.ipkg_file)
        input_depsets.append(p.raw_srcs)
        if p.ttc_version_file:
            direct_inputs.append(p.ttc_version_file)
        copy_lines = [
            '"$PLAN_TOOL" copy-pkg "$WORK/plan" "$(abs_path "{ipkg}")" "$(abs_path "{sroot}")" "$WORK/pkgs/{name}" "$WORK/ifaces/{name}.interfaces"'.format(
                ipkg = p.ipkg_file.path, sroot = p.stage_root, name = p.package_name
            ),
        ]
        if p.ttc_version_file:
            copy_lines.append(
                """identity="$WORK/pkgs/{name}/src/Core/Identity.idr"
chmod u+w "$identity"
printf 'ttcVersion = %s\\n' "$(cat "$(abs_path "{tv}")")" >> "$identity"
""".format(name = p.package_name, tv = p.ttc_version_file.path)
            )
        copy_lines.append('install_pkg "{name}" "$WORK/pkgs/{name}/$(basename "{ipkg}")"'.format(
            name = p.package_name, ipkg = p.ipkg_file.path
        ))
        pkg_steps.append("\n".join(copy_lines) + "\n")

    pkg_flags = " ".join(["-p " + d[IdrisPackageInfo].package_name for d in ctx.attr.packages])
    script = """set -eu
unset IDRIS2_PREFIX IDRIS2_PACKAGE_PATH IDRIS2_PATH IDRIS2_DATA IDRIS2_LIBS DESTDIR
""" + _STAGE_HELPERS + """
WORK="$EXECROOT/_stage_front"
rm -rf "$WORK"
trap 'rm -rf "$WORK"' EXIT
OUT_BIN_ABS="$(abs_path "$1")"; OUT_UIRM_ABS="$(abs_path "$2")"
OUT_BUILD_ABS="$(abs_path "$3")"; OUT_PFX_ABS="$(abs_path "$4")"
MAIN="$(abs_path "$5")"; SRC_BASE="$6"; PREV="$(abs_path "$7")"
CLANG="$(abs_path "$8")"; GMP_ABS="$(abs_path "$9")"; RT_ABS="$(abs_path "${10}")"
SO="$(abs_path "${11}")"
ORACLE="$(abs_path "${12}")"; ORACLE_SCHEME="$(abs_path "${13}")"; PLATFORM_KIND="${14}"
OUT_EXP_ABS="$(abs_path "$OUT_EXPECTED")"
PLAN_TOOL="$(abs_path "$SELF_PLAN_TOOL")"
FRONT_IPKG_ABS="$(abs_path "$FRONT_IPKG")"
LLVM_BIN=$(cd "$(dirname "$CLANG")" && pwd -P)
IDRIS_ROOT=$(dirname "$(dirname "$(dirname "$SO")")")
export IDRIS_BAZEL_SCHEME="$ORACLE_SCHEME"
export IDRIS_BAZEL_IDRIS2_SO="$SO"
export IDRIS2_DATA="$IDRIS_ROOT/idris2-$IDRIS_VER/support"
export IDRIS2_LIBS="$IDRIS_ROOT/idris2-$IDRIS_VER/lib"
mkdir -p "$OUT_BUILD_ABS" "$OUT_PFX_ABS" "$WORK/pkgs" "$WORK/front" "$WORK/out" "$WORK/plan" "$WORK/ifaces"
: > "$OUT_EXP_ABS"
install_pkg() {
  pkg_name="$1"
  pkg_file="$2"
  pkg_dir=$(dirname "$pkg_file")
  (cd "$pkg_dir" && "$PREV" --no-lto-cache --llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" --prefix "$OUT_PFX_ABS" --install-pkg "$(basename "$pkg_file")")
  metadata=$(find "$OUT_PFX_ABS" -name "$pkg_name.ipkg" -type f)
  [ -s "$metadata" ] || { echo "missing installed manifest for $pkg_name" >&2; exit 1; }
  "$ORACLE" --check-interfaces "$WORK/ifaces/$pkg_name.interfaces" "$(dirname "$metadata")"
  sed "s|^|$pkg_name:|" "$WORK/ifaces/$pkg_name.interfaces" >> "$OUT_EXP_ABS"
}
""" + "".join(pkg_steps) + """
for f in $SRCS; do copy_rel "$f" "$SRC_BASE" "$WORK/front"; done
copy_rel "$MAIN" "$SRC_BASE" "$WORK/front"
"$PLAN_TOOL" interfaces "$FRONT_IPKG_ABS" "$WORK/ifaces/idris-llvm-front.interfaces"
MAIN_REL="${MAIN#${EXECROOT}/${SRC_BASE}/}"
[ "$MAIN_REL" != "$MAIN" ] || MAIN_REL="${MAIN##*/}"
(cd "$WORK/front" && "$PREV" --source-dir "$WORK/front" --prefix "$OUT_PFX_ABS" \\
  --llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" \\
  --tool-processes="$PROC_BUDGET" --no-lto-cache --cgu=""" + str(ctx.attr.cgu_count) + """ \\
  """ + pkg_flags + """ --save-request="$WORK/out/idris-llvm.uirm" "$WORK/front/$MAIN_REL" -o "$WORK/out/idris-llvm")
[ -d "$WORK/out/idris-llvm.idris-build" ] || { echo "stage """ + stage_name + """ missing compiler .idris-build output" >&2; exit 1; }
"$ORACLE" --check-interfaces "$WORK/ifaces/idris-llvm-front.interfaces" "$WORK/out/idris-llvm.idris-build/ttc"
sed "s|^|idris-llvm-front:|" "$WORK/ifaces/idris-llvm-front.interfaces" >> "$OUT_EXP_ABS"
# One payload decision, shared with parity-check: an ordinary executable whose
# bounded header is a native executable of this platform.
IDRIS_BAZEL_SCHEME="$ORACLE_SCHEME" "$ORACLE" --platform "$PLATFORM_KIND" --classify-native "$WORK/out/idris-llvm" ||
  { echo "stage """ + stage_name + """ payload is not a native executable for $PLATFORM_KIND" >&2; exit 1; }
[ -n "$(find "$WORK/out/idris-llvm.idris-build" -type f -name '*.ttc' -size +0c | head -n 1)" ] || { echo "stage """ + stage_name + """ produced empty idris-build TTC tree" >&2; exit 1; }
[ -n "$(find "$OUT_PFX_ABS" -type f -name '*.ttc' -size +0c | head -n 1)" ] || { echo "stage """ + stage_name + """ produced empty prefix TTC tree" >&2; exit 1; }
""" + _assert_clean_outputs('"$WORK/out/idris-llvm" "$WORK/out/idris-llvm.uirm" "$WORK/out/idris-llvm.idris-build" "$OUT_PFX_ABS" "$OUT_EXP_ABS"', "stage " + stage_name + " outputs") + """cp -P "$WORK/out/idris-llvm" "$OUT_BIN_ABS"
cp -P "$WORK/out/idris-llvm.uirm" "$OUT_UIRM_ABS"
cp -RP "$WORK/out/idris-llvm.idris-build/." "$OUT_BUILD_ABS/"
"""
    ctx.actions.run_shell(
        mnemonic = "IdrisSelfHost_" + stage_name,
        inputs = depset(direct = direct_inputs, transitive = input_depsets),
        outputs = [out_bin, out_uirm, out_build, out_pfx, out_expected],
        env = {
            "SRCS": " ".join([f.path for f in ctx.files.srcs]),
            "PROC_BUDGET": str(proc_budget),
            "OUT_EXPECTED": out_expected.path,
            "SELF_PLAN_TOOL": ctx.executable._self_plan_tool.path,
            "FRONT_IPKG": ctx.file.front_ipkg.path,
            "IDRIS_VER": seed.idris_version,
        },
        command = script,
        arguments = [
            out_bin.path,
            out_uirm.path,
            out_build.path,
            out_pfx.path,
            ctx.file.main.path,
            src_base,
            prev_exe.path,
            llvm.clang.path,
            llvm.gmp_archive.path,
            rt.runtime_dir,
            seed.idris2_so.path,
            ctx.executable._payload_oracle.path,
            seed.chez_scheme.path,
            llvm.platform_kind,
        ],
    )
    rf_files = depset([out_bin, out_uirm, out_build, out_pfx, out_expected])
    return [
        IdrisStageInfo(
            stage_name = stage_name,
            executable = out_bin,
            payload = out_bin,
            request_uirm = out_uirm,
            build_dir = out_build,
            prefix_dir = out_pfx,
            expected_interfaces = out_expected,
            runfiles_depset = rf_files,
        ),
        DefaultInfo(executable = out_bin, files = rf_files),
    ]

idris_self_host_stage = rule(
    implementation = _idris_self_host_stage_impl,
    executable = True,
    attrs = {
        "stage_name": attr.string(mandatory = True, values = ["stage1", "stage2", "stage3"]),
        "main": attr.label(mandatory = True, allow_single_file = True),
        "front_ipkg": attr.label(mandatory = True, allow_single_file = True),
        "source_dir": attr.string(default = ""),
        "srcs": attr.label_list(allow_files = True, mandatory = True),
        "packages": attr.label_list(providers = [IdrisPackageInfo]),
        "clients": attr.label_list(providers = [IdrisPackageInfo]),
        "runtime": attr.label(mandatory = True, providers = [NativeArchiveInfo]),
        "seed_compiler": attr.label(executable = True, cfg = "exec"),
        "prev_stage": attr.label(providers = [IdrisStageInfo]),
        "cgu_count": attr.int(default = 8),
        "_tool_processes": attr.label(default = "//bazel/settings:tool_processes"),
        "_payload_oracle": attr.label(default = "//tools/idris:parity_oracle", executable = True, cfg = "exec"),
        "_self_plan_tool": attr.label(default = "//tools/idris:self_plan_tool", executable = True, cfg = "exec"),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:idris_seed_toolchain_type",
    ],
)

def _verified_native_compiler_impl(ctx):
    st = ctx.attr.stage[IdrisStageInfo]
    receipt = ctx.file.parity_receipt
    return [
        st,
        DefaultInfo(
            executable = st.executable,
            files = depset([receipt], transitive = [st.runfiles_depset]),
        ),
    ]

verified_native_compiler = rule(
    implementation = _verified_native_compiler_impl,
    executable = True,
    attrs = {
        "stage": attr.label(mandatory = True, providers = [IdrisStageInfo]),
        "parity_receipt": attr.label(mandatory = True, allow_single_file = True),
    },
)

def _self_host_parity_gate_impl(ctx):
    s2 = ctx.attr.stage2[IdrisStageInfo]
    s3 = ctx.attr.stage3[IdrisStageInfo]
    rt = ctx.attr.runtime[NativeArchiveInfo]
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    llvm = ctx.toolchains["//bazel/toolchains:llvm_toolchain_type"].llvm
    receipt = ctx.actions.declare_file(ctx.label.name + ".receipt")
    witness_dir = ctx.files.witness_fixtures[0].dirname
    for f in ctx.files.witness_fixtures:
        if f.path.endswith("/expected") and "crash" not in f.path:
            witness_dir = f.dirname
            break
    script = """set -eu
""" + _STAGE_HELPERS + """
export IDRIS_BAZEL_SCHEME="$(abs_path "$SCHEME_PATH")"
export IDRIS_LLVM_RUNTIME_DIR="$(abs_path "$RT_DIR")"
export IDRIS_LLVM_LLVM_BIN="$(abs_path "$LLVM_BIN")"
export IDRIS_LLVM_GMP="$(abs_path "$GMP_PATH")"
export IDRIS_LLVM_TIMEOUT=$(command -v timeout || command -v gtimeout || ([ -x /opt/local/bin/gtimeout ] && echo /opt/local/bin/gtimeout) || ([ -x /opt/homebrew/bin/gtimeout ] && echo /opt/homebrew/bin/gtimeout) || { echo "missing timeout/gtimeout" >&2; exit 1; })
export PATH="$IDRIS_LLVM_LLVM_BIN:$PATH"
OUT="$(abs_path "$RECEIPT_PATH")"
S2_BIN="$(abs_path "$S2_BIN_P")"; S3_BIN="$(abs_path "$S3_BIN_P")"
S2_UIRM="$(abs_path "$S2_UIRM_P")"; S3_UIRM="$(abs_path "$S3_UIRM_P")"
S2_BUILD="$(abs_path "$S2_BUILD_P")"; S3_BUILD="$(abs_path "$S3_BUILD_P")"
S2_PFX="$(abs_path "$S2_PFX_P")"; S3_PFX="$(abs_path "$S3_PFX_P")"
S2_EXP="$(abs_path "$S2_EXP_P")"; S3_EXP="$(abs_path "$S3_EXP_P")"
cmp -s "$S2_EXP" "$S3_EXP" || { echo "stage2 and stage3 expected interface manifests differ" >&2; exit 1; }
[ -s "$S2_EXP" ] && grep -q '^prelude:' "$S2_EXP" && grep -q '^idris-llvm-front:' "$S2_EXP" || { echo "incomplete expected interface manifest" >&2; exit 1; }
"$ORACLE_BIN" --self-test
"$ORACLE_BIN" --platform "$PLATFORM_KIND" --compare-artifacts "$S2_BIN" "$S3_BIN" "$S2_UIRM" "$S3_UIRM" "$S2_BUILD" "$S3_BUILD" "$S2_PFX" "$S3_PFX"
# Re-verify BOTH stage2 and stage3 against the frozen expected interface manifest
# so omitting the same .ttc from both trees still fails the gate.
WORK=$(mktemp -d "${TMPDIR:-/tmp}/idris-parity-ifaces.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
cut -d: -f1 "$S2_EXP" | sort -u | while read -r pkg; do
  grep "^${pkg}:" "$S2_EXP" | cut -d: -f2- > "$WORK/$pkg.expected"
  if [ "$pkg" = "idris-llvm-front" ]; then
    "$ORACLE_BIN" --check-interfaces "$WORK/$pkg.expected" "$S2_BUILD/ttc"
    "$ORACLE_BIN" --check-interfaces "$WORK/$pkg.expected" "$S3_BUILD/ttc"
  else
    m2=$(find "$S2_PFX" -name "$pkg.ipkg" -type f)
    m3=$(find "$S3_PFX" -name "$pkg.ipkg" -type f)
    [ -s "$m2" ] && [ -s "$m3" ] || { echo "missing installed manifest for $pkg" >&2; exit 1; }
    "$ORACLE_BIN" --check-interfaces "$WORK/$pkg.expected" "$(dirname "$m2")"
    "$ORACLE_BIN" --check-interfaces "$WORK/$pkg.expected" "$(dirname "$m3")"
  fi
done
"$WITNESS_BIN" --stages "$S2_BIN" "$S2_PFX" "$S3_BIN" "$S3_PFX" "$IDRIS_LLVM_RUNTIME_DIR" "$(abs_path "$WITNESS_DIR")"
H=$(""" + _SHA256_RESOLVE + """)
{
  printf 'status=ok\\n'
  printf 'platform=%s\\n' "$PLATFORM_KIND"
  printf 'stage2_bin=%s\\n' "$($H "$S2_BIN" | awk '{print $1}')"
  printf 'stage3_bin=%s\\n' "$($H "$S3_BIN" | awk '{print $1}')"
  printf 'stage2_uirm=%s\\n' "$($H "$S2_UIRM" | awk '{print $1}')"
  printf 'expected_interfaces=%s\\n' "$($H "$S2_EXP" | awk '{print $1}')"
} > "$OUT"
"""
    ctx.actions.run_shell(
        mnemonic = "IdrisSelfHostParityGate",
        inputs = depset(
            direct = [
                seed.chez_scheme,
                ctx.executable.parity_oracle,
                ctx.executable.semantic_witness,
                s2.payload,
                s3.payload,
                s2.request_uirm,
                s3.request_uirm,
                s2.build_dir,
                s3.build_dir,
                s2.prefix_dir,
                s3.prefix_dir,
                s2.expected_interfaces,
                s3.expected_interfaces,
            ] + ctx.files.witness_fixtures,
            transitive = [
                rt.runtime_files,
                llvm.llvm_tree_files,
                ctx.attr.parity_oracle[DefaultInfo].default_runfiles.files,
                ctx.attr.semantic_witness[DefaultInfo].default_runfiles.files,
            ],
        ),
        outputs = [receipt],
        env = {
            "SCHEME_PATH": seed.chez_scheme.path,
            "RT_DIR": rt.release_archive.dirname,
            "LLVM_BIN": llvm.clang.dirname,
            "GMP_PATH": llvm.gmp_archive.path,
            "RECEIPT_PATH": receipt.path,
            "ORACLE_BIN": ctx.executable.parity_oracle.path,
            "WITNESS_BIN": ctx.executable.semantic_witness.path,
            "PLATFORM_KIND": llvm.platform_kind,
            "WITNESS_DIR": witness_dir,
            "S2_BIN_P": s2.payload.path,
            "S3_BIN_P": s3.payload.path,
            "S2_UIRM_P": s2.request_uirm.path,
            "S3_UIRM_P": s3.request_uirm.path,
            "S2_BUILD_P": s2.build_dir.path,
            "S3_BUILD_P": s3.build_dir.path,
            "S2_PFX_P": s2.prefix_dir.path,
            "S3_PFX_P": s3.prefix_dir.path,
            "S2_EXP_P": s2.expected_interfaces.path,
            "S3_EXP_P": s3.expected_interfaces.path,
        },
        command = script,
    )
    return [DefaultInfo(files = depset([receipt]))]

self_host_parity_gate = rule(
    implementation = _self_host_parity_gate_impl,
    attrs = {
        "stage2": attr.label(mandatory = True, providers = [IdrisStageInfo]),
        "stage3": attr.label(mandatory = True, providers = [IdrisStageInfo]),
        "parity_oracle": attr.label(mandatory = True, executable = True, cfg = "exec"),
        "semantic_witness": attr.label(mandatory = True, executable = True, cfg = "exec"),
        "runtime": attr.label(mandatory = True, providers = [NativeArchiveInfo]),
        "witness_fixtures": attr.label_list(allow_files = True, mandatory = True),
    },
    toolchains = _SEED_TOOLCHAINS,
)

def _self_host_parity_test_impl(ctx):
    receipt = ctx.file.gate
    runner = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(
        output = runner,
        content = """#!/bin/sh
set -eu
RECEIPT="{receipt}"
if [ ! -e "$RECEIPT" ] && [ -n "${{RUNFILES_MANIFEST_FILE:-}}" ]; then
  RECEIPT="$(awk -v s="/$RECEIPT" 'length($1) >= length(s) && substr($1, length($1)-length(s)+1) == s {{print $2; exit}}' "$RUNFILES_MANIFEST_FILE")"
fi
[ -s "$RECEIPT" ] || {{ echo "missing self-host parity receipt: $RECEIPT" >&2; exit 1; }}
grep -qx 'status=ok' "$RECEIPT" || {{ echo "invalid self-host parity receipt" >&2; cat "$RECEIPT" >&2; exit 1; }}
cat "$RECEIPT"
""".format(receipt = receipt.short_path),
        is_executable = True,
    )
    return [DefaultInfo(executable = runner, runfiles = ctx.runfiles(files = [receipt]))]

self_host_parity_test = rule(
    implementation = _self_host_parity_test_impl,
    test = True,
    attrs = {
        "gate": attr.label(mandatory = True, allow_single_file = True),
    },
)
