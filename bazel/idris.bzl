# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
load("//bazel:runtime.bzl", "NativeArchiveInfo")
load("//bazel:settings.bzl", "BuildIntSettingInfo", "BuildStrSettingInfo")
load("//bazel:toolchain.bzl", "IdrisStageInfo")
load("//bazel:transitions.bzl", "runtime_mode_transition")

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

def _copy_preserving_rel_script(src_dir_expr, dst_dir_expr):
    # Preserves relative paths beneath source_dir (never flattens with basename),
    # provides abs_path() for resolving execroot paths BEFORE any cd, and
    # provides copy_declared_pkg() so shared source dirs (compiler/uop/src)
    # never leak undeclared modules across packages.
    return """EXECROOT="$PWD"
abs_path() { case "$1" in /*) printf '%s\\n' "$1";; *) printf '%s/%s\\n' "$EXECROOT" "$1";; esac; }
copy_rel() {
  local src="$1"; local sdir="$2"; local dst="$3"
  local rel="${src#${sdir}/}"
  [ "$rel" != "$src" ] || rel="${src##*/}"
  mkdir -p "$dst/$(dirname "$rel")"
  cp -L "$src" "$dst/$rel"
}
copy_declared_pkg() {
  local ipkg="$1"; local sroot="$2"; local dst="$3"
  mkdir -p "$dst"
  cp -L "$ipkg" "$dst/$(basename "$ipkg")"
  local sdir
  sdir=$(awk '
    /^[[:space:]]*sourcedir[[:space:]]*=/ {
      sub(/^[^=]*=[[:space:]]*/, "")
      gsub(/[[:space:]]*$/, "")
      gsub(/^"|"$|\r/, "")
      print; exit
    }' "$ipkg")
  local base="$sroot"
  [ -z "$sdir" ] || base="$sroot/$sdir"
  local mods
  mods=$(awk '
    BEGIN { in_mods = 0 }
    /^[[:space:]]*--/ { next }
    in_mods == 0 && /^[[:space:]]*modules[[:space:]]*=/ {
      in_mods = 1
      sub(/^[^=]*=[[:space:]]*/, "")
      print
      next
    }
    in_mods == 1 {
      if ($0 ~ /^[[:space:]]*[A-Za-z_][A-Za-z0-9_]*[[:space:]]*=/) { exit }
      print
    }' "$ipkg" | sed 's/--.*$//' | tr ',\\n' '  ')
  [ -n "$mods" ] || { echo "no declared modules in $ipkg" >&2; exit 1; }
  local count=0
  for mod in $mods; do
    [ -n "$mod" ] || continue
    local rel
    rel=$(printf '%s' "$mod" | tr '.' '/')
    local src="$base/$rel.idr"
    [ -f "$src" ] || { echo "missing declared module $src for $ipkg" >&2; exit 1; }
    local target="$dst${sdir:+/$sdir}/$rel.idr"
    mkdir -p "$(dirname "$target")"
    cp -L "$src" "$target"
    count=$((count + 1))
  done
  [ "$count" -gt 0 ] || { echo "empty declared module list in $ipkg" >&2; exit 1; }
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
            'COMPILER_ABS=$(abs_path "$COMPILER")\n' +
            'DEP_FLAGS=""\n' +
            'for d in $DEP_DIRS; do DEP_FLAGS="$DEP_FLAGS --package-path $(abs_path "$d")/idris2-$IDRIS_VER"; done\n' +
            '(cd "$WORK/pkg" && "$COMPILER_ABS" --no-lto-cache --llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" --prefix "$OUT" $DEP_FLAGS --install-pkg "$(basename "$IPKG")")\n'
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
""" + copy_fn + """
OUT=$(abs_path "$OUT")
copy_declared_pkg "$(abs_path "$IPKG")" "$(abs_path "$STAGE_ROOT")" "$WORK/pkg"
PKG_PATH="$OUT/idris2-$IDRIS_VER"
for d in $DEP_DIRS; do PKG_PATH="$(abs_path "$d")/idris2-$IDRIS_VER:$PKG_PATH"; done
""" + (
        'SCHEME="$(abs_path "$1")"; SO="$(abs_path "$2")"; IDRIS_ROOT=$(dirname "$(dirname "$(dirname "$SO")")")\n'
        if mode == "seed" else
        'CLANG="$(abs_path "$1")"; GMP="$(abs_path "$2")"; RT_DIR="$(abs_path "$3")"; COMPILER="$(abs_path "$4")"\n'
    ) + run_cmd + """
BAD=$(find "$OUT" ! -type d ! \\( -type f -links 1 -size +0c \\))
[ -z "$BAD" ] || { echo "invalid package outputs: $BAD" >&2; exit 1; }
"""
    dep_paths = [d.path for d in dep_dirs.to_list()] + ([native_tc.prefix_dir.path] if mode == "native" else [])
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
    compose_support = (mode == "seed" and ctx.attr.chez_support_builder != None and rt != None)
    support_name = "libidris2_support." + ("dylib" if llvm.platform_kind == "apple" else "so")
    out_support = ctx.actions.declare_file(support_name) if compose_support else None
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
        support_step = ""
        support_env = ""
        seed_direct = [ctx.file.main] + ctx.files.srcs
        seed_trans = [seed.seed_tree_files, dep_dirs]
        extra_args = [seed.chez_scheme.path, seed.idris2_so.path]
        if compose_support:
            support_env = 'export LD_LIBRARY_PATH="$DIR${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" DYLD_LIBRARY_PATH="$DIR${DYLD_LIBRARY_PATH:+:$DYLD_LIBRARY_PATH}"\n'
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
                out_support.path,
            ])
        build_step = (
            'export CHEZ="$SCHEME" IDRIS2_PACKAGE_PATH="$PKG_PATH"\n' +
            'export IDRIS2_DATA="$IDRIS_ROOT/idris2-$IDRIS_VER/support"\n' +
            'export IDRIS2_LIBS="$IDRIS_ROOT/idris2-$IDRIS_VER/lib"\n' +
            '(cd "$WORK/src" && "$SCHEME" --program "$SO" --quiet --build-dir "$WORK/build" --output-dir "$WORK/out" ' +
            (' '.join(["-p " + p for p in pkg_names])) +
            (' --total' if ctx.attr.total else '') +
            ' -o prog "$MAIN_REL")\n' +
            'SO_SRC=$(ls "$WORK"/out/prog_app/*.so | head -n 1)\n' +
            'cp -L "$SO_SRC" "$(abs_path "$OUT_SO")"\n' +
            support_step +
            'cat > "$(abs_path "$OUT")" <<\'EOF\'\n' +
            '#!/bin/sh\n' +
            'set -eu\n' +
            'DIR=$(cd "$(dirname "$0")" && pwd)\n' +
            support_env +
            'SO="$DIR/$(basename "$0").so"\n' +
            'SCHEME="${IDRIS_BAZEL_SCHEME:-}"\n' +
            '[ -n "$SCHEME" ] || SCHEME="${CHEZ:-scheme}"\n' +
            'exec "$SCHEME" --program "$SO" "$@"\n' +
            'EOF\n' +
            'chmod 755 "$(abs_path "$OUT")"\n'
        )
        inputs = depset(direct = seed_direct, transitive = seed_trans)
    elif mode == "native":
        build_step = (
            'LLVM_BIN=$(cd "$(dirname "$CLANG")" && pwd -P)\n' +
            'GMP_ABS=$(cd "$(dirname "$GMP")" && pwd -P)/$(basename "$GMP")\n' +
            'RT_ABS=$(cd "$RT_DIR" && pwd -P)\n' +
            'COMPILER_ABS=$(abs_path "$COMPILER")\n' +
            'DEP_FLAGS=""\n' +
            'for d in $DEP_DIRS; do DEP_FLAGS="$DEP_FLAGS --package-path $(abs_path "$d")/idris2-$IDRIS_VER"; done\n' +
            'OUT_ABS=$(cd "$(dirname "$OUT")" && pwd -P)/$(basename "$OUT")\n' +
            'OUT_UIRM_ABS=""\n' +
            '[ -n "$OUT_UIRM" ] && OUT_UIRM_ABS=$(cd "$(dirname "$OUT_UIRM")" && pwd -P)/$(basename "$OUT_UIRM")\n' +
            '(cd "$WORK/src" && "$COMPILER_ABS" --source-dir "$WORK/src" $DEP_FLAGS ' +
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
for d in $DEP_DIRS; do PKG_PATH="${PKG_PATH:+$PKG_PATH:}$(abs_path "$d")/idris2-$IDRIS_VER"; done
""" + (
        'SCHEME="$(abs_path "$1")"; SO="$(abs_path "$2")"; IDRIS_ROOT=$(dirname "$(dirname "$(dirname "$SO")")")\n' +
        ('SUPPORT_BUILDER="$3"; CLANG="$4"; GMP="$5"; RT_DIR="$6"; STOCK_A="$7"; TRIPLE="$8"; PAGE_SIZE="$9"; OUT_SUPPORT="${10}"\n' if compose_support else '')
        if mode == "seed" else
        'CLANG="$(abs_path "$1")"; GMP="$(abs_path "$2")"; RT_DIR="$(abs_path "$3")"; COMPILER="$(abs_path "$4")"\n'
    ) + build_step + """
BAD=$(find "$OUT" ! -type d ! \\( -type f -links 1 -size +0c \\))
[ -z "$BAD" ] || { echo "invalid binary output: $BAD" >&2; exit 1; }
"""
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
        "chez_support_builder": attr.label(executable = True, cfg = "exec"),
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
        "chez_support_builder": attr.label(executable = True, cfg = "exec"),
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

def _collect_packages(direct_pkgs):
    ordered = []
    seen = {}
    for p in direct_pkgs:
        for t in p.transitive_packages.to_list() + [p]:
            if t.ipkg_file != None and t.package_name not in seen:
                seen[t.package_name] = True
                ordered.append(t)
    return ordered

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
    out_pfx = ctx.actions.declare_directory(ctx.label.name + "_prefix")

    pkgs = _collect_packages([d[IdrisPackageInfo] for d in ctx.attr.packages])
    src_base = (ctx.label.package + "/" + ctx.attr.source_dir) if ctx.attr.source_dir else ctx.file.main.dirname

    # Every stage installs prelude, base, and all declared packages from raw
    # source into its own fresh prefix using ONLY the preceding stage's compiler.
    # No TTC or prefix directory is ever shared between stages.
    pkg_steps = []
    input_depsets = [
        llvm.llvm_tree_files,
        rt.runtime_files,
        seed.prelude_srcs,
        seed.base_srcs,
    ]
    direct_inputs = [ctx.file.main] + ctx.files.srcs

    if is_seed:
        prev_exe = ctx.executable.seed_compiler
        input_depsets.append(ctx.attr.seed_compiler[DefaultInfo].files)
        input_depsets.append(ctx.attr.seed_compiler[DefaultInfo].default_runfiles.files)
        input_depsets.append(depset([seed.chez_scheme]))
        prev_env = 'export IDRIS_BAZEL_SCHEME="$SCHEME"\n'
        scheme_arg = seed.chez_scheme.path
    else:
        prev_info = ctx.attr.prev_stage[IdrisStageInfo]
        prev_exe = prev_info.executable
        direct_inputs.append(prev_info.payload)
        prev_env = ""
        scheme_arg = ""

    # Determine stdlib source roots from seed toolchain raw sources (no TTCs).
    # Order is strictly prelude -> base -> topological package list.
    for std_name in ["prelude", "base"]:
        pkg_steps.append(
            'mkdir -p "$WORK/pkgs/{name}"\n'
            'cp -RL "$IDRIS_ROOT/src/libs/{name}/." "$WORK/pkgs/{name}/"\n'
            'install_pkg "$WORK/pkgs/{name}/{name}.ipkg"\n'.format(name = std_name)
        )

    for p in pkgs:
        direct_inputs.append(p.ipkg_file)
        input_depsets.append(p.raw_srcs)
        if p.ttc_version_file:
            direct_inputs.append(p.ttc_version_file)
        copy_lines = [
            'copy_declared_pkg "$(abs_path "{ipkg}")" "$(abs_path "{sroot}")" "$WORK/pkgs/{name}"'.format(
                ipkg = p.ipkg_file.path, sroot = p.stage_root, name = p.package_name
            ),
        ]
        if p.ttc_version_file:
            copy_lines.append(
                'if [ -f "$WORK/pkgs/{name}/src/Core/Identity.idr" ]; then\n'
                '  printf "ttcVersion = %s\\n" "$(cat "$(abs_path "{tv}")")" >> "$WORK/pkgs/{name}/src/Core/Identity.idr"\n'
                'fi'.format(name = p.package_name, tv = p.ttc_version_file.path)
            )
        copy_lines.append('install_pkg "$WORK/pkgs/{name}/$(basename "{ipkg}")"'.format(
            name = p.package_name, ipkg = p.ipkg_file.path
        ))
        pkg_steps.append("\n".join(copy_lines) + "\n")

    pkg_flags = " ".join(["-p " + p.package_name for p in pkgs])
    copy_fn = _copy_preserving_rel_script("SRC_BASE", "WORK/front")
    script = """set -eu
unset IDRIS2_PREFIX IDRIS2_PACKAGE_PATH IDRIS2_PATH IDRIS2_DATA IDRIS2_LIBS DESTDIR
""" + prev_env + copy_fn + """
# Deterministic sandbox workdir & canonical output basename ("idris-llvm") so
# stage 2 and stage 3 embed identical @__idris_prog_name and relative source paths.
WORK="$EXECROOT/_idris_stage_work"
rm -rf "$WORK"
trap 'rm -rf "$WORK"' EXIT
OUT_BIN_ABS="$(abs_path "$1")"; OUT_UIRM_ABS="$(abs_path "$2")"; OUT_PFX_ABS="$(abs_path "$3")"
MAIN="$(abs_path "$4")"; SRC_BASE="$5"; PREV="$(abs_path "$6")"
CLANG="$(abs_path "$7")"; GMP_ABS="$(abs_path "$8")"; RT_ABS="$(abs_path "$9")"
SCHEME=""; [ -z "${10}" ] || SCHEME="$(abs_path "${10}")"
SO="$(abs_path "${11}")"
LLVM_BIN=$(cd "$(dirname "$CLANG")" && pwd -P)
IDRIS_ROOT=$(dirname "$(dirname "$(dirname "$SO")")")
mkdir -p "$OUT_PFX_ABS" "$WORK/pkgs" "$WORK/front" "$WORK/out"
install_pkg() {
  pkg_file="$1"
  pkg_dir=$(dirname "$pkg_file")
  (cd "$pkg_dir" && "$PREV" --no-lto-cache --llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" --prefix "$OUT_PFX_ABS" --install-pkg "$(basename "$pkg_file")")
}
""" + "".join(pkg_steps) + """
for f in $SRCS; do copy_rel "$f" "$SRC_BASE" "$WORK/front"; done
copy_rel "$MAIN" "$SRC_BASE" "$WORK/front"
MAIN_REL="${MAIN#${EXECROOT}/${SRC_BASE}/}"
[ "$MAIN_REL" != "$MAIN" ] || MAIN_REL="${MAIN##*/}"
(cd "$WORK/front" && "$PREV" --source-dir "$WORK/front" --prefix "$OUT_PFX_ABS" \\
  --llvm-bin="$LLVM_BIN" --gmp="$GMP_ABS" --runtime-dir="$RT_ABS" \\
  --tool-processes="$PROC_BUDGET" --no-lto-cache --cgu=""" + str(ctx.attr.cgu_count) + """ \\
  """ + pkg_flags + """ --save-request="$WORK/out/idris-llvm.uirm" "$WORK/front/$MAIN_REL" -o "$WORK/out/idris-llvm")
cp -L "$WORK/out/idris-llvm" "$OUT_BIN_ABS"
cp -L "$WORK/out/idris-llvm.uirm" "$OUT_UIRM_ABS"
# Never accept a shell launcher, symlink, hardlink, or empty artifact as a stage payload.
[ "$(head -c 2 "$OUT_BIN_ABS")" != '#!' ] || { echo "stage """ + stage_name + """ produced a shell launcher, not a native binary" >&2; exit 1; }
BAD=$(find "$OUT_BIN_ABS" "$OUT_UIRM_ABS" "$OUT_PFX_ABS" ! -type d ! \\( -type f -links 1 -size +0c \\))
[ -z "$BAD" ] || { echo "invalid stage """ + stage_name + """ outputs: $BAD" >&2; exit 1; }
"""
    ctx.actions.run_shell(
        mnemonic = "IdrisSelfHost_" + stage_name,
        inputs = depset(direct = direct_inputs, transitive = input_depsets),
        outputs = [out_bin, out_uirm, out_pfx],
        env = {
            "SRCS": " ".join([f.path for f in ctx.files.srcs]),
            "PROC_BUDGET": str(proc_budget),
        },
        command = script,
        arguments = [
            out_bin.path,
            out_uirm.path,
            out_pfx.path,
            ctx.file.main.path,
            src_base,
            prev_exe.path,
            llvm.clang.path,
            llvm.gmp_archive.path,
            rt.runtime_dir,
            scheme_arg,
            seed.idris2_so.path,
        ],
    )
    rf_files = depset([out_bin, out_uirm, out_pfx])
    return [
        IdrisStageInfo(
            stage_name = stage_name,
            executable = out_bin,
            payload = out_bin,
            request_uirm = out_uirm,
            prefix_dir = out_pfx,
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
        "source_dir": attr.string(default = ""),
        "srcs": attr.label_list(allow_files = True, mandatory = True),
        "packages": attr.label_list(providers = [IdrisPackageInfo]),
        "runtime": attr.label(mandatory = True, providers = [NativeArchiveInfo]),
        "seed_compiler": attr.label(executable = True, cfg = "exec"),
        "prev_stage": attr.label(providers = [IdrisStageInfo]),
        "cgu_count": attr.int(default = 8),
        "_tool_processes": attr.label(default = "//bazel/settings:tool_processes"),
    },
    toolchains = [
        "//bazel/toolchains:llvm_toolchain_type",
        "//bazel/toolchains:idris_seed_toolchain_type",
    ],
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
    s2 = ctx.attr.stage2[IdrisStageInfo]
    s3 = ctx.attr.stage3[IdrisStageInfo]
    seed = ctx.toolchains["//bazel/toolchains:idris_seed_toolchain_type"].seed
    runner = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(
        output = runner,
        content = """#!/bin/sh
set -eu
export IDRIS_BAZEL_SCHEME="$PWD/{scheme}"
ORACLE="{oracle}"
S2_BIN="{s2_bin}"
S3_BIN="{s3_bin}"
S2_UIRM="{s2_uirm}"
S3_UIRM="{s3_uirm}"
S2_PFX="{s2_pfx}"
S3_PFX="{s3_pfx}"
"$ORACLE" --self-test
"$ORACLE" --compare-artifacts "$S2_BIN" "$S3_BIN" "$S2_UIRM" "$S3_UIRM" "$S2_PFX" "$S3_PFX"
""".format(
            scheme = seed.chez_scheme.short_path,
            oracle = ctx.executable.parity_oracle.short_path,
            s2_bin = s2.payload.short_path,
            s3_bin = s3.payload.short_path,
            s2_uirm = s2.request_uirm.short_path,
            s3_uirm = s3.request_uirm.short_path,
            s2_pfx = s2.prefix_dir.short_path,
            s3_pfx = s3.prefix_dir.short_path,
        ),
        is_executable = True,
    )
    rf = ctx.runfiles(files = [
        seed.chez_scheme,
        ctx.executable.parity_oracle,
        s2.payload,
        s3.payload,
        s2.request_uirm,
        s3.request_uirm,
        s2.prefix_dir,
        s3.prefix_dir,
    ]).merge(ctx.attr.parity_oracle[DefaultInfo].default_runfiles)
    return [DefaultInfo(executable = runner, runfiles = rf)]

self_host_parity_test = rule(
    implementation = _self_host_parity_test_impl,
    test = True,
    attrs = {
        "stage2": attr.label(mandatory = True, providers = [IdrisStageInfo]),
        "stage3": attr.label(mandatory = True, providers = [IdrisStageInfo]),
        "parity_oracle": attr.label(mandatory = True, executable = True, cfg = "exec"),
    },
    toolchains = ["//bazel/toolchains:idris_seed_toolchain_type"],
)
