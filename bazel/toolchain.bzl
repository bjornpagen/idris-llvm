# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen

LlvmToolchainInfo = provider(
    doc = "Pinned stage-2 LLVM 24 + sysroot GMP + patched snmalloc/simdutf source exports.",
    fields = {
        "triple": "Closed target triple (e.g. arm64-apple-macosx14.0).",
        "platform_kind": "Closed enum: apple | linux_x64 | linux_arm4 | linux_arm16.",
        "apple_deployment_target": "macOS version (e.g. 14.0) for apple, else ''.",
        "page_size": "int: 4096 or 16384.",
        "clang": "File",
        "clangxx": "File",
        "opt": "File",
        "llc": "File",
        "llvm_ar": "File",
        "llvm_nm": "File",
        "llvm_objcopy": "File",
        "llvm_objdump": "File",
        "llvm_readobj": "File",
        "wasm_ld": "File",
        "lld": "File",
        "clang_cfg": "File: bin/<triple>.cfg",
        "gmp_archive": "File: sysroot/usr/lib/libgmp.a",
        "snmalloc_hdrs": "depset[File]",
        "simdutf_srcs": "depset[File]",
        "llvm_tree_files": "depset[File]: complete physical .toolchain/{llvm,sysroot} tree.",
        "toolchain_digest": "str: canonical SHA-256 over lockfile + provenance + patches.",
    },
)

RustRtToolchainInfo = provider(
    doc = "Pinned nightly rustc + cargo + rust-src + offline registry for runtime/rust.",
    fields = {
        "rustc": "File",
        "cargo": "File",
        "cargo_home_marker": "File: cargo/.bazel-cargo-home (dirname gives CARGO_HOME)",
        "host_triple": "str",
        "rustc_commit": "str",
        "cargo_lock_sha256": "str",
        "toolchain_files": "depset[File]",
    },
)

IdrisSeedToolchainInfo = provider(
    doc = "Stock Idris 2 on pinned Chez Scheme (Layer-1 stage-0 seed ONLY).",
    fields = {
        "chez_scheme": "File",
        "idris2_so": "File: idris2_app/idris2.so invoked via `scheme --program`.",
        "idris_version": "str: e.g. '0.8.0'.",
        "support_archive": "File: libidris2_support.a",
        "prelude_srcs": "depset[File]",
        "base_srcs": "depset[File]",
        "seed_tree_files": "depset[File]",
        "seed_digest": "str",
    },
)

IdrisStageInfo = provider(
    doc = "Complete, isolated artifacts produced by one native self-host stage.",
    fields = {
        "stage_name": "str: 'stage1', 'stage2', or 'stage3'.",
        "executable": "File: standalone native compiler binary for this stage.",
        "payload": "File: exact native compiler payload compared for parity (never a launcher).",
        "request_uirm": "File: canonical .uirm request saved during this stage's compiler build.",
        "build_dir": "File (tree artifact): compiler .idris-build TTC tree produced during this stage.",
        "prefix_dir": "File (tree artifact): isolated stage-local installed TTC prefix.",
        "expected_interfaces": "File: frozen expected .ttc manifest verified against this stage.",
        "runfiles_depset": "depset[File]: artifacts required to invoke this stage.",
    },
)

IdrisCompilerToolchainInfo = provider(
    doc = "Verified idris-llvm compiler paired with its checker ttcVersion, parity receipt, and NativeArchiveInfo.",
    fields = {
        "compiler": "File: native stage-3 executable payload.",
        "compiler_files": "depset[File]",
        "prefix_dir": "File (tree artifact): stage-3 installed TTC prefix.",
        "ttc_version_file": "File",
        "parity_receipt": "File: seed-judged parity and semantic-witness receipt.",
        "runtime_info": "NativeArchiveInfo",
    },
)

def _classify_target(triple, page_str):
    parts = triple.split("-")
    if len(parts) == 3 and parts[0] == "arm64" and parts[1] == "apple" and parts[2].startswith("macosx") and page_str == "16384":
        ver = parts[2][len("macosx"):]
        if ver:
            return ("apple", ver, "macos", "arm64", "page_16k", "apple_host")
    if len(parts) == 4 and parts[0] == "x86_64" and parts[2] == "linux" and parts[3] == "gnu" and page_str == "4096":
        return ("linux_x64", "", "linux", "x86_64", "page_4k", "linux_x86_64_zen3")
    if len(parts) == 4 and parts[0] == "aarch64" and parts[2] == "linux" and parts[3] == "gnu" and page_str == "4096":
        return ("linux_arm4", "", "linux", "arm64", "page_4k", "linux_arm64_4k")
    if len(parts) == 4 and parts[0] == "aarch64" and parts[2] == "linux" and parts[3] == "gnu" and page_str == "16384":
        return ("linux_arm16", "", "linux", "arm64", "page_16k", "linux_arm64_16k")
    fail("unsupported (triple=%r, page_size=%r) in .toolchain/llvm/provenance.json" % (triple, page_str))

def _read_json(rctx, path, step_hint):
    rctx.watch(path)
    if not path.exists:
        fail("missing %s; run `tools/bootstrap.sh %s` first" % (path, step_hint))
    return json.decode(rctx.read(path))

def _sha256_cmd(rctx, files):
    script = (
        "h=$(command -v sha256sum >/dev/null 2>&1 && echo sha256sum || echo 'shasum -a 256'); " +
        "LC_ALL=C $h \"$@\" | LC_ALL=C sort | $h | awk '{print $1}'"
    )
    res = rctx.execute(["sh", "-c", script, "_"] + [str(f) for f in files], quiet = False)
    if res.return_code != 0:
        fail("sha256 digest failed: %s" % res.stderr)
    return res.stdout.strip()

def _physical_copy(rctx, src, dst, is_darwin):
    # CoW physical copy dereferencing internal symlinks -> st_nlink==1, zero symlinks.
    cmd = ["cp", "-cRL", str(src), str(dst)] if is_darwin else ["cp", "--reflink=auto", "-RL", str(src), str(dst)]
    res = rctx.execute(cmd, quiet = False)
    if res.return_code != 0:
        res = rctx.execute(["cp", "-RL", str(src), str(dst)], quiet = False)
        if res.return_code != 0:
            fail("physical copy failed (%s -> %s): %s" % (src, dst, res.stderr))

def _local_toolchain_repo_impl(rctx):
    lock_path = rctx.path(rctx.attr.lockfile)
    ws_root = lock_path.dirname
    tc = ws_root.get_child(".toolchain")
    lock = _read_json(rctx, lock_path, "all")
    if lock.get("schema_version") != 4:
        fail("toolchain.lock.json must have schema_version 4")

    # Watch all 9 provenance files once: read, validate pin, and hash.
    prov_specs = [
        ("llvm", "llvm/provenance.json", "llvm_revision", lock["llvm"]["revision"], "llvm"),
        ("runtimes", "runtimes/provenance.json", "revision", lock["llvm"]["revision"], "runtimes"),
        ("libc", "sysroot/provenance/libc.json", None, None, "libc"),
        ("gmp", "sysroot/provenance/gmp.json", "revision", lock["gmp"]["revision"], "gmp"),
        ("snmalloc", "snmalloc/provenance.json", "revision", lock["snmalloc"]["revision"], "snmalloc"),
        ("simdutf", "simdutf/provenance.json", "revision", lock["simdutf"]["revision"], "simdutf"),
        ("chez", "chez/provenance.json", "revision", lock["chez"]["revision"], "chez"),
        ("idris->chez", "idris2/provenance.json", "chez_revision", lock["chez"]["revision"], "idris"),
        ("rust", "rustup/provenance.json", None, None, "rust"),
    ]
    provs = {}
    prov_paths = []
    for label, rel, key, want, step in prov_specs:
        p = tc.get_child(rel)
        prov_paths.append(p)
        data = _read_json(rctx, p, step)
        provs[label] = data
        if key != None:
            got = data.get(key)
            if got != want:
                fail("stale %s pin (%r != %r); run `tools/bootstrap.sh %s`" % (label, got, want, step))

    st_llvm = provs["llvm"]
    st_idris = provs["idris->chez"]
    st_rust = provs["rust"]

    # Watch rust pin files and upstream patches.
    rctx.watch(rctx.path(rctx.attr.rust_toolchain))
    commit_path = rctx.path(rctx.attr.rustc_commit)
    rctx.watch(commit_path)
    want_rustc = rctx.read(commit_path).strip()
    got_rustc = st_rust.get("rustc_revision") or st_rust.get("rustc_commit")
    if got_rustc != want_rustc:
        fail("stale rust pin (%r != %r); run `tools/bootstrap.sh rust`" % (got_rustc, want_rustc))
    cargo_lock_path = rctx.path(rctx.attr.rust_cargo_lock)
    rctx.watch(cargo_lock_path)

    # Bootstrap uses a project rustup home. Resolve the pinned compiler there
    # before copying it and its sibling Cargo into the action inputs.
    for script in ["tools/toolchain.sh", "tools/host.sh"]:
        rctx.watch(ws_root.get_child(script))
    rust = rctx.execute(["sh", "-ec", """
root=$1
unset IDRIS_LLVM_TOOLCHAIN
. "$root/tools/toolchain.sh"
compiler=$(project_rustc)
printf '%s\\n' "$compiler"
"$compiler" -vV | sed -n 's/^host: //p'
""", "_", str(ws_root)], timeout = 30)
    lines = rust.stdout.splitlines()
    if rust.return_code or len(lines) != 2 or not lines[0].startswith(str(tc) + "/rustup/"):
        fail("missing or stale project Rust toolchain; run tools/bootstrap.sh rust")
    rust_bin = str(rctx.path(lines[0]).dirname)[len(str(tc)) + 1:]
    for tool in ["rustc", "cargo"]:
        rctx.watch(tc.get_child(rust_bin + "/" + tool))

    # Watch upstream/*/*.patch so patch edits invalidate the toolchain repo.
    patch_list_res = rctx.execute(
        ["sh", "-c", "find \"$1\" -maxdepth 2 -name '*.patch' -type f | LC_ALL=C sort", "_", str(ws_root.get_child("upstream"))],
        quiet = True,
    )
    patch_files = [p for p in patch_list_res.stdout.splitlines() if p]
    for pf in patch_files:
        rctx.watch(rctx.path(pf))

    # Watch .toolchain/llvm/bin/** so LLVM binary updates invalidate the repo.
    bin_list_res = rctx.execute(
        ["sh", "-c", "find \"$1\" -maxdepth 1 \\( -type f -o -type l \\) | LC_ALL=C sort", "_", str(tc.get_child("llvm/bin"))],
        quiet = True,
    )
    for bf in bin_list_res.stdout.splitlines():
        if bf:
            rctx.watch(rctx.path(bf))

    triple = st_llvm["triple"]
    page_str = str(st_llvm.get("page_size", "16384" if "apple" in triple else "4096"))
    platform_kind, apple_ver, os_name, cpu_name, page_constraint, tier_constraint = _classify_target(triple, page_str)
    is_darwin = platform_kind == "apple"

    # Compute portable digests over lock/provenance/patches/Cargo.lock.
    watched_digest_inputs = [lock_path] + prov_paths + [commit_path, cargo_lock_path] + [rctx.path(pf) for pf in patch_files]
    tc_digest = _sha256_cmd(rctx, watched_digest_inputs)
    seed_digest = _sha256_cmd(rctx, [
        tc.get_child("chez/provenance.json"),
        tc.get_child("idris2/provenance.json"),
    ])
    cargo_lock_sha = _sha256_cmd(rctx, [cargo_lock_path])

    # Materialize CoW physical copies with zero symlinks.
    for sub in ["llvm", "sysroot", "simdutf", "chez", "idris2", "rustup", "cargo"]:
        _physical_copy(rctx, tc.get_child(sub), rctx.path(sub), is_darwin)
    # The upstream checkout is a Bazel package, which would hide its headers
    # from this repository's glob. Install just the include tree.
    rctx.file("snmalloc/provenance.json", rctx.read(tc.get_child("snmalloc/provenance.json")), executable = False)
    _physical_copy(rctx, tc.get_child("snmalloc/src/src"), rctx.path("snmalloc/src"), is_darwin)
    rctx.file("cargo/.bazel-cargo-home", "ok\n")

    rctx.file(
        "BUILD.bazel",
        '''# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
load("@idris_llvm//bazel:toolchain.bzl", "llvm_toolchain_def", "rust_rt_toolchain_def", "idris_seed_toolchain_def")
package(default_visibility = ["//visibility:public"])

platform(
    name = "host_exec_platform",
    constraint_values = [
        "@platforms//os:{os_name}",
        "@platforms//cpu:{cpu_name}",
        "@idris_llvm//bazel/platforms:{page_constraint}",
        "@idris_llvm//bazel/platforms:{tier_constraint}",
    ],
)

llvm_toolchain_def(
    name = "llvm_toolchain_impl",
    triple = "{triple}",
    platform_kind = "{platform_kind}",
    apple_deployment_target = "{apple_ver}",
    page_size = {page_str},
    clang = "llvm/bin/clang",
    clangxx = "llvm/bin/clang++",
    opt = "llvm/bin/opt",
    llc = "llvm/bin/llc",
    llvm_ar = "llvm/bin/llvm-ar",
    llvm_nm = "llvm/bin/llvm-nm",
    llvm_objcopy = "llvm/bin/llvm-objcopy",
    llvm_objdump = "llvm/bin/llvm-objdump",
    llvm_readobj = "llvm/bin/llvm-readobj",
    wasm_ld = "llvm/bin/wasm-ld",
    lld = "llvm/bin/lld",
    clang_cfg = "llvm/bin/{triple}.cfg",
    gmp_archive = "sysroot/usr/lib/libgmp.a",
    snmalloc_hdrs = glob(["snmalloc/src/**"], allow_empty = False),
    simdutf_srcs = glob(["simdutf/src/**"], allow_empty = True),
    llvm_tree_files = glob(["llvm/**", "sysroot/**"], allow_empty = True),
    toolchain_digest = "{tc_digest}",
)

toolchain(
    name = "llvm_toolchain",
    toolchain = ":llvm_toolchain_impl",
    toolchain_type = "@idris_llvm//bazel/toolchains:llvm_toolchain_type",
)

rust_rt_toolchain_def(
    name = "rust_rt_toolchain_impl",
    rustc = "{rust_bin}/rustc",
    cargo = "{rust_bin}/cargo",
    cargo_home_marker = "cargo/.bazel-cargo-home",
    host_triple = "{rust_host}",
    rustc_commit = "{rustc_commit}",
    cargo_lock_sha256 = "{cargo_lock_sha}",
    toolchain_files = glob(["rustup/**", "cargo/**"], allow_empty = True),
)

toolchain(
    name = "rust_rt_toolchain",
    toolchain = ":rust_rt_toolchain_impl",
    toolchain_type = "@idris_llvm//bazel/toolchains:rust_rt_toolchain_type",
)

idris_seed_toolchain_def(
    name = "idris_seed_toolchain_impl",
    chez_scheme = "chez/bin/scheme",
    idris2_so = "idris2/bin/idris2_app/idris2.so",
    idris_version = "{idris_version}",
    support_archive = "idris2/idris2-{idris_version}/lib/libidris2_support.a",
    prelude_srcs = glob(["idris2/src/libs/prelude/**"], allow_empty = True),
    base_srcs = glob(["idris2/src/libs/base/**"], allow_empty = True),
    seed_tree_files = glob(["chez/**", "idris2/**"], allow_empty = True),
    seed_digest = "{seed_digest}",
)

toolchain(
    name = "idris_seed_toolchain",
    toolchain = ":idris_seed_toolchain_impl",
    toolchain_type = "@idris_llvm//bazel/toolchains:idris_seed_toolchain_type",
)
'''.format(
            os_name = os_name,
            cpu_name = cpu_name,
            page_constraint = page_constraint,
            tier_constraint = tier_constraint,
            triple = triple,
            platform_kind = platform_kind,
            apple_ver = apple_ver,
            page_str = page_str,
            tc_digest = tc_digest,
            rust_host = lines[1],
            rust_bin = rust_bin,
            rustc_commit = want_rustc,
            cargo_lock_sha = cargo_lock_sha,
            idris_version = st_idris.get("version", "0.8.0"),
            seed_digest = seed_digest,
        ),
    )

local_toolchain_repo = repository_rule(
    implementation = _local_toolchain_repo_impl,
    attrs = {
        "lockfile": attr.label(mandatory = True, allow_single_file = True),
        "rust_toolchain": attr.label(mandatory = True, allow_single_file = True),
        "rustc_commit": attr.label(mandatory = True, allow_single_file = True),
        "rust_cargo_lock": attr.label(mandatory = True, allow_single_file = True),
    },
    local = True,
)

def _idris_toolchain_ext_impl(mctx):
    for mod in mctx.modules:
        for tag in mod.tags.local:
            local_toolchain_repo(
                name = "idris_llvm_toolchain",
                lockfile = tag.lockfile,
                rust_toolchain = tag.rust_toolchain,
                rustc_commit = tag.rustc_commit,
                rust_cargo_lock = tag.rust_cargo_lock,
            )

idris_toolchain = module_extension(
    implementation = _idris_toolchain_ext_impl,
    tag_classes = {
        "local": tag_class(
            attrs = {
                "lockfile": attr.label(mandatory = True, allow_single_file = True),
                "rust_toolchain": attr.label(mandatory = True, allow_single_file = True),
                "rustc_commit": attr.label(mandatory = True, allow_single_file = True),
                "rust_cargo_lock": attr.label(mandatory = True, allow_single_file = True),
            },
        ),
    },
)

def _llvm_toolchain_def_impl(ctx):
    return [platform_common.ToolchainInfo(
        llvm = LlvmToolchainInfo(
            triple = ctx.attr.triple,
            platform_kind = ctx.attr.platform_kind,
            apple_deployment_target = ctx.attr.apple_deployment_target,
            page_size = ctx.attr.page_size,
            clang = ctx.file.clang,
            clangxx = ctx.file.clangxx,
            opt = ctx.file.opt,
            llc = ctx.file.llc,
            llvm_ar = ctx.file.llvm_ar,
            llvm_nm = ctx.file.llvm_nm,
            llvm_objcopy = ctx.file.llvm_objcopy,
            llvm_objdump = ctx.file.llvm_objdump,
            llvm_readobj = ctx.file.llvm_readobj,
            wasm_ld = ctx.file.wasm_ld,
            lld = ctx.file.lld,
            clang_cfg = ctx.file.clang_cfg,
            gmp_archive = ctx.file.gmp_archive,
            snmalloc_hdrs = depset(ctx.files.snmalloc_hdrs),
            simdutf_srcs = depset(ctx.files.simdutf_srcs),
            llvm_tree_files = depset(ctx.files.llvm_tree_files),
            toolchain_digest = ctx.attr.toolchain_digest,
        ),
    )]

llvm_toolchain_def = rule(
    implementation = _llvm_toolchain_def_impl,
    attrs = {
        "triple": attr.string(mandatory = True),
        "platform_kind": attr.string(mandatory = True),
        "apple_deployment_target": attr.string(default = ""),
        "page_size": attr.int(mandatory = True),
        "clang": attr.label(mandatory = True, allow_single_file = True),
        "clangxx": attr.label(mandatory = True, allow_single_file = True),
        "opt": attr.label(mandatory = True, allow_single_file = True),
        "llc": attr.label(mandatory = True, allow_single_file = True),
        "llvm_ar": attr.label(mandatory = True, allow_single_file = True),
        "llvm_nm": attr.label(mandatory = True, allow_single_file = True),
        "llvm_objcopy": attr.label(mandatory = True, allow_single_file = True),
        "llvm_objdump": attr.label(mandatory = True, allow_single_file = True),
        "llvm_readobj": attr.label(mandatory = True, allow_single_file = True),
        "wasm_ld": attr.label(mandatory = True, allow_single_file = True),
        "lld": attr.label(mandatory = True, allow_single_file = True),
        "clang_cfg": attr.label(mandatory = True, allow_single_file = True),
        "gmp_archive": attr.label(mandatory = True, allow_single_file = True),
        "snmalloc_hdrs": attr.label_list(allow_files = True),
        "simdutf_srcs": attr.label_list(allow_files = True),
        "llvm_tree_files": attr.label_list(allow_files = True),
        "toolchain_digest": attr.string(mandatory = True),
    },
)

def _rust_rt_toolchain_def_impl(ctx):
    return [platform_common.ToolchainInfo(
        rust = RustRtToolchainInfo(
            rustc = ctx.file.rustc,
            cargo = ctx.file.cargo,
            cargo_home_marker = ctx.file.cargo_home_marker,
            host_triple = ctx.attr.host_triple,
            rustc_commit = ctx.attr.rustc_commit,
            cargo_lock_sha256 = ctx.attr.cargo_lock_sha256,
            toolchain_files = depset(ctx.files.toolchain_files),
        ),
    )]

rust_rt_toolchain_def = rule(
    implementation = _rust_rt_toolchain_def_impl,
    attrs = {
        "rustc": attr.label(mandatory = True, allow_single_file = True),
        "cargo": attr.label(mandatory = True, allow_single_file = True),
        "cargo_home_marker": attr.label(mandatory = True, allow_single_file = True),
        "host_triple": attr.string(mandatory = True),
        "rustc_commit": attr.string(mandatory = True),
        "cargo_lock_sha256": attr.string(mandatory = True),
        "toolchain_files": attr.label_list(allow_files = True),
    },
)

def _idris_seed_toolchain_def_impl(ctx):
    return [platform_common.ToolchainInfo(
        seed = IdrisSeedToolchainInfo(
            chez_scheme = ctx.file.chez_scheme,
            idris2_so = ctx.file.idris2_so,
            idris_version = ctx.attr.idris_version,
            support_archive = ctx.file.support_archive,
            prelude_srcs = depset(ctx.files.prelude_srcs),
            base_srcs = depset(ctx.files.base_srcs),
            seed_tree_files = depset(ctx.files.seed_tree_files),
            seed_digest = ctx.attr.seed_digest,
        ),
    )]

idris_seed_toolchain_def = rule(
    implementation = _idris_seed_toolchain_def_impl,
    attrs = {
        "chez_scheme": attr.label(mandatory = True, allow_single_file = True),
        "idris2_so": attr.label(mandatory = True, allow_single_file = True),
        "idris_version": attr.string(mandatory = True),
        "support_archive": attr.label(mandatory = True, allow_single_file = True),
        "prelude_srcs": attr.label_list(allow_files = True),
        "base_srcs": attr.label_list(allow_files = True),
        "seed_tree_files": attr.label_list(allow_files = True),
        "seed_digest": attr.string(mandatory = True),
    },
)

def _idris_compiler_toolchain_impl(ctx):
    stage = ctx.attr.compiler[IdrisStageInfo]
    return [platform_common.ToolchainInfo(
        compiler = IdrisCompilerToolchainInfo(
            compiler = stage.payload,
            compiler_files = stage.runfiles_depset,
            prefix_dir = stage.prefix_dir,
            ttc_version_file = ctx.file.ttc_version_file,
            parity_receipt = ctx.file.parity_receipt,
            runtime_info = ctx.attr.runtime,
        ),
    )]

idris_compiler_toolchain = rule(
    implementation = _idris_compiler_toolchain_impl,
    attrs = {
        "compiler": attr.label(mandatory = True, providers = [IdrisStageInfo], cfg = "exec"),
        "ttc_version_file": attr.label(mandatory = True, allow_single_file = True),
        "parity_receipt": attr.label(mandatory = True, allow_single_file = True),
        "runtime": attr.label(mandatory = True),
    },
)
