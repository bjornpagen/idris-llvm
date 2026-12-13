// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Stock Idris 2 on Chez host builder and package-local shared library installer.
//!
//! Upstream host means stock Idris 2 on Chez only. Builds the generated Rust `cdylib`
//! using the pinned nightly toolchain + LLVM Clang/LLD, builds and installs the
//! `--total -Werror` Idris 2 package into a self-contained prefix, and writes a
//! relocatable package-local environment helper so downstream executables run from
//! outside the generation and build directories.

use r2i_cargo::AdapterBuild;
use r2i_contract::{HostKind, NativeDescriptor, Refusal, RefusalReason, WrapperVerifyReport};
use r2i_idris::{GeneratedIdrisPackage, generate_chez_package, generate_runtime_package};
use r2i_rust::generate_chez_crate;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn build_upstream_chez(
    build: &AdapterBuild<'_>,
    dependencies_toml: &str,
    consumer_lock: &Path,
    staging_dir: &Path,
) -> Result<WrapperVerifyReport, Refusal> {
    let contract = build.contract;
    let tools = build.tools;
    let upstream_dir = staging_dir.join("upstream");
    let rust_dir = upstream_dir.join("rust-bridge");
    let rust_src = rust_dir.join("src");
    let lib_dir = upstream_dir.join("lib");
    let rust_target_dir = upstream_dir.join("cargo-target");

    for d in [&rust_src, &lib_dir] {
        std::fs::create_dir_all(d).map_err(|e| {
            Refusal::new(
                format!("cannot create upstream staging dir {}: {e}", d.display()),
                d.display().to_string(),
                RefusalReason::BuildFailed,
                "verify staging directory permissions",
            )
        })?;
    }

    let generated_rust = generate_chez_crate(contract, dependencies_toml)?;
    std::fs::write(rust_dir.join("Cargo.toml"), &generated_rust.cargo_toml).map_err(|e| {
        Refusal::new(
            format!("cannot write generated Chez Cargo.toml: {e}"),
            rust_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "verify staging directory permissions",
        )
    })?;
    std::fs::copy(consumer_lock, rust_dir.join("Cargo.lock")).map_err(|e| {
        Refusal::new(
            format!("cannot copy consumer Cargo.lock: {e}"),
            consumer_lock.display().to_string(),
            RefusalReason::BuildFailed,
            "verify consumer Cargo.lock exists",
        )
    })?;
    std::fs::write(rust_src.join("lib.rs"), &generated_rust.lib_rs).map_err(io_fail)?;
    std::fs::write(rust_src.join("r2i_core.rs"), &generated_rust.core_rs).map_err(io_fail)?;
    std::fs::write(rust_src.join("adapter.rs"), &generated_rust.adapter_rs).map_err(io_fail)?;

    let clang = tools.llvm_bin.join("clang");
    let linker_env_key = cargo_linker_env_key(&contract.target.rust_triple);
    let rustflags = if contract.target.rust_triple.contains("apple-darwin") {
        "-Dwarnings -C link-arg=-fuse-ld=lld"
    } else {
        "-Dwarnings"
    };

    let mut build_cmd = Command::new(&tools.cargo);
    build_cmd
        .arg("build")
        .arg("--manifest-path")
        .arg(rust_dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&rust_target_dir)
        .arg("--offline")
        .arg("--release")
        .env("RUSTFLAGS", rustflags);
    if clang.exists() {
        build_cmd.env(&linker_env_key, &clang);
    }

    let report = build.compile(
        &mut build_cmd,
        &generated_rust.crate_name,
        &rust_dir,
        &rust_target_dir,
    )?;
    for op in &contract.operations {
        if !report
            .wrappers
            .iter()
            .any(|w| w.symbol_name == op.symbol_name)
        {
            return Err(Refusal::new(
                format!(
                    "compiled wrapper crate missing exported symbol `{}`",
                    op.symbol_name
                ),
                rust_dir.display().to_string(),
                RefusalReason::AbiMismatch,
                "verify generated adapter exports all contract symbols",
            ));
        }
    }

    let dylib_ext = if contract.target.rust_triple.contains("apple-darwin") {
        "dylib"
    } else {
        "so"
    };
    let dylib_filename = format!("lib{}.{dylib_ext}", generated_rust.lib_stem);
    let built_dylib = rust_target_dir.join("release").join(&dylib_filename);
    if !built_dylib.exists() {
        return Err(Refusal::new(
            format!(
                "expected built shared library not found at {}",
                built_dylib.display()
            ),
            built_dylib.display().to_string(),
            RefusalReason::BuildFailed,
            "check crate-type = [\"cdylib\"] and Cargo output path",
        ));
    }

    let staged_dylib = lib_dir.join(&dylib_filename);
    std::fs::copy(&built_dylib, &staged_dylib).map_err(io_fail)?;

    let gen_idris = generate_chez_package(contract, &generated_rust.lib_stem)?;
    install(build, &upstream_dir, gen_idris)?;
    std::fs::remove_dir_all(rust_target_dir).map_err(io_fail)?;
    Ok(report)
}

/// Link the verified provider into the one support image loaded by Chez.
/// No provider gets a private reactor or a second allocator.
pub fn build_hosted_owner(
    build: &AdapterBuild<'_>,
    root: &Path,
    staging: &Path,
    archive: &Path,
    leaves: &[NativeDescriptor],
) -> Result<(), Refusal> {
    let upstream = staging.join("upstream");
    let lib_dir = upstream.join("lib");
    std::fs::create_dir_all(&lib_dir).map_err(io_fail)?;
    let link = Command::new("sh")
        .arg(root.join("tools/chez-support.sh"))
        .arg(&lib_dir)
        .arg(archive)
        .output()
        .map_err(io_fail)?;
    if !link.status.success() {
        return Err(Refusal::new(
            "cannot compose the Chez runtime and the verified provider",
            archive.display().to_string(),
            RefusalReason::BuildFailed,
            "build the pinned shared runtime and its Chez support archive",
        )
        .with_notes(vec![String::from_utf8_lossy(&link.stderr).into_owned()]));
    }
    let package = generate_runtime_package(build.contract, leaves, HostKind::StockChez);
    install(build, &upstream, package)
}

fn install(
    build: &AdapterBuild<'_>,
    upstream_dir: &Path,
    gen_idris: GeneratedIdrisPackage,
) -> Result<(), Refusal> {
    let tools = build.tools;
    let lib_dir = upstream_dir.join("lib");
    let prefix_dir = upstream_dir.join("prefix");
    let pkg_dir = upstream_dir.join("idris-pkg");
    std::fs::create_dir_all(&prefix_dir).map_err(io_fail)?;
    let ipkg_path = gen_idris.write_to(&pkg_dir).map_err(io_fail)?;

    let stock_libdir = detect_stock_idris_libdir(&tools.idris2)?;
    let stock_support_lib = stock_libdir.join("lib");
    let stock_prefix = stock_libdir.parent().unwrap_or(&stock_libdir).to_path_buf();
    let stock_data = stock_libdir.join("support");

    let combined_libs = format!("{}:{}", lib_dir.display(), stock_support_lib.display());
    let combined_pkg_path = format!("{}:{}", prefix_dir.display(), stock_libdir.display());

    let install_out = Command::new(&tools.idris2)
        .current_dir(&pkg_dir)
        .arg("--cg")
        .arg("chez")
        .arg("--install")
        .arg(&ipkg_path)
        .env("CHEZ", &tools.chez)
        .env("IDRIS2_PREFIX", &prefix_dir)
        .env("IDRIS2_PACKAGE_PATH", &combined_pkg_path)
        .env("IDRIS2_LIBS", &combined_libs)
        .env("IDRIS2_DATA", &stock_data)
        .env("IDRIS2_STOCK_PREFIX", &stock_prefix)
        .output()
        .map_err(|e| {
            Refusal::new(
                format!("failed to invoke stock idris2 --install: {e}"),
                ipkg_path.display().to_string(),
                RefusalReason::BuildFailed,
                "verify stock idris2 and Chez Scheme are installed",
            )
        })?;
    if !install_out.status.success() {
        return Err(Refusal::new(
            format!(
                "generated Idris 2 package `{}` failed `--cg chez --total -Werror --install`",
                gen_idris.package_name
            ),
            ipkg_path.display().to_string(),
            RefusalReason::BuildFailed,
            "inspect stock Idris 2 compiler diagnostics in notes",
        )
        .with_notes(vec![
            String::from_utf8_lossy(&install_out.stdout)
                .trim()
                .to_owned(),
            String::from_utf8_lossy(&install_out.stderr)
                .trim()
                .to_owned(),
        ]));
    }

    // Run the compiler or the application with the same package search path.
    let env_sh = r#"#!/bin/sh
set -eu
dir="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
packages=$(echo "$dir"/prefix/idris2-*)
[ -d "$packages" ] || { echo "cannot locate installed Idris package" >&2; exit 1; }
export IDRIS2_PACKAGE_PATH="$packages${IDRIS2_PACKAGE_PATH:+:$IDRIS2_PACKAGE_PATH}"
export IDRIS2_LIBS="$dir/lib${IDRIS2_LIBS:+:$IDRIS2_LIBS}"
exec "$@"
"#;
    std::fs::write(upstream_dir.join("with-package.sh"), env_sh).map_err(io_fail)?;

    Ok(())
}

fn detect_stock_idris_libdir(idris2: &Path) -> Result<PathBuf, Refusal> {
    let out = Command::new(idris2).arg("--libdir").output().map_err(|e| {
        Refusal::new(
            format!("failed to query `idris2 --libdir`: {e}"),
            idris2.display().to_string(),
            RefusalReason::ToolchainMismatch,
            "verify stock idris2 binary is executable",
        )
    })?;
    if !out.status.success() {
        return Err(Refusal::new(
            "stock `idris2 --libdir` exited non-zero",
            idris2.display().to_string(),
            RefusalReason::ToolchainMismatch,
            "verify stock idris2 installation",
        ));
    }
    Ok(PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()))
}

fn cargo_linker_env_key(triple: &str) -> String {
    let upper: String = triple
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() {
                c.to_ascii_uppercase()
            } else {
                '_'
            }
        })
        .collect();
    format!("CARGO_TARGET_{upper}_LINKER")
}

fn io_fail(e: std::io::Error) -> Refusal {
    Refusal::new(
        format!("filesystem error during upstream host build: {e}"),
        "hosts/upstream",
        RefusalReason::BuildFailed,
        "check disk space and directory permissions",
    )
}
