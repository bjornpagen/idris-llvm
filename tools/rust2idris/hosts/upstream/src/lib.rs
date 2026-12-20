// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Stock Idris 2 on Chez host builder and package-local shared library installer.
//!
//! Upstream host means stock Idris 2 on Chez only. Builds the generated Rust `cdylib`
//! using the pinned nightly toolchain + LLVM Clang/LLD, builds and installs the
//! `--total -Werror` Idris 2 package into a self-contained prefix, and writes a
//! relocatable package-local environment helper so downstream executables run from
//! outside the generation and build directories.

use r2i_contract::{Refusal, RefusalReason, SealedContract, sha256_bytes};
use r2i_idris::generate_chez_package;
use r2i_rust::generate_chez_crate;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug, Clone)]
pub struct UpstreamHostTools {
    pub cargo: PathBuf,
    pub rustc: PathBuf,
    pub rust_sysroot: PathBuf,
    pub llvm_bin: PathBuf,
    pub idris2: PathBuf,
    pub chez: PathBuf,
}

#[derive(Debug, Clone)]
pub struct UpstreamBuildResult {
    pub rust_crate_dir: PathBuf,
    pub rust_crate_name: String,
    pub rust_target_dir: PathBuf,
    pub dylib_path: PathBuf,
    pub dylib_stem: String,
    pub prefix_dir: PathBuf,
    pub pkg_dir: PathBuf,
    pub generated_files: BTreeMap<String, String>,
}

pub fn build_upstream_chez(
    contract: &SealedContract,
    dep_entries: &BTreeMap<String, toml::Value>,
    consumer_dir: &Path,
    consumer_lock: &Path,
    staging_dir: &Path,
    tools: &UpstreamHostTools,
) -> Result<UpstreamBuildResult, Refusal> {
    let upstream_dir = staging_dir.join("upstream");
    let rust_dir = upstream_dir.join("rust-bridge");
    let rust_src = rust_dir.join("src");
    let lib_dir = upstream_dir.join("lib");
    let prefix_dir = upstream_dir.join("prefix");
    let pkg_dir = upstream_dir.join("idris-pkg");
    let rust_target_dir = upstream_dir.join("cargo-target");

    for d in [&rust_src, &lib_dir, &prefix_dir, &pkg_dir] {
        std::fs::create_dir_all(d).map_err(|e| {
            Refusal::new(
                format!("cannot create upstream staging dir {}: {e}", d.display()),
                d.display().to_string(),
                RefusalReason::BuildFailed,
                "verify staging directory permissions",
            )
        })?;
    }

    let generated_rust = generate_chez_crate(contract, dep_entries, consumer_dir)?;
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
        .env("RUSTC", &tools.rustc)
        .env("RUST_SYSROOT", &tools.rust_sysroot)
        .env("RUSTFLAGS", rustflags);
    if clang.exists() {
        build_cmd.env(&linker_env_key, &clang);
    }

    let build_out = build_cmd.output().map_err(|e| {
        Refusal::new(
            format!("failed to build generated Chez cdylib: {e}"),
            rust_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "verify pinned cargo, rustc, and clang/lld are available",
        )
    })?;
    if !build_out.status.success() {
        return Err(Refusal::new(
            format!("generated Chez cdylib `{}` failed to compile", generated_rust.crate_name),
            rust_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "inspect generated Rust adapter compiler diagnostics",
        )
        .with_notes(vec![
            String::from_utf8_lossy(&build_out.stderr).trim().to_owned(),
        ]));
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
            format!("expected built shared library not found at {}", built_dylib.display()),
            built_dylib.display().to_string(),
            RefusalReason::BuildFailed,
            "check crate-type = [\"cdylib\"] and Cargo output path",
        ));
    }

    let staged_dylib = lib_dir.join(&dylib_filename);
    std::fs::copy(&built_dylib, &staged_dylib).map_err(io_fail)?;

    if dylib_ext == "dylib" {
        let _ = Command::new("install_name_tool")
            .arg("-id")
            .arg(format!("@loader_path/{dylib_filename}"))
            .arg(&staged_dylib)
            .output();
    }

    let prefix_lib = prefix_dir.join("lib");
    std::fs::create_dir_all(&prefix_lib).map_err(io_fail)?;
    std::fs::copy(&staged_dylib, prefix_lib.join(&dylib_filename)).map_err(io_fail)?;

    // Generate and install Idris 2 package on stock Idris 2 + Chez.
    let gen_idris = generate_chez_package(contract, &generated_rust.lib_stem)?;
    let ipkg_path = pkg_dir.join(format!("{}.ipkg", gen_idris.package_name));
    let pub_path = pkg_dir.join(&gen_idris.public_module_relpath);
    let tr_path = pkg_dir.join(&gen_idris.transport_module_relpath);
    if let Some(parent) = pub_path.parent() {
        std::fs::create_dir_all(parent).map_err(io_fail)?;
    }
    if let Some(parent) = tr_path.parent() {
        std::fs::create_dir_all(parent).map_err(io_fail)?;
    }
    std::fs::write(&ipkg_path, &gen_idris.ipkg).map_err(io_fail)?;
    std::fs::write(&pub_path, &gen_idris.public_module_source).map_err(io_fail)?;
    std::fs::write(&tr_path, &gen_idris.transport_module_source).map_err(io_fail)?;

    let stock_libdir = detect_stock_idris_libdir(&tools.idris2)?;
    let stock_support_lib = stock_libdir.join("lib");
    let stock_prefix = stock_libdir
        .parent()
        .unwrap_or(&stock_libdir)
        .to_path_buf();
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
            String::from_utf8_lossy(&install_out.stdout).trim().to_owned(),
            String::from_utf8_lossy(&install_out.stderr).trim().to_owned(),
        ]));
    }

    // Relocatable package-local environment loader (zero hardcoded build paths).
    let env_sh = format!(
        "#!/bin/sh\n# Relocatable stock-Chez package environment for {}\nR2I_UPSTREAM_DIR=\"$(CDPATH= cd -- \"$(dirname -- \"$0\")\" && pwd)\"\nR2I_IDRIS_SUBDIR=\"$(ls -d \"$R2I_UPSTREAM_DIR\"/prefix/idris2-* 2>/dev/null | head -n 1)\"\nexport IDRIS2_PACKAGE_PATH=\"$R2I_IDRIS_SUBDIR${{IDRIS2_PACKAGE_PATH:+:$IDRIS2_PACKAGE_PATH}}\"\nexport IDRIS2_LIBS=\"$R2I_UPSTREAM_DIR/lib${{IDRIS2_LIBS:+:$IDRIS2_LIBS}}\"\n",
        gen_idris.package_name
    );
    let env_sh_path = upstream_dir.join("package-env.sh");
    std::fs::write(&env_sh_path, &env_sh).map_err(io_fail)?;

    let mut generated_files = BTreeMap::new();
    record_file(&mut generated_files, "upstream/rust-bridge/Cargo.toml", &rust_dir.join("Cargo.toml"))?;
    record_file(&mut generated_files, "upstream/rust-bridge/src/r2i_core.rs", &rust_src.join("r2i_core.rs"))?;
    record_file(&mut generated_files, "upstream/rust-bridge/src/adapter.rs", &rust_src.join("adapter.rs"))?;
    record_file(&mut generated_files, &format!("upstream/lib/{dylib_filename}"), &staged_dylib)?;
    record_file(&mut generated_files, &format!("upstream/idris-pkg/{}.ipkg", gen_idris.package_name), &ipkg_path)?;
    record_file(&mut generated_files, &format!("upstream/idris-pkg/{}", gen_idris.public_module_relpath), &pub_path)?;
    record_file(&mut generated_files, &format!("upstream/idris-pkg/{}", gen_idris.transport_module_relpath), &tr_path)?;
    record_file(&mut generated_files, "upstream/package-env.sh", &env_sh_path)?;

    Ok(UpstreamBuildResult {
        rust_crate_dir: rust_dir,
        rust_crate_name: generated_rust.crate_name,
        rust_target_dir,
        dylib_path: staged_dylib,
        dylib_stem: generated_rust.lib_stem,
        prefix_dir,
        pkg_dir,
        generated_files,
    })
}

fn detect_stock_idris_libdir(idris2: &Path) -> Result<PathBuf, Refusal> {
    let out = Command::new(idris2)
        .arg("--libdir")
        .output()
        .map_err(|e| {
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

fn record_file(
    map: &mut BTreeMap<String, String>,
    rel: &str,
    path: &Path,
) -> Result<(), Refusal> {
    let bytes = std::fs::read(path).map_err(io_fail)?;
    map.insert(rel.to_owned(), sha256_bytes(&bytes));
    Ok(())
}

fn io_fail(e: std::io::Error) -> Refusal {
    Refusal::new(
        format!("filesystem error during upstream host build: {e}"),
        "hosts/upstream",
        RefusalReason::BuildFailed,
        "check disk space and directory permissions",
    )
}
