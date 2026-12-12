// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! `rust2idris` CLI — one command from `RustImports.toml` + `Cargo.toml` to verified
//! stock-Chez packages, native `idris-llvm` sealed descriptors, and immutable receipts.

use r2i_cargo::{
    discover_toolchain, ensure_extractor, extract_and_seal, resolve_consumer_cargo,
    verify_wrapper_crate,
};
use r2i_contract::{
    CONTRACT_SCHEMA_VERSION, ContractReceipt, HostKind, Manifest, Refusal, RefusalReason,
    SealedContract, sha256_bytes,
};
use r2i_host_native::{NativeHostTools, build_native_artifacts};
use r2i_host_upstream::{UpstreamHostTools, build_upstream_chez};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Clone, Copy, PartialEq, Eq)]
enum HostSelection {
    Chez,
    Native,
    Both,
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(refusal) => {
            eprintln!("{}", refusal.render());
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<(), Refusal> {
    let Some(cmd) = args.first().map(String::as_str) else {
        print_usage();
        return Ok(());
    };
    match cmd {
        "generate" => cmd_generate(&args[1..]),
        "inspect" => cmd_inspect(&args[1..]),
        "verify" => cmd_verify(&args[1..]),
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(())
        }
        other => Err(Refusal::new(
            format!("unknown subcommand `{other}`"),
            "rust2idris CLI",
            RefusalReason::InvalidManifest,
            "use `rust2idris generate`, `rust2idris inspect`, or `rust2idris verify`",
        )),
    }
}

fn print_usage() {
    println!(
        "rust2idris — borrow-aware Rust to Idris 2 binding generator (Stock Chez + Native idris-llvm)\n\
         \n\
         USAGE:\n\
         \x20 rust2idris generate --manifest <RustImports.toml> --out <dir> [--host chez|native|both]\n\
         \x20 rust2idris inspect  --manifest <RustImports.toml>\n\
         \x20 rust2idris verify   --out <dir>"
    );
}

fn locate_roots() -> Result<(PathBuf, PathBuf), Refusal> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let tools_r2i_root = manifest_dir
        .parent()
        .ok_or_else(|| {
            Refusal::new(
                "cannot resolve tools/rust2idris root",
                "CLI startup",
                RefusalReason::BuildFailed,
                "run rust2idris from the tools/rust2idris workspace",
            )
        })?
        .to_path_buf();
    let repo_root = tools_r2i_root
        .parent()
        .and_then(Path::parent)
        .unwrap_or(&tools_r2i_root)
        .to_path_buf();
    Ok((repo_root, tools_r2i_root))
}

fn cmd_inspect(args: &[String]) -> Result<(), Refusal> {
    let mut manifest_path: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--manifest" && i + 1 < args.len() {
            manifest_path = Some(PathBuf::from(&args[i + 1]));
            i += 2;
        } else {
            return Err(Refusal::new(
                format!("unexpected argument `{}`", args[i]),
                "rust2idris inspect",
                RefusalReason::InvalidManifest,
                "usage: rust2idris inspect --manifest <RustImports.toml>",
            ));
        }
    }
    let manifest_path = manifest_path.ok_or_else(|| {
        Refusal::new(
            "missing required `--manifest <RustImports.toml>`",
            "rust2idris inspect",
            RefusalReason::InvalidManifest,
            "pass `--manifest path/to/RustImports.toml`",
        )
    })?;

    let (repo_root, tools_r2i_root) = locate_roots()?;
    let tc = discover_toolchain(&repo_root)?;
    let cache_dir = tools_r2i_root.join(".r2i-cache");
    let extractor = ensure_extractor(&tc, &tools_r2i_root, &cache_dir)?;

    let (manifest, manifest_sha) = read_selection(&manifest_path)?;
    let consumer_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let consumer = resolve_consumer_cargo(consumer_dir, &tc)?;

    let work_dir = cache_dir.join(format!("inspect-{}", std::process::id()));
    let res = extract_and_seal(
        &manifest,
        manifest_sha,
        &consumer,
        &tc,
        &extractor,
        &work_dir,
    );
    let _ = std::fs::remove_dir_all(&work_dir);
    let contract = res?;

    println!("module: {}", contract.module);
    println!("contract_sha256: {}", contract.contract_sha256);
    println!("rustc: {}", contract.rustc_version);
    println!(
        "target: {} (cpu={}, page={}B)",
        contract.target.llvm_target, contract.target.cpu, contract.target.page_size_bytes
    );
    println!("data_layout: {}", contract.target.data_layout);
    for op in &contract.operations {
        println!(
            "  - {} -> {} [resolved crate={}, def_hash={}, sym={}]",
            op.as_name, op.public_path, op.resolved_crate, op.def_path_hash, op.symbol_name
        );
    }
    Ok(())
}

fn cmd_generate(args: &[String]) -> Result<(), Refusal> {
    let mut manifest_path: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut host_sel = HostSelection::Both;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" if i + 1 < args.len() => {
                manifest_path = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--out" if i + 1 < args.len() => {
                out_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--host" if i + 1 < args.len() => {
                host_sel = match args[i + 1].as_str() {
                    "chez" => HostSelection::Chez,
                    "native" => HostSelection::Native,
                    "both" => HostSelection::Both,
                    other => {
                        return Err(Refusal::new(
                            format!("unsupported host `{other}`"),
                            "rust2idris generate --host",
                            RefusalReason::InvalidManifest,
                            "choose `--host chez`, `--host native`, or `--host both`",
                        ));
                    }
                };
                i += 2;
            }
            other => {
                return Err(Refusal::new(
                    format!("unexpected argument `{other}`"),
                    "rust2idris generate",
                    RefusalReason::InvalidManifest,
                    "usage: rust2idris generate --manifest <RustImports.toml> --out <dir> [--host chez|native|both]",
                ));
            }
        }
    }

    let manifest_path = manifest_path.ok_or_else(|| {
        Refusal::new(
            "missing required `--manifest <RustImports.toml>`",
            "rust2idris generate",
            RefusalReason::InvalidManifest,
            "pass `--manifest path/to/RustImports.toml`",
        )
    })?;
    let out_dir = out_dir.ok_or_else(|| {
        Refusal::new(
            "missing required `--out <dir>`",
            "rust2idris generate",
            RefusalReason::InvalidManifest,
            "pass `--out path/to/output-dir`",
        )
    })?;

    let (repo_root, tools_r2i_root) = locate_roots()?;
    let tc = discover_toolchain(&repo_root)?;
    let cache_dir = tools_r2i_root.join(".r2i-cache");
    let extractor = ensure_extractor(&tc, &tools_r2i_root, &cache_dir)?;

    let (manifest, manifest_sha) = read_selection(&manifest_path)?;
    let consumer_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let consumer = resolve_consumer_cargo(consumer_dir, &tc)?;

    let wanted_hosts = match host_sel {
        HostSelection::Chez => vec![HostKind::StockChez],
        HostSelection::Native => vec![HostKind::NativeIdrisLlvm],
        HostSelection::Both => vec![HostKind::StockChez, HostKind::NativeIdrisLlvm],
    };

    // A path dependency can change without altering Cargo.lock. Let the
    // compiler resolve the actual graph on every generation.
    let out_dir = std::path::absolute(&out_dir).map_err(io_error)?;
    if out_dir.exists()
        && !out_dir.join("receipt.json").is_file()
        && std::fs::read_dir(&out_dir)
            .map_err(io_error)?
            .next()
            .is_some()
    {
        return Err(Refusal::new(
            "output directory belongs to another project",
            out_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "select an empty directory or an existing Rust2Idris package",
        ));
    }
    // Build next to the destination so publication stays on one filesystem.
    let parent = out_dir.parent().unwrap_or_else(|| Path::new("."));
    std::fs::create_dir_all(parent).map_err(|e| {
        Refusal::new(
            format!("cannot create parent output dir {}: {e}", parent.display()),
            parent.display().to_string(),
            RefusalReason::BuildFailed,
            "verify parent directory is writable",
        )
    })?;
    let dir_name = out_dir
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("r2i-out");
    let staging = parent.join(format!(".{dir_name}.staging.{}", std::process::id()));
    std::fs::create_dir(&staging).map_err(|e| {
        Refusal::new(
            format!("cannot create staging dir {}: {e}", staging.display()),
            staging.display().to_string(),
            RefusalReason::BuildFailed,
            "verify directory permissions",
        )
    })?;

    let build_res = (|| -> Result<ContractReceipt, Refusal> {
        let probe_work = staging.join(".probe-work");
        let contract = extract_and_seal(
            &manifest,
            manifest_sha.clone(),
            &consumer,
            &tc,
            &extractor,
            &probe_work,
        )?;
        std::fs::remove_dir_all(&probe_work).map_err(io_error)?;

        let contract_json = serde_json::to_string_pretty(&contract).map_err(|e| {
            Refusal::new(
                format!("cannot serialize contract.json: {e}"),
                "contract.json",
                RefusalReason::BuildFailed,
                "inspect contract serialization",
            )
        })?;
        let contract_path = staging.join("contract.json");
        std::fs::write(&contract_path, &contract_json).map_err(|e| {
            Refusal::new(
                format!("cannot write contract.json: {e}"),
                contract_path.display().to_string(),
                RefusalReason::BuildFailed,
                "check disk permissions",
            )
        })?;

        if matches!(host_sel, HostSelection::Chez | HostSelection::Both) {
            let tools = UpstreamHostTools {
                cargo: tc.cargo.clone(),
                rustc: tc.rustc.clone(),
                rust_sysroot: tc.rust_sysroot.clone(),
                llvm_bin: tc.llvm_bin.clone(),
                idris2: tc.idris2.clone(),
                chez: tc.chez.clone(),
            };
            let up = build_upstream_chez(
                &contract,
                &consumer.dependencies_toml,
                &consumer.cargo_lock,
                &staging,
                &tools,
            )?;
            let abi_report = verify_wrapper_crate(
                &up.rust_crate_dir,
                &up.rust_crate_name,
                &tc,
                &extractor,
                &up.rust_target_dir.join("verify"),
            )?;
            validate_target(&abi_report, &contract)?;
            // Confirm every operation symbol appears in the verified wrapper ABI report.
            for op in &contract.operations {
                if !abi_report
                    .wrappers
                    .iter()
                    .any(|w| w.symbol_name == op.symbol_name)
                {
                    return Err(Refusal::new(
                        format!(
                            "compiled wrapper crate missing exported symbol `{}`",
                            op.symbol_name
                        ),
                        up.rust_crate_dir.display().to_string(),
                        RefusalReason::AbiMismatch,
                        "verify generated adapter exports all contract symbols",
                    ));
                }
            }
            let abi_json = encode(&abi_report)?;
            let abi_path = staging.join("upstream").join("wrapper-abi.json");
            std::fs::write(&abi_path, &abi_json).map_err(|e| {
                Refusal::new(
                    format!("cannot write wrapper-abi.json: {e}"),
                    abi_path.display().to_string(),
                    RefusalReason::BuildFailed,
                    "check permissions",
                )
            })?;
            // Keep published directory clean: drop heavy Cargo target build artifacts after copying dylib.
            std::fs::remove_dir_all(&up.rust_target_dir).map_err(io_error)?;
        }

        if matches!(host_sel, HostSelection::Native | HostSelection::Both) {
            let tools = NativeHostTools {
                cargo: tc.cargo.clone(),
                rustc: tc.rustc.clone(),
                rust_sysroot: tc.rust_sysroot.clone(),
                llvm_bin: tc.llvm_bin.clone(),
            };
            let (leaf, descriptors) = build_native_artifacts(
                &contract,
                &consumer.dependencies_toml,
                &consumer.cargo_lock,
                &staging,
                &tools,
            )?;
            let native = staging.join("native");
            let cargo_target = native.join("cargo-target");
            let report = verify_wrapper_crate(
                &native.join("leaf"),
                &leaf,
                &tc,
                &extractor,
                &cargo_target.join("verify"),
            )?;
            validate_target(&report, &contract)?;
            for desc in &descriptors {
                if !report.wrappers.iter().any(|entry| {
                    entry.symbol_name == desc.symbol_name && desc.agrees_with(&entry.abi)
                }) {
                    return Err(Refusal::new(
                        "leaf ABI does not match the native descriptor",
                        &desc.idris_name,
                        RefusalReason::AbiMismatch,
                        "check the wrapper parameter and result types",
                    ));
                }
            }
            std::fs::write(native.join("wrapper-abi.json"), encode(&report)?).map_err(io_error)?;
            std::fs::remove_dir_all(cargo_target).map_err(io_error)?;
        }

        let receipt = ContractReceipt {
            schema_version: CONTRACT_SCHEMA_VERSION,
            contract_sha256: contract.contract_sha256.clone(),
            rustc_commit: contract.rustc_commit.clone(),
            rustc_version: contract.rustc_version.clone(),
            cargo_lock_sha256: contract.cargo_lock_sha256.clone(),
            manifest_sha256: contract.manifest_sha256.clone(),
            target: contract.target.clone(),
            hosts_built: wanted_hosts.clone(),
            artifacts: inventory(&staging)?,
        };
        let receipt_json = encode(&receipt)?;
        std::fs::write(staging.join("receipt.json"), &receipt_json).map_err(|e| {
            Refusal::new(
                format!("cannot write receipt.json: {e}"),
                staging.display().to_string(),
                RefusalReason::BuildFailed,
                "check permissions",
            )
        })?;
        Ok(receipt)
    })();

    let receipt = match build_res {
        Ok(r) => r,
        Err(e) => {
            let _ = std::fs::remove_dir_all(&staging);
            return Err(e);
        }
    };

    // Retain the previous generation until the new tree is complete.
    let backup = parent.join(format!(".{dir_name}.prev.{}", std::process::id()));
    let had_prev = out_dir.exists();
    if had_prev {
        std::fs::rename(&out_dir, &backup).map_err(|e| {
            let _ = std::fs::remove_dir_all(&staging);
            Refusal::new(
                format!("cannot rotate previous output dir: {e}"),
                out_dir.display().to_string(),
                RefusalReason::BuildFailed,
                "verify no locked handles prevent directory replacement",
            )
        })?;
    }
    if let Err(e) = std::fs::rename(&staging, &out_dir) {
        if had_prev {
            let _ = std::fs::rename(&backup, &out_dir);
        }
        let _ = std::fs::remove_dir_all(&staging);
        return Err(Refusal::new(
            format!("failed to publish output dir: {e}"),
            out_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "check directory permissions",
        ));
    }
    if had_prev {
        let _ = std::fs::remove_dir_all(&backup);
    }

    println!(
        "published: {} (module {}, contract {}, {} artifacts)",
        out_dir.display(),
        manifest.module,
        receipt.contract_sha256,
        receipt.artifacts.len()
    );
    Ok(())
}

fn cmd_verify(args: &[String]) -> Result<(), Refusal> {
    let mut out_dir: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--out" && i + 1 < args.len() {
            out_dir = Some(PathBuf::from(&args[i + 1]));
            i += 2;
        } else {
            return Err(Refusal::new(
                format!("unexpected argument `{}`", args[i]),
                "rust2idris verify",
                RefusalReason::InvalidManifest,
                "usage: rust2idris verify --out <dir>",
            ));
        }
    }
    let out_dir = out_dir.ok_or_else(|| {
        Refusal::new(
            "missing required `--out <dir>`",
            "rust2idris verify",
            RefusalReason::InvalidManifest,
            "pass `--out path/to/published-dir`",
        )
    })?;
    let receipt_path = out_dir.join("receipt.json");
    let text = std::fs::read_to_string(&receipt_path).map_err(|e| {
        Refusal::new(
            format!("cannot read receipt.json: {e}"),
            receipt_path.display().to_string(),
            RefusalReason::BuildFailed,
            "run `rust2idris generate` before verifying",
        )
    })?;
    let receipt: ContractReceipt = serde_json::from_str(&text).map_err(|e| {
        Refusal::new(
            format!("corrupt receipt.json: {e}"),
            receipt_path.display().to_string(),
            RefusalReason::BuildFailed,
            "regenerate artifacts",
        )
    })?;
    verify_artifacts_on_disk(&out_dir, &receipt)?;
    println!(
        "verified: {} (contract {}, {} artifacts matched byte for byte)",
        out_dir.display(),
        receipt.contract_sha256,
        receipt.artifacts.len()
    );
    Ok(())
}

fn verify_artifacts_on_disk(out_dir: &Path, receipt: &ContractReceipt) -> Result<(), Refusal> {
    let contract_path = out_dir.join("contract.json");
    let contract_text = std::fs::read_to_string(&contract_path).map_err(|e| {
        Refusal::new(
            format!("missing contract.json: {e}"),
            contract_path.display().to_string(),
            RefusalReason::BuildFailed,
            "regenerate output directory",
        )
    })?;
    let contract: SealedContract = serde_json::from_str(&contract_text).map_err(|e| {
        Refusal::new(
            format!("invalid contract.json: {e}"),
            contract_path.display().to_string(),
            RefusalReason::BuildFailed,
            "regenerate output directory",
        )
    })?;
    if contract.contract_sha256 != receipt.contract_sha256 {
        return Err(Refusal::new(
            "contract.json digest does not match receipt.json",
            out_dir.display().to_string(),
            RefusalReason::AbiMismatch,
            "regenerate output directory",
        ));
    }
    let actual = inventory(out_dir)?;
    if receipt.schema_version != CONTRACT_SCHEMA_VERSION || receipt.artifacts != actual {
        let mismatch = actual
            .keys()
            .chain(receipt.artifacts.keys())
            .find(|name| actual.get(*name) != receipt.artifacts.get(*name));
        return Err(Refusal::new(
            "published files or schema differ from the generation receipt",
            mismatch.map(String::as_str).unwrap_or("receipt.json"),
            RefusalReason::AbiMismatch,
            "regenerate the package from its manifest",
        ));
    }
    Ok(())
}

fn io_error(e: std::io::Error) -> Refusal {
    Refusal::new(
        e.to_string(),
        "Rust2Idris package",
        RefusalReason::BuildFailed,
        "check the input and output paths",
    )
}

fn read_selection(path: &Path) -> Result<(Manifest, String), Refusal> {
    let text = std::fs::read_to_string(path).map_err(io_error)?;
    let manifest = Manifest::parse_str(&text, &path.display().to_string())?;
    Ok((manifest, sha256_bytes(text.as_bytes())))
}

fn encode(value: &impl serde::Serialize) -> Result<String, Refusal> {
    serde_json::to_string_pretty(value).map_err(|err| {
        Refusal::new(
            format!("cannot encode build evidence: {err}"),
            "Rust2Idris package",
            RefusalReason::BuildFailed,
            "check contract serialization",
        )
    })
}

fn inventory(root: &Path) -> Result<BTreeMap<String, String>, Refusal> {
    let mut pending = vec![PathBuf::new()];
    let mut files = BTreeMap::new();
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(root.join(&dir)).map_err(io_error)? {
            let entry = entry.map_err(io_error)?;
            let relative = dir.join(entry.file_name());
            if relative == Path::new("receipt.json") {
                continue;
            }
            if entry.file_type().map_err(io_error)?.is_dir() {
                pending.push(relative);
            } else {
                let bytes = std::fs::read(entry.path()).map_err(io_error)?;
                files.insert(
                    relative.to_string_lossy().into_owned(),
                    sha256_bytes(&bytes),
                );
            }
        }
    }
    Ok(files)
}

fn validate_target(
    report: &r2i_contract::WrapperVerifyReport,
    contract: &SealedContract,
) -> Result<(), Refusal> {
    if report.target_llvm != contract.target.llvm_target
        || report.target_data_layout != contract.target.data_layout
        || report.rustc_version != contract.rustc_version
    {
        return Err(Refusal::new(
            "wrapper compiler or target differs from the selected Rust API",
            &contract.module,
            RefusalReason::TargetMismatch,
            "generate all artifacts under the same target profile",
        ));
    }
    Ok(())
}
