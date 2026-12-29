// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! `rust2idris` CLI — one command from `RustImports.toml` + `Cargo.toml` to verified
//! stock-Chez packages, native `idris-llvm` sealed descriptors, and immutable receipts.

use r2i_cargo::{
    AdapterBuild, discover_toolchain, ensure_extractor, extract_and_seal, resolve_consumer_cargo,
};
use r2i_contract::{
    CONTRACT_SCHEMA_VERSION, ContractReceipt, HostKind, Manifest, Refusal, RefusalReason,
    SealedContract, sha256_bytes,
};
use r2i_host_native::build_native_artifacts;
use r2i_host_upstream::{build_hosted_owner, build_upstream_chez};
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
        "generate" => cmd_prepare(&args[1..], false),
        "inspect" => cmd_prepare(&args[1..], true),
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
         \x20 rust2idris inspect  --manifest <RustImports.toml> [--host chez|native|both]\n\
         \x20 rust2idris verify   --out <dir> | --native-bindings <page-bytes> <dir>..."
    );
}

fn locate_roots() -> Result<(PathBuf, PathBuf), Refusal> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let tools_r2i_root = manifest_dir
        .parent()
        .ok_or_else(|| {
            Refusal::new(
                "cannot resolve packages/rust2idris root",
                "CLI startup",
                RefusalReason::BuildFailed,
                "run rust2idris from the packages/rust2idris workspace",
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

fn extractor_cache(root: &Path) -> PathBuf {
    std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.to_owned())
        .join(".r2i-cache")
}

fn cmd_prepare(args: &[String], inspect: bool) -> Result<(), Refusal> {
    let action = if inspect {
        "rust2idris inspect"
    } else {
        "rust2idris generate"
    };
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
            "--out" if !inspect && i + 1 < args.len() => {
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
                            action,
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
                    action,
                    RefusalReason::InvalidManifest,
                    "pass --manifest and optionally --host, with --out for generation",
                ));
            }
        }
    }

    let manifest_path = manifest_path.ok_or_else(|| {
        Refusal::new(
            "missing required `--manifest <RustImports.toml>`",
            action,
            RefusalReason::InvalidManifest,
            "pass `--manifest path/to/RustImports.toml`",
        )
    })?;
    let (repo_root, tools_r2i_root) = locate_roots()?;
    let (manifest, manifest_sha) = read_selection(&manifest_path)?;
    let consumer_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let owner = manifest
        .imports
        .iter()
        .any(|op| op.driver == r2i_contract::manifest::Driver::Owner);
    let tc = discover_toolchain(&repo_root, owner || host_sel != HostSelection::Chez)?;
    let cache_dir = extractor_cache(&tools_r2i_root);
    let extractor = ensure_extractor(&tc, &tools_r2i_root, &cache_dir)?;
    let consumer = resolve_consumer_cargo(consumer_dir, &tc, owner)?;
    if !inspect && out_dir.is_none() {
        return Err(Refusal::new(
            "missing required --out <dir>",
            action,
            RefusalReason::InvalidManifest,
            "pass --out path/to/output-dir",
        ));
    }
    let work_dir = std::path::absolute(&cache_dir)
        .map_err(io_error)?
        .join(format!("probe-{}", std::process::id()));
    std::fs::create_dir(&work_dir).map_err(io_error)?;
    let res = extract_and_seal(
        &manifest,
        manifest_sha,
        &consumer,
        &tc,
        &extractor,
        &work_dir,
    );
    let cleanup = std::fs::remove_dir_all(&work_dir);
    let contract = res?;
    cleanup.map_err(io_error)?;
    let Some(out_dir) = out_dir else {
        println!("module: {}", contract.module);
        println!("contract_sha256: {}", contract.contract_sha256);
        println!("rustc: {}", contract.rustc_version);
        println!("target: {}", contract.target.llvm_target);
        if let Some(rt) = &contract.target.runtime {
            println!(
                "runtime: cpu={}, features={}, page={}B",
                rt.cpu, rt.features, rt.page_size_bytes
            );
        }
        println!("data_layout: {}", contract.target.data_layout);
        for op in &contract.operations {
            println!(
                "  - {} -> {} [resolved crate={}, def_hash={}]",
                op.as_name, op.public_path, op.resolved_crate, op.def_path_hash
            );
        }
        return Ok(());
    };

    let wanted_hosts = match host_sel {
        HostSelection::Chez => vec![HostKind::StockChez],
        HostSelection::Native => vec![HostKind::NativeIdrisLlvm],
        HostSelection::Both => vec![HostKind::StockChez, HostKind::NativeIdrisLlvm],
    };

    // A path dependency can change without altering Cargo.lock. Let the
    // compiler resolve the actual graph on every generation.
    let out_dir = std::path::absolute(&out_dir).map_err(io_error)?;
    let previous = published_files(&out_dir)?;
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
        if owner && contract.has_panic_impl {
            return Err(Refusal::new(
                "the shared owner driver requires a freestanding package",
                &contract.module,
                RefusalReason::UnsupportedAsync,
                "use a no_std dependency graph without a panic handler",
            ));
        }

        std::fs::write(staging.join("contract.json"), encode(&contract)?).map_err(io_error)?;

        let build = AdapterBuild {
            consumer: &consumer,
            tools: &tc,
            extractor: &extractor,
            contract: &contract,
        };
        if !owner && host_sel != HostSelection::Native {
            let report = build_upstream_chez(&build, &staging)?;
            std::fs::write(staging.join("upstream/wrapper-abi.json"), encode(&report)?)
                .map_err(io_error)?;
        }

        if owner || host_sel != HostSelection::Chez {
            let provider = build_native_artifacts(&build, &staging)?;
            let report = encode(&provider.report)?;
            if owner && host_sel != HostSelection::Native {
                build_hosted_owner(
                    &build,
                    &repo_root,
                    &staging,
                    &provider.archive,
                    &provider.descriptors,
                )?;
                std::fs::write(staging.join("upstream/wrapper-abi.json"), &report)
                    .map_err(io_error)?;
            }
            if host_sel == HostSelection::Chez {
                std::fs::remove_dir_all(staging.join("native")).map_err(io_error)?;
            } else {
                std::fs::write(staging.join("native/wrapper-abi.json"), report)
                    .map_err(io_error)?;
            }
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
        std::fs::write(staging.join("receipt.json"), encode(&receipt)?).map_err(io_error)?;
        consumer.check_inputs()?;
        if sha256_bytes(&std::fs::read(&manifest_path).map_err(io_error)?)
            != receipt.manifest_sha256
        {
            return Err(Refusal::new(
                "import manifest changed during generation",
                manifest_path.display().to_string(),
                RefusalReason::BuildFailed,
                "regenerate from the current import manifest",
            ));
        }
        if previous != published_files(&out_dir)?
            || matches!(previous.as_ref(), Some(files) if *files != inventory(&out_dir)?)
        {
            return Err(Refusal::new(
                "generated package has changed or contains unrecorded files",
                out_dir.display().to_string(),
                RefusalReason::BuildFailed,
                "preserve the modified files and generate into a separate directory",
            ));
        }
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
        let _ = std::fs::remove_dir_all(&staging);
        if had_prev && let Err(restore) = std::fs::rename(&backup, &out_dir) {
            return Err(Refusal::new(
                format!(
                    "publication failed ({e}) and the old package could not be restored ({restore})"
                ),
                backup.display().to_string(),
                RefusalReason::BuildFailed,
                "the previous package is retained in the backup directory",
            ));
        }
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

// Upgrades can replace an earlier schema. Ownership depends only on the
// previous file inventory, whereas verify requires a current contract.
fn published_files(dir: &Path) -> Result<Option<BTreeMap<String, String>>, Refusal> {
    #[derive(serde::Deserialize)]
    struct Published {
        artifacts: BTreeMap<String, String>,
    }
    if !dir.exists() || std::fs::read_dir(dir).map_err(io_error)?.next().is_none() {
        return Ok(None);
    }
    let receipt = std::fs::read(dir.join("receipt.json"))
        .ok()
        .and_then(|bytes| serde_json::from_slice::<Published>(&bytes).ok())
        .filter(|r| r.artifacts.contains_key("contract.json"))
        .ok_or_else(|| {
            Refusal::new(
                "output directory has no Rust2Idris inventory",
                dir.display().to_string(),
                RefusalReason::BuildFailed,
                "select an empty directory or an existing Rust2Idris package",
            )
        })?;
    Ok(Some(receipt.artifacts))
}

fn cmd_verify(args: &[String]) -> Result<(), Refusal> {
    let usage = || Refusal::new(
        "expected one publication or a target and ordered native providers",
        "rust2idris verify",
        RefusalReason::InvalidManifest,
        "use --out <dir> or --native-bindings <page-bytes> <dir>...",
    );
    match args {
        [opt, dir] if opt == "--out" => {
            let receipt = verified(Path::new(dir))?;
            println!(
                "verified: {dir} (contract {}, {} artifacts matched byte for byte)",
                receipt.contract_sha256,
                receipt.artifacts.len()
            );
        }
        [opt, page, dirs @ ..] if opt == "--native-bindings" && !dirs.is_empty() => {
            let page = page.parse::<u64>().map_err(|_| usage())?;
            let mut bindings = Vec::with_capacity(dirs.len());
            for dir in dirs {
                let mut receipt = verified(Path::new(dir))?;
                let actual = receipt.target.runtime.as_ref().map(|r| r.page_size_bytes);
                receipt.artifacts.retain(|name, _| {
                    name.starts_with("native/src/")
                        || name == "native/imports.r2i"
                        || (name.starts_with("native/lib") && name.ends_with(".a"))
                });
                let archive_sha = receipt
                    .artifacts
                    .iter()
                    .find(|(name, _)| name.starts_with("native/lib") && name.ends_with(".a"))
                    .map(|(_, sha)| sha.clone());
                let Some(archive_sha) = archive_sha else {
                    return Err(Refusal::new(
                        "missing native/lib*.a digest in receipt",
                        dir,
                        RefusalReason::AbiMismatch,
                        "regenerate the native package",
                    ));
                };
                if !receipt.hosts_built.contains(&HostKind::NativeIdrisLlvm)
                    || receipt.artifacts.is_empty() || actual != Some(page)
                {
                    return Err(Refusal::new(
                        format!("expected a native binding for {page}-byte pages"),
                        dir,
                        RefusalReason::TargetMismatch,
                        "select a native package and runtime matching the requested page size",
                    ));
                }
                bindings.push((receipt.contract_sha256, archive_sha, receipt.artifacts));
            }
            // Source order controls resolution. Generated Idris bodies can
            // change without changing the provider's interface or archive.
            println!("{}", sha256_bytes(encode(&bindings)?.as_bytes()));
            for (digest, archive_sha, _) in bindings {
                println!("{digest} {archive_sha}");
            }
        }
        _ => return Err(usage()),
    }
    Ok(())
}

fn verified(out_dir: &Path) -> Result<ContractReceipt, Refusal> {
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
    verify_artifacts_on_disk(out_dir, &receipt)?;
    Ok(receipt)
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
    if contract.contract_sha256 != receipt.contract_sha256
        || contract.contract_sha256 != contract.digest()?
        || contract.schema_version != receipt.schema_version
        || contract.target != receipt.target
        || contract.rustc_commit != receipt.rustc_commit
        || contract.rustc_version != receipt.rustc_version
        || contract.cargo_lock_sha256 != receipt.cargo_lock_sha256
        || contract.manifest_sha256 != receipt.manifest_sha256
    {
        return Err(Refusal::new(
            "contract digest or build inputs differ from the receipt",
            out_dir.display().to_string(),
            RefusalReason::AbiMismatch,
            "regenerate output directory",
        ));
    }
    let actual = inventory(out_dir)?;
    let native = actual.contains_key("native/imports.r2i");
    if receipt.schema_version != CONTRACT_SCHEMA_VERSION
        || receipt.artifacts != actual
        || native != receipt.hosts_built.contains(&HostKind::NativeIdrisLlvm)
    {
        let mismatch = actual
            .keys()
            .chain(receipt.artifacts.keys())
            .find(|name| actual.get(*name) != receipt.artifacts.get(*name));
        return Err(Refusal::new(
            "published files, host or schema differ from the generation receipt",
            mismatch.map(String::as_str).unwrap_or("receipt.json"),
            RefusalReason::AbiMismatch,
            "regenerate the package from its manifest",
        ));
    }
    if native {
        r2i_cargo::verify_runtime(&contract)?;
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
