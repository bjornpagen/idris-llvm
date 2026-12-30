// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! `rust2idris` CLI — one command from `RustImports.toml` + `Cargo.toml` to verified
//! stock-Chez packages, native `idris-llvm` sealed descriptors, and immutable receipts.

use r2i_cargo::{
    AdapterBuild, discover_toolchain, ensure_extractor, extract_and_seal, resolve_consumer_cargo,
};
use r2i_contract::{
    CONTRACT_SCHEMA_VERSION, ContractReceipt, HostKind, Manifest, Refusal, RefusalReason,
    SealedContract, decode_imports, sha256_bytes,
};
use r2i_host_native::{build_native_artifacts, seal_direct_r2i, seal_runtime_r2i};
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
        "seal-runtime" => cmd_seal_runtime(&args[1..]),
        "generate-direct" => cmd_generate_direct(&args[1..]),
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(())
        }
        other => RefusalReason::InvalidManifest.err(
            format!("unknown subcommand `{other}`"),
            "rust2idris CLI",
            "use `generate`, `inspect`, `verify`, `seal-runtime`, or `generate-direct`",
        ),
    }
}

fn print_usage() {
    println!(
        "rust2idris — borrow-aware Rust to Idris 2 binding generator (R2I v6)\n\
         \n\
         USAGE:\n\
         \x20 rust2idris generate        --manifest <RustImports.toml> --out <dir> [--host chez|native|both]\n\
         \x20 rust2idris inspect         --manifest <RustImports.toml> [--host chez|native|both]\n\
         \x20 rust2idris verify          --out <dir> | --r2i <file.r2i> | --native-bindings <page-bytes> <dir>...\n\
         \x20 rust2idris seal-runtime    --target <triple> --thin-obj <idris_rt.thin.o> --out <idris_rt.r2i> [--extra-archive <libidris_rt.a>]... [--llvm-bin <dir>] [--module <Mod>]\n\
         \x20 rust2idris generate-direct --manifest <Direct.toml> --target <triple> --out <file.r2i> [--artifact <path>] [--llvm-bin <dir>]"
    );
}

fn cmd_seal_runtime(args: &[String]) -> Result<(), Refusal> {
    let mut target: Option<String> = None;
    let mut thin_obj: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut llvm_bin: Option<PathBuf> = None;
    let mut extra_archives: Vec<PathBuf> = Vec::new();
    let mut module = String::from("Idris.Runtime");

    let mut it = args.iter();
    while let Some(flag) = it.next() {
        let mut val = |opt: &str| {
            it.next().ok_or_else(|| {
                Refusal::new(
                    format!("missing value for `{opt}`"),
                    "rust2idris seal-runtime",
                    RefusalReason::InvalidManifest,
                    "pass --target, --thin-obj, and --out (optional --extra-archive, --llvm-bin, --module)",
                )
            })
        };
        match flag.as_str() {
            "--target" => target = Some(val(flag)?.clone()),
            "--thin-obj" => thin_obj = Some(PathBuf::from(val(flag)?)),
            "--extra-archive" => extra_archives.push(PathBuf::from(val(flag)?)),
            "--out" => out_path = Some(PathBuf::from(val(flag)?)),
            "--llvm-bin" => llvm_bin = Some(PathBuf::from(val(flag)?)),
            "--module" => module = val(flag)?.clone(),
            other => {
                return RefusalReason::InvalidManifest.err(
                    format!("unexpected argument `{other}`"),
                    "rust2idris seal-runtime",
                    "pass --target, --thin-obj, and --out (optional --extra-archive, --llvm-bin, --module)",
                );
            }
        }
    }
    let (Some(target), Some(thin_obj), Some(out_path)) = (target, thin_obj, out_path) else {
        return RefusalReason::InvalidManifest.err(
            "seal-runtime requires --target, --thin-obj, and --out",
            "rust2idris seal-runtime",
            "pass --target <triple> --thin-obj <idris_rt.thin.o> --out <idris_rt.r2i>",
        );
    };
    seal_runtime_r2i(&target, &thin_obj, &extra_archives, &out_path, llvm_bin.as_deref(), &module)?;
    println!("sealed runtime descriptor: {} (target {target})", out_path.display());
    Ok(())
}

fn cmd_generate_direct(args: &[String]) -> Result<(), Refusal> {
    let mut manifest_path: Option<PathBuf> = None;
    let mut artifact_override: Option<PathBuf> = None;
    let mut target: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut llvm_bin: Option<PathBuf> = None;

    let mut it = args.iter();
    while let Some(flag) = it.next() {
        let mut val = |opt: &str| {
            it.next().ok_or_else(|| {
                Refusal::new(
                    format!("missing value for `{opt}`"),
                    "rust2idris generate-direct",
                    RefusalReason::InvalidManifest,
                    "pass --manifest, --target, --out (optional --artifact, --llvm-bin)",
                )
            })
        };
        match flag.as_str() {
            "--manifest" => manifest_path = Some(PathBuf::from(val(flag)?)),
            "--artifact" => artifact_override = Some(PathBuf::from(val(flag)?)),
            "--target" => target = Some(val(flag)?.clone()),
            "--out" => out_path = Some(PathBuf::from(val(flag)?)),
            "--llvm-bin" => llvm_bin = Some(PathBuf::from(val(flag)?)),
            other => {
                return RefusalReason::InvalidManifest.err(
                    format!("unexpected argument `{other}`"),
                    "rust2idris generate-direct",
                    "pass --manifest, --target, --out (optional --artifact, --llvm-bin)",
                );
            }
        }
    }
    let (Some(manifest_path), Some(target), Some(out_path)) = (manifest_path, target, out_path) else {
        return RefusalReason::InvalidManifest.err(
            "generate-direct requires --manifest, --target, and --out",
            "rust2idris generate-direct",
            "pass --manifest <Direct.toml> --target <triple> --out <file.r2i>",
        );
    };
    let (manifest, _) = read_selection(&manifest_path)?;
    if manifest.direct.is_empty() {
        return RefusalReason::InvalidManifest.err(
            "manifest contains zero [[direct]] entries",
            manifest_path.display().to_string(),
            "add [[direct]] entries or use `rust2idris generate` for Cargo [[import]] manifests",
        );
    }
    let artifact_path = artifact_override
        .or_else(|| {
            manifest.artifact.as_deref().map(|rel| {
                let p = Path::new(rel);
                if p.is_absolute() {
                    p.to_path_buf()
                } else {
                    manifest_path.parent().unwrap_or_else(|| Path::new(".")).join(p)
                }
            })
        })
        .ok_or_else(|| {
            Refusal::new(
                "missing artifact path for direct import manifest",
                manifest_path.display().to_string(),
                RefusalReason::InvalidManifest,
                "set `artifact = \"<file.bc|.o|lib.a>\"` in the manifest or pass --artifact",
            )
        })?;
    seal_direct_r2i(
        &target,
        &manifest.module,
        &artifact_path,
        &manifest.direct,
        &out_path,
        llvm_bin.as_deref(),
    )?;
    println!(
        "sealed direct import descriptor: {} (module {}, target {target}, {} entries)",
        out_path.display(),
        manifest.module,
        manifest.direct.len()
    );
    Ok(())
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

    let mut it = args.iter();
    while let Some(flag) = it.next() {
        let mut val = |opt: &str| {
            it.next().ok_or_else(|| {
                Refusal::new(
                    format!("unexpected argument `{opt}`"),
                    action,
                    RefusalReason::InvalidManifest,
                    "pass --manifest and optionally --host, with --out for generation",
                )
            })
        };
        match flag.as_str() {
            "--manifest" => manifest_path = Some(PathBuf::from(val(flag)?)),
            "--out" if !inspect => out_dir = Some(PathBuf::from(val(flag)?)),
            "--host" => {
                host_sel = match val(flag)?.as_str() {
                    "chez" => HostSelection::Chez,
                    "native" => HostSelection::Native,
                    "both" => HostSelection::Both,
                    other => {
                        return RefusalReason::InvalidManifest.err(
                            format!("unsupported host `{other}`"),
                            action,
                            "choose `--host chez`, `--host native`, or `--host both`",
                        );
                    }
                };
            }
            other => {
                return RefusalReason::InvalidManifest.err(
                    format!("unexpected argument `{other}`"),
                    action,
                    "pass --manifest and optionally --host, with --out for generation",
                );
            }
        }
    }

    let Some(manifest_path) = manifest_path else {
        return RefusalReason::InvalidManifest.err(
            "missing required `--manifest <RustImports.toml>`",
            action,
            "pass `--manifest path/to/RustImports.toml`",
        );
    };
    let (repo_root, tools_r2i_root) = locate_roots()?;
    let (manifest, manifest_sha) = read_selection(&manifest_path)?;
    if !manifest.direct.is_empty() {
        return RefusalReason::InvalidManifest.err(
            "manifest contains [[direct]] file/crate imports",
            manifest_path.display().to_string(),
            "use `rust2idris generate-direct --manifest <Direct.toml> --target <triple> --out <file.r2i>`",
        );
    }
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
        return RefusalReason::InvalidManifest.err(
            "missing required --out <dir>",
            action,
            "pass --out path/to/output-dir",
        );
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
        println!(
            "module: {}\ncontract_sha256: {}\nrustc: {}\ntarget: {}",
            contract.module, contract.contract_sha256, contract.rustc_version, contract.target.llvm_target
        );
        if let Some(rt) = &contract.target.runtime {
            println!("runtime: cpu={}, features={}, page={}B", rt.cpu, rt.features, rt.page_size_bytes);
        }
        println!("data_layout: {}", contract.target.data_layout);
        for op in &contract.operations {
            println!("  - {} -> {} [resolved crate={}, def_hash={}]", op.as_name, op.public_path, op.resolved_crate, op.def_path_hash);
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
    std::fs::create_dir_all(parent).map_err(io_error)?;
    let dir_name = out_dir.file_name().and_then(|s| s.to_str()).unwrap_or("r2i-out");
    let staging = parent.join(format!(".{dir_name}.staging.{}", std::process::id()));
    std::fs::create_dir(&staging).map_err(io_error)?;

    let build_res = (|| -> Result<ContractReceipt, Refusal> {
        if owner && contract.has_panic_impl {
            return RefusalReason::UnsupportedAsync.err(
                "the shared owner driver requires a freestanding package",
                &contract.module,
                "use a no_std dependency graph without a panic handler",
            );
        }

        write_json(&staging.join("contract.json"), &contract)?;

        let build = AdapterBuild {
            consumer: &consumer,
            tools: &tc,
            extractor: &extractor,
            contract: &contract,
        };
        if !owner && host_sel != HostSelection::Native {
            let report = build_upstream_chez(&build, &staging)?;
            write_json(&staging.join("upstream/wrapper-abi.json"), &report)?;
        }

        if owner || host_sel != HostSelection::Chez {
            let provider = build_native_artifacts(&build, &staging)?;
            if owner && host_sel != HostSelection::Native {
                build_hosted_owner(&build, &repo_root, &staging, &provider.archive, &provider.descriptors)?;
                write_json(&staging.join("upstream/wrapper-abi.json"), &provider.report)?;
            }
            if host_sel == HostSelection::Chez {
                std::fs::remove_dir_all(staging.join("native")).map_err(io_error)?;
            } else {
                write_json(&staging.join("native/wrapper-abi.json"), &provider.report)?;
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
        write_json(&staging.join("receipt.json"), &receipt)?;
        consumer.check_inputs()?;
        if sha256_bytes(&std::fs::read(&manifest_path).map_err(io_error)?) != receipt.manifest_sha256 {
            return RefusalReason::BuildFailed.err(
                "import manifest changed during generation",
                manifest_path.display().to_string(),
                "regenerate from the current import manifest",
            );
        }
        if previous != published_files(&out_dir)?
            || matches!(previous.as_ref(), Some(files) if *files != inventory(&out_dir)?)
        {
            return RefusalReason::BuildFailed.err(
                "generated package has changed or contains unrecorded files",
                out_dir.display().to_string(),
                "preserve the modified files and generate into a separate directory",
            );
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
            Refusal::new(format!("cannot rotate previous output dir: {e}"), out_dir.display().to_string(), RefusalReason::BuildFailed, "verify no locked handles prevent directory replacement")
        })?;
    }
    if let Err(e) = std::fs::rename(&staging, &out_dir) {
        let _ = std::fs::remove_dir_all(&staging);
        if had_prev && let Err(restore) = std::fs::rename(&backup, &out_dir) {
            return RefusalReason::BuildFailed.err(
                format!("publication failed ({e}) and the old package could not be restored ({restore})"),
                backup.display().to_string(),
                "the previous package is retained in the backup directory",
            );
        }
        return RefusalReason::BuildFailed.err(format!("failed to publish output dir: {e}"), out_dir.display().to_string(), "check directory permissions");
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
    let usage = || {
        Refusal::new(
            "expected one publication or a target and ordered native providers",
            "rust2idris verify",
            RefusalReason::InvalidManifest,
            "use --out <dir> or --native-bindings <page-bytes> <dir>...",
        )
    };
    match args {
        [opt, path] if opt == "--r2i" => {
            let bytes = std::fs::read(path).map_err(io_error)?;
            let pkg = decode_imports(&bytes)?;
            println!(
                "verified r2i v6: {path} (kind {:?}, module {}, target {}, artifact {}, {} ops)",
                pkg.kind,
                pkg.module,
                pkg.target,
                pkg.artifact,
                pkg.operations.len()
            );
        }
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
                let actual = receipt.target.runtime.as_ref().map(|r| r.page_size_bytes)
                    .or_else(|| receipt.target.is_wasm64().then_some(65536));
                receipt.artifacts.retain(|name, _| {
                    name.starts_with("native/src/")
                        || name == "native/imports.r2i"
                        || (name.starts_with("native/lib") && name.ends_with(".a"))
                });
                let Some(archive_sha) = receipt
                    .artifacts
                    .iter()
                    .find(|(name, _)| name.starts_with("native/lib") && name.ends_with(".a"))
                    .map(|(_, sha)| sha.clone())
                else {
                    return RefusalReason::AbiMismatch.err(
                        "missing native/lib*.a digest in receipt",
                        dir,
                        "regenerate the native package",
                    );
                };
                if !receipt.hosts_built.contains(&HostKind::NativeIdrisLlvm)
                    || receipt.artifacts.is_empty()
                    || actual != Some(page)
                {
                    return RefusalReason::TargetMismatch.err(
                        format!("expected a native binding for {page}-byte pages"),
                        dir,
                        "select a native package and runtime matching the requested page size",
                    );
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

fn read_json<T: serde::de::DeserializeOwned>(
    path: &Path,
    what: &str,
    guidance: &str,
) -> Result<T, Refusal> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| Refusal::new(format!("{what}: {e}"), path.display().to_string(), RefusalReason::BuildFailed, guidance))?;
    serde_json::from_str(&text)
        .map_err(|e| Refusal::new(format!("invalid {}: {e}", path.display()), path.display().to_string(), RefusalReason::BuildFailed, guidance))
}

fn verified(out_dir: &Path) -> Result<ContractReceipt, Refusal> {
    let receipt: ContractReceipt = read_json(
        &out_dir.join("receipt.json"),
        "cannot read receipt.json",
        "run `rust2idris generate` before verifying",
    )?;
    let contract: SealedContract = read_json(
        &out_dir.join("contract.json"),
        "missing contract.json",
        "regenerate output directory",
    )?;
    if contract.contract_sha256 != receipt.contract_sha256
        || contract.contract_sha256 != contract.digest()?
        || contract.schema_version != receipt.schema_version
        || contract.target != receipt.target
        || contract.rustc_commit != receipt.rustc_commit
        || contract.rustc_version != receipt.rustc_version
        || contract.cargo_lock_sha256 != receipt.cargo_lock_sha256
        || contract.manifest_sha256 != receipt.manifest_sha256
    {
        return RefusalReason::AbiMismatch.err(
            "contract digest or build inputs differ from the receipt",
            out_dir.display().to_string(),
            "regenerate output directory",
        );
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
        return RefusalReason::AbiMismatch.err(
            "published files, host or schema differ from the generation receipt",
            mismatch.map(String::as_str).unwrap_or("receipt.json"),
            "regenerate the package from its manifest",
        );
    }
    if native {
        r2i_cargo::verify_runtime(&contract)?;
    }
    Ok(receipt)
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

fn write_json(path: &Path, value: &impl serde::Serialize) -> Result<(), Refusal> {
    std::fs::write(path, encode(value)?).map_err(io_error)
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
