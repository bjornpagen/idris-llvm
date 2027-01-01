// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Cargo unit resolution, pinned toolchain discovery, standalone `rustc_private`
//! extractor orchestration, and wrapper ABI verification.

use r2i_contract::extract_wire::{
    ExtractMode, ProbeItemRequest, ProbeReport, ProbeRequest, WrapperVerifyReport,
};
use r2i_contract::ir::RuntimeProfile;
use r2i_contract::{
    Manifest, PINNED_RUSTC_CHANNEL, PINNED_RUSTC_COMMIT, Refusal,
    RefusalReason, SealedContract, sha256_bytes, sha256_str,
};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn crate_manifest(stem: &str, kind: &str, deps: &str) -> String {
    format!(
        "[workspace]\n\n[package]\nname = \"{stem}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nname = \"{stem}\"\ncrate-type = [\"{kind}\"]\n\n{deps}\n[profile.release]\npanic = \"abort\"\ncodegen-units = 1\n"
    )
}

pub fn write_crate(
    dir: &Path,
    lock: &Path,
    manifest: &str,
    lib: &str,
    extra: &[(&str, String)],
) -> Result<(), Refusal> {
    let io = |e: std::io::Error| {
        Refusal::new(
            e.to_string(),
            dir.display().to_string(),
            RefusalReason::BuildFailed,
            "check the consumer lockfile and output directory",
        )
    };
    let src = dir.join("src");
    std::fs::create_dir_all(&src).map_err(io)?;
    std::fs::write(dir.join("Cargo.toml"), manifest).map_err(io)?;
    std::fs::copy(lock, dir.join("Cargo.lock")).map_err(io)?;
    std::fs::write(src.join("lib.rs"), lib).map_err(io)?;
    for (name, text) in extra {
        std::fs::write(src.join(name), text).map_err(io)?;
    }
    Ok(())
}

fn write_json(path: &Path, val: &impl serde::Serialize, guidance: &str) -> Result<(), Refusal> {
    let bytes = serde_json::to_vec(val)
        .map_err(|e| Refusal::new(format!("cannot encode JSON: {e}"), path.display().to_string(), RefusalReason::BuildFailed, guidance))?;
    std::fs::write(path, bytes)
        .map_err(|e| Refusal::new(format!("cannot write {}: {e}", path.display()), path.display().to_string(), RefusalReason::BuildFailed, guidance))
}

fn read_json<T: serde::de::DeserializeOwned>(path: &Path, msg: &str, guidance: &str) -> Result<T, Refusal> {
    let bytes = std::fs::read(path)
        .map_err(|e| Refusal::new(format!("{msg} ({}): {e}", path.display()), path.display().to_string(), RefusalReason::BuildFailed, guidance))?;
    serde_json::from_slice(&bytes)
        .map_err(|e| Refusal::new(format!("invalid JSON in {}: {e}", path.display()), path.display().to_string(), RefusalReason::BuildFailed, guidance))
}

pub fn run_checked(
    cmd: &mut Command,
    why: RefusalReason,
    what: &str,
    where_: &str,
    guidance: &str,
) -> Result<std::process::Output, Refusal> {
    let out = cmd
        .output()
        .map_err(|e| Refusal::new(format!("{what}: {e}"), where_, why.clone(), guidance))?;
    if !out.status.success() {
        let mut notes = Vec::new();
        for stream in [&out.stdout, &out.stderr] {
            let text = String::from_utf8_lossy(stream).trim().to_owned();
            if !text.is_empty() {
                notes.push(text);
            }
        }
        return Err(Refusal::new(what, where_, why, guidance).with_notes(notes));
    }
    Ok(out)
}

/// Discovered local pinned tool paths.
#[derive(Debug, Clone)]
pub struct ToolchainPaths {
    pub rustc: PathBuf,
    pub runtime: Option<Runtime>,
    pub cargo: PathBuf,
    pub rust_sysroot: PathBuf,
    pub rustc_host: String,
    pub rustc_version: String,
    pub llvm_bin: PathBuf,
    pub idris2: PathBuf,
    pub chez: PathBuf,
}

/// Resolved consumer Cargo workspace/package metadata.
#[derive(Debug, Clone)]
pub struct ConsumerCargoInfo {
    pub cargo_toml: PathBuf,
    pub cargo_lock: PathBuf,
    pub cargo_lock_sha256: String,
    pub dependencies_toml: String,
    pub driver: Option<Driver>,
    cargo_toml_sha256: String,
    selected: BTreeSet<Package>,
}

/// One resolved owner dependency. A direct edge already supplies a name.
#[derive(Debug, Clone)]
pub struct Driver {
    pub name: String,
    source: PathBuf,
    pub dependency: Option<String>,
}

impl Driver {
    // The reactor has no build script or external dependencies. Match its
    // manifest and complete module tree to the generator at build time.
    fn check(&self) -> Result<(), Refusal> {
        let files: &[(&str, &[u8])] = &[
            ("lib.rs", include_bytes!("../../../../runtime/rust/reactor/lib.rs")),
            ("abi.rs", include_bytes!("../../../../runtime/rust/reactor/abi.rs")),
            ("socket.rs", include_bytes!("../../../../runtime/rust/reactor/socket.rs")),
            ("Cargo.toml", include_bytes!("../../../../runtime/rust/reactor/Cargo.toml")),
        ];
        if self.source.ends_with("lib.rs") && files.iter().all(|(file, bytes)| {
            std::fs::read(self.source.with_file_name(file)).is_ok_and(|s| s == *bytes)
        }) {
            return Ok(());
        }
        Err(Refusal::new(
            "the selected owner driver differs from the generator",
            self.source.display().to_string(),
            RefusalReason::AbiMismatch,
            "use the reactor source from the selected idris-llvm revision",
        ))
    }
}

#[derive(Debug, Clone)]
pub struct Runtime {
    pub dir: PathBuf,
    profile: RuntimeProfile,
}

fn runtime_profile(host: &str) -> Result<Runtime, Refusal> {
    let problem = |what: String| {
        Refusal::new(what, "runtime/rust-target", RefusalReason::TargetMismatch, "set IDRIS_LLVM_RUNTIME_DIR to the selected runtime from ./dev build")
    };
    let dir = std::env::var_os("IDRIS_LLVM_RUNTIME_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .ok_or_else(|| problem("no native runtime selected".into()))?
        .canonicalize()
        .map_err(|e| problem(e.to_string()))?;
    let path = dir.join("rust-target");
    let bytes = std::fs::read(&path).map_err(|e| problem(format!("{}: {e}", path.display())))?;
    let (triple, rt): (String, RuntimeProfile) =
        serde_json::from_slice(&bytes).map_err(|e| problem(format!("{}: {e}", path.display())))?;
    let name = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || b"-_.".contains(&c));
    if triple != host || !rt.page_size_bytes.is_power_of_two() || !name(&rt.cpu) || !rt.features.split(',').all(|f| f.strip_prefix(['+', '-']).is_some_and(name)) {
        return Err(problem(format!("invalid Rust profile for {host} at {}", path.display())));
    }
    Ok(Runtime { dir, profile: rt })
}

pub fn verify_runtime(contract: &SealedContract) -> Result<(), Refusal> {
    let rt = runtime_profile(&contract.target.rust_triple)?;
    if contract.target.runtime.as_ref() != Some(&rt.profile) {
        return RefusalReason::TargetMismatch.err(
            "provider and selected runtime disagree on the Rust target",
            rt.dir.display().to_string(),
            "regenerate the provider for this runtime",
        );
    }
    Ok(())
}

impl ToolchainPaths {
    // One rustc target for Cargo resolution, API discovery and each emitted
    // leaf. An explicit target keeps these flags off procedural macros.
    pub fn command(&self, verb: &str, extra: &str) -> Command {
        let mut flags = extra.to_owned();
        if let Some(Runtime { profile: rt, .. }) = &self.runtime {
            flags.push_str(&format!(
                " -Ctarget-cpu={} -Ctarget-feature={}",
                rt.cpu, rt.features
            ));
        }
        let mut command = Command::new(&self.cargo);
        command
            .args([verb, "--target", &self.rustc_host])
            .env("RUSTC", &self.rustc)
            .env_remove("CARGO_ENCODED_RUSTFLAGS")
            .env("RUSTFLAGS", flags);
        command
    }
}

// Cargo uses pkg_id in the unit graph and package_id in artifact messages.
#[derive(Debug, Clone, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
struct Package {
    #[serde(alias = "pkg_id")]
    package_id: String,
    features: BTreeSet<String>,
}

#[derive(Deserialize)]
struct Graph {
    roots: Vec<usize>,
    units: Vec<Unit>,
}

#[derive(Deserialize)]
struct CargoTarget {
    name: String,
    src_path: PathBuf,
}

#[derive(Deserialize)]
struct Unit {
    target: CargoTarget,
    #[serde(flatten)]
    package: Package,
    dependencies: Vec<Edge>,
}

#[derive(Deserialize)]
struct Edge {
    index: usize,
    extern_crate_name: String,
}

fn ambiguous<T>(name: &str) -> Result<T, Refusal> {
    RefusalReason::InvalidManifest.err(
        "ambiguous Cargo dependency",
        name,
        "select a single package and one direct alias for its owner driver",
    )
}

impl Graph {
    // Ask Cargo for the ordinary release graph without compiling the consumer.
    // The adapter's own package name necessarily differs from the consumer's.
    fn resolve(tc: &ToolchainPaths, manifest: &Path, name: &str) -> Result<Self, Refusal> {
        let where_ = manifest.display().to_string();
        let guidance = "resolve Cargo.toml and Cargo.lock together for this target before generating bindings";
        let output = run_checked(
            tc.command("build", "")
                .args(["--offline", "--locked", "--release", "-Zunstable-options", "--unit-graph"])
                .arg("--manifest-path")
                .arg(manifest)
                .args(["--package", name]),
            RefusalReason::InvalidManifest,
            "cannot resolve locked release dependencies",
            &where_,
            guidance,
        )?;
        serde_json::from_slice(&output.stdout).map_err(|e| {
            Refusal::new(format!("cannot parse Cargo unit graph: {e}"), where_, RefusalReason::InvalidManifest, guidance)
        })
    }

    fn dependencies(&self) -> Result<(BTreeMap<String, &Package>, BTreeSet<Package>), Refusal> {
        let get = |i: usize| {
            self.units.get(i).ok_or_else(|| {
                Refusal::new(
                    "Cargo unit graph names an absent build unit",
                    "release dependencies",
                    RefusalReason::BuildFailed,
                    "resolve the project with the pinned Cargo toolchain",
                )
            })
        };
        let mut direct = BTreeMap::new();
        let mut pending = Vec::new();
        for &root in &self.roots {
            let unit = get(root)?;
            for edge in &unit.dependencies {
                let dep = get(edge.index)?;
                // A binary can depend on its own library or build script.
                if dep.package.package_id != unit.package.package_id {
                    if let Some(other) = direct.insert(edge.extern_crate_name.clone(), &dep.package)
                        && other != &dep.package
                    {
                        return ambiguous(&edge.extern_crate_name);
                    }
                    pending.push(edge.index);
                }
            }
        }
        let mut seen = BTreeSet::new();
        let mut selected = BTreeSet::new();
        while let Some(i) = pending.pop() {
            if seen.insert(i) {
                let unit = get(i)?;
                selected.insert(unit.package.clone());
                pending.extend(unit.dependencies.iter().map(|e| e.index));
            }
        }
        Ok((direct, selected))
    }
}

impl ConsumerCargoInfo {
    // Check the packages Cargo actually compiled, not just a copied lockfile.
    // A provider can additionally link its own runtime and standard library.
    fn check_build(&self, stdout: &[u8]) -> Result<(), Refusal> {
        let mut missing: BTreeSet<_> = self.selected.iter().collect();
        for line in stdout.split(|&b| b == b'\n') {
            if let Ok(artifact) = serde_json::from_slice::<Package>(line) {
                missing.remove(&artifact);
            }
        }
        if let Some(package) = missing.first() {
            return RefusalReason::BuildFailed.err(
                format!("Cargo did not build {} with locked features {:?}", package.package_id, package.features),
                self.cargo_toml.display().to_string(),
                "ensure the generated dependency paths, versions and features match the consumer",
            );
        }
        Ok(())
    }

    pub fn check_inputs(&self) -> Result<(), Refusal> {
        if let Some(driver) = &self.driver {
            driver.check()?;
        }
        for (path, digest) in [
            (&self.cargo_toml, &self.cargo_toml_sha256),
            (&self.cargo_lock, &self.cargo_lock_sha256),
        ] {
            if !std::fs::read(path).is_ok_and(|bytes| sha256_bytes(&bytes) == *digest) {
                return RefusalReason::BuildFailed.err(
                    "Cargo input changed during generation",
                    path.display().to_string(),
                    "regenerate using the current dependency selection",
                );
            }
        }
        Ok(())
    }
}

/// Discover the pinned nightly Rust toolchain, LLVM 24 binaries, stock Idris 2, and Chez.
pub fn discover_toolchain(repo_root: &Path, uses_runtime: bool) -> Result<ToolchainPaths, Refusal> {
    let local = std::env::var_os("IDRIS_LLVM_TOOLCHAIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root.join(".toolchain"));
    let rustup_home = std::env::var_os("RUSTUP_HOME")
        .map(PathBuf::from)
        .or_else(|| {
            let candidate = local.join("rustup");
            candidate.exists().then_some(candidate)
        });

    let (rustc, cargo, rust_sysroot, rustc_version, rustc_host) =
        discover_pinned_rust(rustup_home.as_deref())?;

    let require = |path: PathBuf, check: Option<&str>, what: &str, where_: &str, guidance: &str| -> Result<PathBuf, Refusal> {
        let probe = check.map_or_else(|| path.clone(), |sub| path.join(sub));
        if !probe.exists() {
            return RefusalReason::ToolchainMismatch.err(format!("{what} not found at {}", probe.display()), where_, guidance);
        }
        Ok(path)
    };
    let env_path = |var: &str| std::env::var_os(var).map(PathBuf::from);
    let llvm_bin = require(
        env_path("LLVM_BIN").or_else(|| env_path("LLVM")).unwrap_or_else(|| local.join("llvm/bin")),
        Some("opt"),
        "LLVM 24 `opt`",
        "toolchain discovery (LLVM_BIN)",
        "run `./dev bootstrap` or set LLVM_BIN to the pinned LLVM 24 bin directory",
    )?;
    let idris2 = require(
        env_path("IDRIS2_BIN").unwrap_or_else(|| local.join("idris2/bin/idris2")),
        None,
        "stock Idris 2 binary",
        "toolchain discovery (IDRIS2_BIN)",
        "run `./dev bootstrap` or set IDRIS2_BIN to the pinned stock idris2 binary",
    )?;
    let chez = require(
        env_path("CHEZ").unwrap_or_else(|| local.join("chez/bin/scheme")),
        None,
        "Chez Scheme binary",
        "toolchain discovery (CHEZ)",
        "run `./dev bootstrap` or set CHEZ to the pinned Chez Scheme binary",
    )?;

    Ok(ToolchainPaths {
        runtime: uses_runtime.then(|| runtime_profile(&rustc_host)).transpose()?,
        rustc,
        cargo,
        rust_sysroot,
        rustc_host,
        rustc_version,
        llvm_bin,
        idris2,
        chez,
    })
}

fn discover_pinned_rust(
    rustup_home: Option<&Path>,
) -> Result<(PathBuf, PathBuf, PathBuf, String, String), Refusal> {
    // RUSTC names an actual binary in hermetic bootstraps. Only a rustup
    // proxy accepts a channel selector. Both routes verify the same commit.
    let mut sysroot_cmd = match std::env::var_os("RUSTC") {
        Some(binary) => Command::new(binary),
        None => {
            let mut proxy = Command::new("rustc");
            proxy.arg(format!("+{PINNED_RUSTC_CHANNEL}"));
            proxy
        }
    };
    sysroot_cmd.args(["--print", "sysroot"]);
    if let Some(rh) = rustup_home {
        sysroot_cmd.env("RUSTUP_HOME", rh);
    }
    let sysroot_out = run_checked(
        &mut sysroot_cmd,
        RefusalReason::ToolchainMismatch,
        &format!("failed to invoke `rustc +{PINNED_RUSTC_CHANNEL} --print sysroot`"),
        "toolchain discovery (rustc)",
        "install nightly-2026-10-09 with components rust-src, llvm-tools, rustc-dev",
    )?;
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot_out.stdout).trim());
    let rustc = sysroot.join("bin/rustc");
    let cargo = sysroot.join("bin/cargo");

    let vv_out = run_checked(
        Command::new(&rustc).arg("-vV"),
        RefusalReason::ToolchainMismatch,
        &format!("failed to execute {}", rustc.display()),
        "toolchain discovery (rustc -vV)",
        "verify the pinned toolchain binaries are executable",
    )?;
    let vv = String::from_utf8_lossy(&vv_out.stdout).into_owned();
    let release_line = vv.lines().next().unwrap_or("").trim().to_owned();
    let field = |prefix| {
        vv.lines()
            .find_map(|l| l.strip_prefix(prefix))
            .map(str::trim)
            .unwrap_or("")
    };
    let commit_line = field("commit-hash:");
    let host = match field("host:") {
        "" => "aarch64-apple-darwin".to_owned(),
        h => h.to_owned(),
    };
    if commit_line != PINNED_RUSTC_COMMIT {
        return RefusalReason::ToolchainMismatch.err(
            format!("rustc commit `{commit_line}` does not match pinned `{PINNED_RUSTC_COMMIT}` ({release_line})"),
            "toolchain discovery (rustc pin)",
            format!("pin toolchain channel `{PINNED_RUSTC_CHANNEL}` ({PINNED_RUSTC_COMMIT})"),
        );
    }

    Ok((rustc, cargo, sysroot, format!("{release_line} ({commit_line})"), host))
}

/// Build and cache the standalone `rustc_private` extractor host binary once per
/// `(rustc_version, extract/src/main.rs)` digest.
pub fn ensure_extractor(
    tc: &ToolchainPaths,
    tools_r2i_root: &Path,
    cache_dir: &Path,
) -> Result<PathBuf, Refusal> {
    let src = tools_r2i_root.join("extract/src/main.rs");
    let io_build = |path: &Path, what: &str, guidance: &str| {
        let p = path.display().to_string();
        let what = what.to_owned();
        let guidance = guidance.to_owned();
        move |e: std::io::Error| Refusal::new(format!("{what} ({p}): {e}"), p.clone(), RefusalReason::BuildFailed, guidance.clone())
    };
    let src_bytes = std::fs::read(&src)
        .map_err(io_build(&src, "cannot read extractor source", "ensure packages/rust2idris/extract/src/main.rs exists"))?;
    let key = sha256_str(&format!("{}|{}", tc.rustc_version, sha256_bytes(&src_bytes)));
    std::fs::create_dir_all(cache_dir)
        .map_err(io_build(cache_dir, "cannot create extractor cache dir", "ensure the cache directory is writable"))?;
    let bin = cache_dir.join(format!("r2i-extract-{}", &key[..12]));
    if bin.exists() {
        return Ok(bin);
    }

    let tmp_bin = cache_dir.join(format!("r2i-extract-{}.tmp.{}", &key[..12], std::process::id()));
    let lib_dir = tc.rust_sysroot.join("lib");
    let target_lib_dir = lib_dir.join("rustlib").join(&tc.rustc_host).join("lib");

    let res = run_checked(
        Command::new(&tc.rustc)
            .args(["--edition=2024", "-Clink-arg=-fuse-ld=mold", "-Dwarnings"])
            .arg(format!("-Clinker={}", tc.llvm_bin.join("clang").display()))
            .arg(&src)
            .args(["-L", &format!("native={}", lib_dir.display())])
            .args(["-C", &format!("link-arg=-Wl,-rpath,{}", lib_dir.display())])
            .args(["-C", &format!("link-arg=-Wl,-rpath,{}", target_lib_dir.display())])
            .arg("-o")
            .arg(&tmp_bin),
        RefusalReason::BuildFailed,
        "failed to build pinned rustc_private extractor",
        &src.display().to_string(),
        "inspect rustc stderr notes and verify pinned rustc-dev matches nightly-2026-10-09",
    );
    if let Err(err) = res {
        let _ = std::fs::remove_file(&tmp_bin);
        return Err(err);
    }
    std::fs::rename(&tmp_bin, &bin).map_err(|e| {
        let _ = std::fs::remove_file(&tmp_bin);
        io_build(&bin, "failed to atomically publish extractor binary", "check filesystem permissions on cache directory")(e)
    })?;
    Ok(bin)
}

/// Read the consumer crate's `Cargo.toml` and `Cargo.lock`, resolving relative path
/// dependencies cleanly while preserving dependency aliases.
pub fn resolve_consumer_cargo(
    consumer_dir: &Path,
    tc: &ToolchainPaths,
    owner: bool,
) -> Result<ConsumerCargoInfo, Refusal> {
    #[derive(Deserialize)]
    struct Consumer {
        package: Project,
        #[serde(default)]
        dependencies: toml::Table,
    }
    #[derive(Deserialize)]
    struct Project {
        name: String,
    }
    let cargo_toml = consumer_dir.join("Cargo.toml");
    let cargo_lock = consumer_dir.join("Cargo.lock");
    let bad = |path: &Path, guidance: &str| {
        let p = path.display().to_string();
        let g = guidance.to_owned();
        move |msg: String| Refusal::new(msg, p.clone(), RefusalReason::InvalidManifest, g.clone())
    };
    let toml_text = std::fs::read_to_string(&cargo_toml)
        .map_err(|e| bad(&cargo_toml, "place RustImports.toml beside a Cargo.toml with locked dependencies")(format!("cannot read consumer Cargo.toml: {e}")))?;
    let lock_bytes = std::fs::read(&cargo_lock)
        .map_err(|e| bad(&cargo_lock, "generate a committed Cargo.lock for offline reproducible builds before running rust2idris")(format!("missing or unreadable Cargo.lock: {e}")))?;
    let cargo_lock_sha256 = sha256_bytes(&lock_bytes);

    let parsed: Consumer = toml::from_str(&toml_text)
        .map_err(|e| bad(&cargo_toml, "fix Cargo.toml syntax errors before invoking rust2idris")(format!("invalid consumer Cargo.toml: {e}")))?;

    let graph = Graph::resolve(tc, &cargo_toml, &parsed.package.name)?;
    let (direct, selected) = graph.dependencies()?;
    let driver = if owner {
        let mut selected_driver = None;
        for u in &graph.units {
            if u.target.name == "idris_rt_reactor" && selected.contains(&u.package) {
                let found = (&u.package, &u.target.src_path);
                if selected_driver.replace(found).is_some_and(|prior| prior != found) {
                    return ambiguous("idris-rt-reactor");
                }
            }
        }
        let mut aliases = direct.iter().filter_map(|(name, pkg)| {
            selected_driver.is_some_and(|(driver, _)| driver == *pkg).then_some(name)
        });
        let source = selected_driver.map_or_else(
            || Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../runtime/rust/reactor/lib.rs"),
            |(_, source)| source.clone(),
        );
        let (name, dependency) = match (aliases.next(), aliases.next()) {
            (Some(name), None) => (name.clone(), None),
            (None, None) => {
                let mut name = String::from("r2i_driver");
                while direct.contains_key(&name) {
                    name.push('_');
                }
                let Some(dir) = source.parent() else {
                    return ambiguous("idris-rt-reactor");
                };
                let dep = format!("\n[dependencies.{name}]\npackage = \"idris-rt-reactor\"\npath = {dir:?}\n");
                (name, Some(dep))
            }
            _ => return ambiguous("idris-rt-reactor"),
        };
        Some(Driver { name, source, dependency })
    } else {
        None
    };
    let mut dep_entries = toml::Table::new();
    for (alias, val) in parsed.dependencies {
        let active = direct.get(&alias.replace('-', "_")).copied();
        if active.is_none() && val.get("optional").and_then(toml::Value::as_bool) == Some(true) {
            continue;
        }
        dep_entries.insert(alias, dependency(val, consumer_dir, active)?);
    }

    // Serialize the parent as well. A dependency with options is a nested
    // table and must remain under dependencies in every generated crate.
    let mut section = toml::Table::new();
    section.insert("dependencies".into(), toml::Value::Table(dep_entries));
    let dependencies_toml = toml::to_string(&section).map_err(|e| {
        Refusal::new(
            format!("cannot render Cargo dependencies: {e}"),
            cargo_toml.display().to_string(),
            RefusalReason::InvalidManifest,
            "check the dependency table in Cargo.toml",
        )
    })?;

    Ok(ConsumerCargoInfo {
        driver,
        selected,
        cargo_toml_sha256: sha256_str(&toml_text),
        cargo_toml,
        cargo_lock,
        cargo_lock_sha256,
        dependencies_toml,
    })
}

fn dependency(
    val: toml::Value,
    base_dir: &Path,
    active: Option<&Package>,
) -> Result<toml::Value, Refusal> {
    use toml::Value;
    let mut tbl = match val {
        Value::String(_) => toml::Table::from_iter([("version".into(), val)]),
        Value::Table(table) => table,
        _ => {
            return RefusalReason::InvalidManifest.err(
                "unrecognized dependency declaration",
                base_dir.display().to_string(),
                "use a Cargo dependency table or version string",
            );
        }
    };
    // Consumer features may enable an optional dependency or forward
    // features that don't appear on its dependency line.
    if let Some(unit) = active {
        tbl.remove("optional");
        tbl.insert("default-features".into(), Value::Boolean(false));
        tbl.insert(
            "features".into(),
            Value::Array(unit.features.iter().cloned().map(Value::String).collect()),
        );
    }
    if let Some(rel) = tbl.get("path").and_then(Value::as_str) {
        let joined = base_dir.join(rel);
        let canon = std::fs::canonicalize(&joined).map_err(|e| {
            Refusal::new(
                format!("cannot resolve dependency path `{rel}`: {e}"),
                joined.display().to_string(),
                RefusalReason::InvalidManifest,
                "verify every relative path dependency in Cargo.toml exists on disk",
            )
        })?;
        tbl.insert("path".to_owned(), Value::String(canon.to_string_lossy().into_owned()));
    }
    Ok(Value::Table(tbl))
}

/// Compile a checked downstream probe crate under the pinned `rustc_private` extractor,
/// validate every requested import, and return a [`SealedContract`].
pub fn extract_and_seal(
    manifest: &Manifest,
    manifest_sha256: String,
    consumer: &ConsumerCargoInfo,
    tc: &ToolchainPaths,
    extractor_bin: &Path,
    work_dir: &Path,
) -> Result<SealedContract, Refusal> {
    let probe_dir = work_dir.join("probe");
    let probe_crate = "r2i_probe_consumer";
    let probe_cargo_toml = crate_manifest(probe_crate, "rlib", &consumer.dependencies_toml);

    // A probe that implicitly links std would supply its own panic handler
    // and conceal which dependency graphs already provide one.
    let mut lib_rs = String::from("#![no_std]\n");
    let mut req_items = Vec::with_capacity(manifest.imports.len());
    for (idx, spec) in manifest.imports.iter().enumerate() {
        let probe_fn = spec.probe_name(idx);
        let owner = spec.open_type().map(|ty| format!("_: {ty}")).unwrap_or_default();
        let expr = r2i_contract::manifest::rust_item(&spec.path, spec.self_type.as_deref(), &spec.args);
        lib_rs.push_str(&format!("pub fn {probe_fn}({owner}) {{\n    let _r2i_item = {expr};\n}}\n"));
        req_items.push(ProbeItemRequest {
            probe_fn,
            as_name: spec.as_name.clone(),
            public_path: spec.path.clone(),
        });
    }
    write_crate(&probe_dir, &consumer.cargo_lock, &probe_cargo_toml, &lib_rs, &[])?;

    let req = ProbeRequest {
        probe_crate: probe_crate.to_owned(),
        mode: ExtractMode::ProbeCalls,
        items: req_items,
    };
    let req_path = work_dir.join("extract-request.json");
    let out_path = work_dir.join("extract-report.json");
    write_json(&req_path, &req, "check permissions on staging directory")?;

    let target_dir = work_dir.join("probe-target");
    let output = tc
        .command("build", "")
        .arg("--manifest-path")
        .arg(probe_dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .args(["--offline", "--release", "--message-format=json"])
        .env("RUSTC_WORKSPACE_WRAPPER", extractor_bin)
        .env("RUST_SYSROOT", &tc.rust_sysroot)
        .env("R2I_EXTRACT_REQUEST", &req_path)
        .env("R2I_EXTRACT_OUTPUT", &out_path)
        .env("R2I_RUSTC_VERSION", &tc.rustc_version)
        .output()
        .map_err(|e| {
            Refusal::new(
                format!("failed to run cargo probe build: {e}"),
                probe_dir.display().to_string(),
                RefusalReason::BuildFailed,
                "ensure pinned cargo and extractor binaries are runnable",
            )
        })?;

    if !output.status.success() {
        return Err(parse_rustc_failure_to_refusal(&output.stdout, &output.stderr, manifest));
    }

    consumer.check_build(&output.stdout)?;
    consumer.check_inputs()?;
    let report: ProbeReport = read_json(
        &out_path,
        "extractor succeeded but did not produce report",
        "verify RUSTC_WORKSPACE_WRAPPER executed for the probe crate",
    )?;

    SealedContract::seal(
        manifest,
        &report,
        &tc.rustc_host,
        tc.runtime.as_ref().map(|rt| rt.profile.clone()),
        consumer.cargo_lock_sha256.clone(),
        manifest_sha256,
    )
}

/// Capture the ABI during the very invocation that emits each adapter.
/// The native leaf is a dependency of the static library, so a workspace
/// wrapper alone would miss it.
pub struct AdapterBuild<'a> {
    pub consumer: &'a ConsumerCargoInfo,
    pub tools: &'a ToolchainPaths,
    pub extractor: &'a Path,
    pub contract: &'a SealedContract,
}

impl AdapterBuild<'_> {
    pub fn compile(
        &self,
        command: &mut Command,
        crate_name: &str,
        wrapper_dir: &Path,
        target_dir: &Path,
    ) -> Result<WrapperVerifyReport, Refusal> {
        let problem = |what: String| {
            Refusal::new(
                what,
                wrapper_dir.display().to_string(),
                RefusalReason::BuildFailed,
                "inspect the generated adapter and pinned compiler diagnostics",
            )
        };
        let io = |err: std::io::Error| problem(err.to_string());
        std::fs::create_dir_all(target_dir).map_err(io)?;
        let dir = target_dir.canonicalize().map_err(io)?;
        let req_path = dir.join("verify-request.json");
        let out_path = dir.join("verify-report.json");
        // Only a report emitted by this invocation can witness this build.
        if out_path.try_exists().map_err(io)? {
            std::fs::remove_file(&out_path).map_err(io)?;
        }
        let req = ProbeRequest {
            probe_crate: crate_name.to_owned(),
            mode: ExtractMode::VerifyWrappers,
            items: Vec::new(),
        };
        write_json(&req_path, &req, "inspect the generated adapter and pinned compiler diagnostics")?;
        let output = command
            .env("RUST_SYSROOT", &self.tools.rust_sysroot)
            .env("RUSTC_WRAPPER", self.extractor)
            .env("RUSTC_WORKSPACE_WRAPPER", "")
            .env("R2I_WRAPPER_DIR", wrapper_dir.canonicalize().map_err(io)?)
            .env("R2I_EXTRACT_REQUEST", &req_path)
            .env("R2I_EXTRACT_OUTPUT", &out_path)
            .env("R2I_RUSTC_VERSION", &self.tools.rustc_version)
            .output()
            .map_err(io)?;
        if !output.status.success() {
            return Err(problem(format!("generated adapter `{crate_name}` failed compilation"))
                .with_notes(vec![String::from_utf8_lossy(&output.stderr).trim().to_owned()]));
        }
        self.consumer.check_build(&output.stdout)?;
        let report: WrapperVerifyReport = read_json(
            &out_path,
            &format!("no ABI report from `{crate_name}`"),
            "inspect the generated adapter and pinned compiler diagnostics",
        )?;
        if report.target_llvm != self.contract.target.llvm_target
            || !RuntimeProfile::matches(
                self.contract.target.runtime.as_ref(),
                &report.cpu,
                &report.features,
            )
            || report.target_data_layout != self.contract.target.data_layout
            || report.rustc_version != self.contract.rustc_version
        {
            return RefusalReason::TargetMismatch.err(
                "wrapper compiler or target differs from the selected Rust API",
                &self.contract.module,
                "generate all artifacts under the same target profile",
            );
        }
        Ok(report)
    }
}

fn parse_rustc_failure_to_refusal(stdout: &[u8], stderr: &[u8], manifest: &Manifest) -> Refusal {
    #[derive(Deserialize)]
    struct CargoMsg {
        reason: Option<String>,
        message: Option<RustcMsg>,
    }
    #[derive(Deserialize)]
    struct RustcMsg {
        level: Option<String>,
        code: Option<RustcCode>,
        message: Option<String>,
        rendered: Option<String>,
    }
    #[derive(Deserialize)]
    struct RustcCode {
        code: Option<String>,
    }

    let mut first_code: Option<String> = None;
    let mut first_msg: Option<String> = None;
    let mut notes = Vec::new();
    let mut matched_import: Option<String> = None;

    for line in String::from_utf8_lossy(stdout).lines() {
        let Ok(CargoMsg { reason: Some(r), message: Some(msg) }) = serde_json::from_str(line) else {
            continue;
        };
        if r != "compiler-message" || msg.level.as_deref() != Some("error") {
            continue;
        }
        let code = msg.code.and_then(|c| c.code);
        let text = msg
            .message
            .unwrap_or_else(|| "rustc rejected downstream probe call".to_owned());
        let rendered = msg.rendered.unwrap_or_default().trim().to_owned();

        if first_msg.is_none() {
            first_code = code;
            first_msg = Some(text);
        }
        if matched_import.is_none() {
            matched_import = manifest.imports.iter().enumerate().find_map(|(idx, spec)| {
                (rendered.contains(&spec.probe_name(idx)) || rendered.contains(&spec.path))
                    .then(|| format!("RustImports.toml, import {} ({})", spec.as_name, spec.path))
            });
        }
        if !rendered.is_empty() && notes.len() < 4 {
            notes.push(rendered);
        }
    }

    let stderr_str = String::from_utf8_lossy(stderr).trim().to_owned();
    if notes.is_empty() && !stderr_str.is_empty() {
        notes.push(stderr_str);
    }

    let guidance = match first_code.as_deref() {
        Some("E0277") => "select concrete type arguments that satisfy all required Rust trait bounds",
        Some("E0603") => "select a publicly exported Rust path; private modules and items are unnameable",
        Some("E0573" | "E0782") => "an async handle must name its Rust type via Type::open or a qualified trait constructor",
        Some("E0425" | "E0433") => "verify the public Rust path and active Cargo features/target cfg",
        _ => "fix the Rust selection, generic arguments, or dependency features reported by rustc",
    };

    Refusal::new(
        first_msg.unwrap_or_else(|| "downstream Rust consumer compilation failed".to_owned()),
        matched_import.unwrap_or_else(|| "RustImports.toml".to_owned()),
        RefusalReason::RustcRejected { code: first_code },
        guidance,
    )
    .with_notes(notes)
}
