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

/// Discovered local pinned tool paths (never hardcoded to machine-local lab paths).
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
        Refusal::new(
            what,
            "runtime/rust-target",
            RefusalReason::TargetMismatch,
            "set IDRIS_LLVM_RUNTIME_DIR to the selected runtime from ./dev build",
        )
    };
    let dir = std::env::var_os("IDRIS_LLVM_RUNTIME_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .ok_or_else(|| problem("no native runtime selected".into()))?;
    let dir = dir
        .canonicalize()
        .map_err(|e| problem(format!("{}: {e}", dir.display())))?;
    let path = dir.join("rust-target");
    let bytes = std::fs::read(&path).map_err(|e| problem(format!("{}: {e}", path.display())))?;
    let (triple, rt): (String, RuntimeProfile) =
        serde_json::from_slice(&bytes).map_err(|e| problem(format!("{}: {e}", path.display())))?;
    let name = |s: &str| {
        !s.is_empty()
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"-_.".contains(&c))
    };
    if triple != host
        || !rt.page_size_bytes.is_power_of_two()
        || !name(&rt.cpu)
        || !rt
            .features
            .split(',')
            .all(|f| f.strip_prefix(['+', '-']).is_some_and(name))
    {
        return Err(problem(format!(
            "invalid Rust profile for {host} at {}",
            path.display()
        )));
    }
    Ok(Runtime { dir, profile: rt })
}

pub fn verify_runtime(contract: &SealedContract) -> Result<(), Refusal> {
    let rt = runtime_profile(&contract.target.rust_triple)?;
    if contract.target.runtime.as_ref() != Some(&rt.profile) {
        return Err(Refusal::new(
            "provider and selected runtime disagree on the Rust target",
            rt.dir.display().to_string(),
            RefusalReason::TargetMismatch,
            "regenerate the provider for this runtime",
        ));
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

fn ambiguous(name: &str) -> Refusal {
    Refusal::new(
        "ambiguous Cargo dependency",
        name,
        RefusalReason::InvalidManifest,
        "select a single package and one direct alias for its owner driver",
    )
}

impl Graph {
    // Ask Cargo for the ordinary release graph without compiling the consumer.
    // The adapter's own package name necessarily differs from the consumer's.
    fn resolve(tc: &ToolchainPaths, manifest: &Path, name: &str) -> Result<Self, Refusal> {
        let problem = |why: String| {
            Refusal::new(
                format!("cannot resolve locked release dependencies: {why}"),
                manifest.display().to_string(),
                RefusalReason::InvalidManifest,
                "resolve Cargo.toml and Cargo.lock together for this target before generating bindings",
            )
        };
        let output = tc
            .command("build", "")
            .args([
                "--offline",
                "--locked",
                "--release",
                "-Zunstable-options",
                "--unit-graph",
            ])
            .arg("--manifest-path")
            .arg(manifest)
            .arg("--package")
            .arg(name)
            .output()
            .map_err(|e| problem(e.to_string()))?;
        if !output.status.success() {
            return Err(problem(
                String::from_utf8_lossy(&output.stderr).trim().to_owned(),
            ));
        }
        serde_json::from_slice(&output.stdout).map_err(|e| problem(e.to_string()))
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
                        return Err(ambiguous(&edge.extern_crate_name));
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
            return Err(Refusal::new(
                format!(
                    "Cargo did not build {} with locked features {:?}",
                    package.package_id, package.features
                ),
                self.cargo_toml.display().to_string(),
                RefusalReason::BuildFailed,
                "ensure the generated dependency paths, versions and features match the consumer",
            ));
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
                return Err(Refusal::new(
                    "Cargo input changed during generation",
                    path.display().to_string(),
                    RefusalReason::BuildFailed,
                    "regenerate using the current dependency selection",
                ));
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

    let llvm_bin = std::env::var_os("LLVM_BIN")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("LLVM").map(PathBuf::from))
        .unwrap_or_else(|| local.join("llvm").join("bin"));
    if !llvm_bin.join("opt").exists() {
        return Err(Refusal::new(
            format!("LLVM 24 `opt` not found under {}", llvm_bin.display()),
            "toolchain discovery (LLVM_BIN)",
            RefusalReason::ToolchainMismatch,
            "run `make bootstrap` or set LLVM_BIN to the pinned LLVM 24 bin directory",
        ));
    }

    let idris2 = std::env::var_os("IDRIS2_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| local.join("idris2/bin/idris2"));
    if !idris2.exists() {
        return Err(Refusal::new(
            format!("stock Idris 2 binary not found at {}", idris2.display()),
            "toolchain discovery (IDRIS2_BIN)",
            RefusalReason::ToolchainMismatch,
            "run `make bootstrap` or set IDRIS2_BIN to the pinned stock idris2 binary",
        ));
    }

    let chez = std::env::var_os("CHEZ")
        .map(PathBuf::from)
        .unwrap_or_else(|| local.join("chez/bin/scheme"));
    if !chez.exists() {
        return Err(Refusal::new(
            format!("Chez Scheme binary not found at {}", chez.display()),
            "toolchain discovery (CHEZ)",
            RefusalReason::ToolchainMismatch,
            "run `make bootstrap` or set CHEZ to the pinned Chez Scheme binary",
        ));
    }

    Ok(ToolchainPaths {
        runtime: uses_runtime
            .then(|| runtime_profile(&rustc_host))
            .transpose()?,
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
    let sysroot_out = sysroot_cmd.output().map_err(|e| {
        Refusal::new(
            format!("failed to invoke `rustc +{PINNED_RUSTC_CHANNEL}`: {e}"),
            "toolchain discovery (rustc)",
            RefusalReason::ToolchainMismatch,
            "ensure pinned nightly-2026-10-09 is installed under RUSTUP_HOME",
        )
    })?;
    if !sysroot_out.status.success() {
        return Err(Refusal::new(
            format!(
                "`rustc +{PINNED_RUSTC_CHANNEL} --print sysroot` failed: {}",
                String::from_utf8_lossy(&sysroot_out.stderr).trim()
            ),
            "toolchain discovery (rustc)",
            RefusalReason::ToolchainMismatch,
            "install nightly-2026-10-09 with components rust-src, llvm-tools, rustc-dev",
        ));
    }
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot_out.stdout).trim());
    let rustc = sysroot.join("bin").join("rustc");
    let cargo = sysroot.join("bin").join("cargo");

    let vv_out = Command::new(&rustc).arg("-vV").output().map_err(|e| {
        Refusal::new(
            format!("failed to execute {}: {e}", rustc.display()),
            "toolchain discovery (rustc -vV)",
            RefusalReason::ToolchainMismatch,
            "verify the pinned toolchain binaries are executable",
        )
    })?;
    let vv = String::from_utf8_lossy(&vv_out.stdout).into_owned();
    let release_line = vv.lines().next().unwrap_or("").trim().to_owned();
    let commit_line = vv
        .lines()
        .find_map(|l| l.strip_prefix("commit-hash:"))
        .map(str::trim)
        .unwrap_or("");
    let host = vv
        .lines()
        .find_map(|l| l.strip_prefix("host:"))
        .map(str::trim)
        .unwrap_or("aarch64-apple-darwin")
        .to_owned();

    if commit_line != PINNED_RUSTC_COMMIT {
        return Err(Refusal::new(
            format!(
                "rustc commit `{commit_line}` does not match pinned `{PINNED_RUSTC_COMMIT}` ({release_line})"
            ),
            "toolchain discovery (rustc pin)",
            RefusalReason::ToolchainMismatch,
            format!("pin toolchain channel `{PINNED_RUSTC_CHANNEL}` ({PINNED_RUSTC_COMMIT})"),
        ));
    }

    Ok((
        rustc,
        cargo,
        sysroot,
        format!("{release_line} ({commit_line})"),
        host,
    ))
}

/// Build and cache the standalone `rustc_private` extractor host binary once per
/// `(rustc_version, extract/src/main.rs)` digest.
pub fn ensure_extractor(
    tc: &ToolchainPaths,
    tools_r2i_root: &Path,
    cache_dir: &Path,
) -> Result<PathBuf, Refusal> {
    let src = tools_r2i_root.join("extract").join("src").join("main.rs");
    let src_bytes = std::fs::read(&src).map_err(|e| {
        Refusal::new(
            format!("cannot read extractor source {}: {e}", src.display()),
            src.display().to_string(),
            RefusalReason::BuildFailed,
            "ensure packages/rust2idris/extract/src/main.rs exists",
        )
    })?;
    let key = sha256_str(&format!(
        "{}|{}",
        tc.rustc_version,
        sha256_bytes(&src_bytes)
    ));
    std::fs::create_dir_all(cache_dir).map_err(|e| {
        Refusal::new(
            format!(
                "cannot create extractor cache dir {}: {e}",
                cache_dir.display()
            ),
            cache_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "ensure the cache directory is writable",
        )
    })?;
    let bin = cache_dir.join(format!("r2i-extract-{}", &key[..12]));
    if bin.exists() {
        return Ok(bin);
    }

    let tmp_bin = cache_dir.join(format!(
        "r2i-extract-{}.tmp.{}",
        &key[..12],
        std::process::id()
    ));
    let lib_dir = tc.rust_sysroot.join("lib");
    let target_lib_dir = tc
        .rust_sysroot
        .join("lib")
        .join("rustlib")
        .join(&tc.rustc_host)
        .join("lib");

    let out = Command::new(&tc.rustc)
        .arg("--edition=2024")
        .arg(format!("-Clinker={}", tc.llvm_bin.join("clang").display()))
        .arg("-Clink-arg=-fuse-ld=lld")
        .arg("-Dwarnings")
        .arg(&src)
        .arg("-L")
        .arg(format!("native={}", lib_dir.display()))
        .arg("-C")
        .arg(format!("link-arg=-Wl,-rpath,{}", lib_dir.display()))
        .arg("-C")
        .arg(format!("link-arg=-Wl,-rpath,{}", target_lib_dir.display()))
        .arg("-o")
        .arg(&tmp_bin)
        .output()
        .map_err(|e| {
            Refusal::new(
                format!("failed to compile rustc_private extractor: {e}"),
                src.display().to_string(),
                RefusalReason::BuildFailed,
                "verify rustc-dev component is installed in the pinned nightly toolchain",
            )
        })?;
    if !out.status.success() {
        let _ = std::fs::remove_file(&tmp_bin);
        return Err(Refusal::new(
            "failed to build pinned rustc_private extractor",
            src.display().to_string(),
            RefusalReason::BuildFailed,
            "inspect rustc stderr notes and verify pinned rustc-dev matches nightly-2026-10-09",
        )
        .with_notes(vec![String::from_utf8_lossy(&out.stderr).trim().to_owned()]));
    }
    std::fs::rename(&tmp_bin, &bin).map_err(|e| {
        let _ = std::fs::remove_file(&tmp_bin);
        Refusal::new(
            format!("failed to atomically publish extractor binary: {e}"),
            bin.display().to_string(),
            RefusalReason::BuildFailed,
            "check filesystem permissions on cache directory",
        )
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
    let toml_text = std::fs::read_to_string(&cargo_toml).map_err(|e| {
        Refusal::new(
            format!("cannot read consumer Cargo.toml: {e}"),
            cargo_toml.display().to_string(),
            RefusalReason::InvalidManifest,
            "place RustImports.toml beside a Cargo.toml with locked dependencies",
        )
    })?;
    let lock_bytes = std::fs::read(&cargo_lock).map_err(|e| {
        Refusal::new(
            format!("missing or unreadable Cargo.lock: {e}"),
            cargo_lock.display().to_string(),
            RefusalReason::InvalidManifest,
            "generate a committed Cargo.lock for offline reproducible builds before running rust2idris",
        )
    })?;
    let cargo_lock_sha256 = sha256_bytes(&lock_bytes);

    let parsed: Consumer = toml::from_str(&toml_text).map_err(|e| {
        Refusal::new(
            format!("invalid consumer Cargo.toml: {e}"),
            cargo_toml.display().to_string(),
            RefusalReason::InvalidManifest,
            "fix Cargo.toml syntax errors before invoking rust2idris",
        )
    })?;

    let graph = Graph::resolve(tc, &cargo_toml, &parsed.package.name)?;
    let (direct, selected) = graph.dependencies()?;
    let driver = if owner {
        let mut selected_driver = None;
        for u in &graph.units {
            if u.target.name == "idris_rt_reactor" && selected.contains(&u.package) {
                let found = (&u.package, &u.target.src_path);
                if selected_driver.replace(found).is_some_and(|prior| prior != found) {
                    return Err(ambiguous("idris-rt-reactor"));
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
                let dir = source.parent().ok_or_else(|| ambiguous("idris-rt-reactor"))?;
                let dep = format!("\n[dependencies.{name}]\npackage = \"idris-rt-reactor\"\npath = {dir:?}\n");
                (name, Some(dep))
            }
            _ => return Err(ambiguous("idris-rt-reactor")),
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
            return Err(Refusal::new(
                "unrecognized dependency declaration",
                base_dir.display().to_string(),
                RefusalReason::InvalidManifest,
                "use a Cargo dependency table or version string",
            ));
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
        tbl.insert(
            "path".to_owned(),
            toml::Value::String(canon.to_string_lossy().into_owned()),
        );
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
    let src_dir = probe_dir.join("src");
    std::fs::create_dir_all(&src_dir).map_err(|e| {
        Refusal::new(
            format!("cannot create probe workspace: {e}"),
            probe_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "ensure staging work directory is writable",
        )
    })?;

    let probe_crate = "r2i_probe_consumer";
    let deps_toml = &consumer.dependencies_toml;
    let probe_cargo_toml = format!(
        "[workspace]\n\n[package]\nname = \"{probe_crate}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\ncrate-type = [\"rlib\"]\n\n{deps_toml}\n[profile.release]\npanic = \"abort\"\ncodegen-units = 1\n"
    );
    std::fs::write(probe_dir.join("Cargo.toml"), probe_cargo_toml).map_err(|e| {
        Refusal::new(
            format!("cannot write probe Cargo.toml: {e}"),
            probe_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "check permissions on staging directory",
        )
    })?;
    std::fs::copy(&consumer.cargo_lock, probe_dir.join("Cargo.lock")).map_err(|e| {
        Refusal::new(
            format!("cannot copy Cargo.lock into probe workspace: {e}"),
            consumer.cargo_lock.display().to_string(),
            RefusalReason::BuildFailed,
            "ensure consumer Cargo.lock is readable",
        )
    })?;

    // A probe that implicitly links std would supply its own panic handler
    // and conceal which dependency graphs already provide one.
    let mut lib_rs = String::from("#![no_std]\n");
    let mut req_items = Vec::with_capacity(manifest.imports.len());
    for (idx, spec) in manifest.imports.iter().enumerate() {
        let probe_fn = spec.probe_name(idx);
        let owner = spec
            .open_type()
            .map(|ty| format!("_: {ty}"))
            .unwrap_or_default();
        let expr =
            r2i_contract::manifest::rust_item(&spec.path, spec.self_type.as_deref(), &spec.args);
        lib_rs.push_str(&format!(
            "pub fn {probe_fn}({owner}) {{\n    let _r2i_item = {expr};\n}}\n"
        ));
        req_items.push(ProbeItemRequest {
            probe_fn,
            as_name: spec.as_name.clone(),
            public_path: spec.path.clone(),
        });
    }
    std::fs::write(src_dir.join("lib.rs"), &lib_rs).map_err(|e| {
        Refusal::new(
            format!("cannot write probe src/lib.rs: {e}"),
            src_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "check permissions on staging directory",
        )
    })?;

    let req = ProbeRequest {
        probe_crate: probe_crate.to_owned(),
        mode: ExtractMode::ProbeCalls,
        items: req_items,
    };
    let req_path = work_dir.join("extract-request.json");
    let out_path = work_dir.join("extract-report.json");
    std::fs::write(&req_path, request_json(&req)?).map_err(|e| {
        Refusal::new(
            format!("cannot write extract request: {e}"),
            req_path.display().to_string(),
            RefusalReason::BuildFailed,
            "check permissions on staging directory",
        )
    })?;

    let target_dir = work_dir.join("probe-target");
    let output = tc
        .command("build", "")
        .arg("--manifest-path")
        .arg(probe_dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .arg("--offline")
        .arg("--release")
        .arg("--message-format=json")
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
        return Err(parse_rustc_failure_to_refusal(
            &output.stdout,
            &output.stderr,
            manifest,
        ));
    }

    consumer.check_build(&output.stdout)?;
    consumer.check_inputs()?;
    let report_text = std::fs::read_to_string(&out_path).map_err(|e| {
        Refusal::new(
            format!(
                "extractor succeeded but did not produce {}: {e}",
                out_path.display()
            ),
            out_path.display().to_string(),
            RefusalReason::BuildFailed,
            "verify RUSTC_WORKSPACE_WRAPPER executed for the probe crate",
        )
    })?;
    let report: ProbeReport = serde_json::from_str(&report_text).map_err(|e| {
        Refusal::new(
            format!("failed to parse extractor report JSON: {e}"),
            out_path.display().to_string(),
            RefusalReason::BuildFailed,
            "inspect extractor output format compatibility with r2i-contract",
        )
    })?;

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
        std::fs::write(&req_path, request_json(&req)?).map_err(io)?;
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
            return Err(problem(format!(
                "generated adapter `{crate_name}` failed compilation"
            ))
            .with_notes(vec![
                String::from_utf8_lossy(&output.stderr).trim().to_owned(),
            ]));
        }
        self.consumer.check_build(&output.stdout)?;
        let bytes = std::fs::read(&out_path)
            .map_err(|e| problem(format!("no ABI report from `{crate_name}`: {e}")))?;
        let report: WrapperVerifyReport = serde_json::from_slice(&bytes)
            .map_err(|e| problem(format!("invalid ABI report from `{crate_name}`: {e}")))?;
        if report.target_llvm != self.contract.target.llvm_target
            || !RuntimeProfile::matches(
                self.contract.target.runtime.as_ref(),
                &report.cpu,
                &report.features,
            )
            || report.target_data_layout != self.contract.target.data_layout
            || report.rustc_version != self.contract.rustc_version
        {
            return Err(Refusal::new(
                "wrapper compiler or target differs from the selected Rust API",
                &self.contract.module,
                RefusalReason::TargetMismatch,
                "generate all artifacts under the same target profile",
            ));
        }
        Ok(report)
    }
}

fn request_json(req: &ProbeRequest) -> Result<Vec<u8>, Refusal> {
    serde_json::to_vec(req).map_err(|err| {
        Refusal::new(
            format!("cannot encode extractor request: {err}"),
            "extractor request",
            RefusalReason::BuildFailed,
            "check extractor request fields",
        )
    })
}

fn parse_rustc_failure_to_refusal(stdout: &[u8], stderr: &[u8], manifest: &Manifest) -> Refusal {
    let mut first_code: Option<String> = None;
    let mut first_msg: Option<String> = None;
    let mut notes = Vec::new();
    let mut matched_import: Option<String> = None;

    for line in String::from_utf8_lossy(stdout).lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if v.get("reason").and_then(|r| r.as_str()) != Some("compiler-message") {
            continue;
        }
        let Some(msg) = v.get("message") else {
            continue;
        };
        if msg.get("level").and_then(|l| l.as_str()) != Some("error") {
            continue;
        }
        let code = msg
            .get("code")
            .and_then(|c| c.get("code"))
            .and_then(|c| c.as_str())
            .map(str::to_owned);
        let text = msg
            .get("message")
            .and_then(|m| m.as_str())
            .unwrap_or("rustc rejected downstream probe call")
            .to_owned();
        let rendered = msg
            .get("rendered")
            .and_then(|r| r.as_str())
            .unwrap_or("")
            .trim()
            .to_owned();

        if first_msg.is_none() {
            first_code = code;
            first_msg = Some(text);
        }
        if matched_import.is_none() {
            for (idx, spec) in manifest.imports.iter().enumerate() {
                if rendered.contains(&spec.probe_name(idx)) || rendered.contains(&spec.path) {
                    matched_import = Some(format!(
                        "RustImports.toml, import {} ({})",
                        spec.as_name, spec.path
                    ));
                    break;
                }
            }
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
        Some("E0277") => {
            "select concrete type arguments that satisfy all required Rust trait bounds"
        }
        Some("E0603") => {
            "select a publicly exported Rust path; private modules and items are unnameable"
        }
        Some("E0573") | Some("E0782") => {
            "an async handle must name its Rust type via Type::open or a qualified trait constructor"
        }
        Some("E0425") | Some("E0433") => {
            "verify the public Rust path and active Cargo features/target cfg"
        }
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
