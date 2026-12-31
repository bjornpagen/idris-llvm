// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native `idris-llvm` sealed descriptor emitter, LLVM 24 binary bitcode verifier,
//! and frame inspector for generated leaf functions.

use r2i_cargo::{AdapterBuild, run_checked};
use r2i_contract::native::{Entry, PackageKind, R2iPackage, decode_imports, encode_imports, imports};
use r2i_contract::runtime_catalog::build_runtime_r2i;
use r2i_contract::{
    DirectImportSpec, Effects, FrameObservation, HostKind, MemEffect, NativeDescriptor, Refusal,
    RefusalReason, WrapperVerifyReport, sha256_bytes, target_matches,
};
use r2i_rust::{generate_adapter, generate_native_staticlib_crate};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
mod frames;

/// Query defined exported symbols in a bitcode/object/archive unit via `llvm-nm` if available.
pub fn query_defined_symbols(llvm_bin: &Path, artifact: &Path) -> Result<BTreeSet<String>, Refusal> {
    let nm = llvm_bin.join("llvm-nm");
    let out = run_checked(
        Command::new(&nm)
            .args(["--defined-only", "--extern-only", "-j"])
            .arg(artifact),
        RefusalReason::AbiMismatch,
        "failed to inspect defined symbols in artifact",
        &artifact.display().to_string(),
        "verify LLVM_BIN contains llvm-nm and the artifact is a valid .a/.o/.bc unit",
    )?;
    let mut syms = BTreeSet::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let name = line.trim();
        if name.is_empty() {
            continue;
        }
        // Mach-O prefixes C symbols with a single leading underscore.
        let clean = name.strip_prefix('_').unwrap_or(name);
        syms.insert(name.to_owned());
        syms.insert(clean.to_owned());
    }
    Ok(syms)
}

/// Generate a sealed `idris_rt.r2i` (`R2I\x06`, `PackageKind::SealedRuntime`)
/// alongside `idris_rt.thin.o` for either native targets or `wasm64-unknown-unknown`.
/// When `extra_archives` are supplied (e.g. `libidris_rt.a` containing shard/entry
/// objects), their defined symbols are unioned with `thin_obj` before filtering.
pub fn seal_runtime_r2i(
    target: &str,
    thin_obj: &Path,
    extra_archives: &[PathBuf],
    out_path: &Path,
    llvm_bin: Option<&Path>,
    module: &str,
) -> Result<(), Refusal> {
    let io_fail = RefusalReason::BuildFailed.io("seal-runtime", "check thin object and output paths");
    let bytes = std::fs::read(thin_obj).map_err(&io_fail)?;
    let artifact_name = thin_obj
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| {
            Refusal::new(
                "thin object path has no UTF-8 basename",
                thin_obj.display().to_string(),
                RefusalReason::InvalidManifest,
                "pass a file such as `idris_rt.thin.o`",
            )
        })?;
    let defined = if let Some(bin) = llvm_bin {
        let mut syms = query_defined_symbols(bin, thin_obj)?;
        for extra in extra_archives {
            syms.extend(query_defined_symbols(bin, extra)?);
        }
        Some(syms)
    } else {
        None
    };
    let r2i = build_runtime_r2i(
        target,
        artifact_name,
        &bytes,
        defined.as_ref(),
        &BTreeMap::new(),
        module,
    )?;
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent).map_err(&io_fail)?;
    }
    std::fs::write(out_path, r2i).map_err(&io_fail)?;
    Ok(())
}

/// Seal direct file/crate imports (`R2I\x06`, `PackageKind::DirectImport`) against a
/// concrete `.bc`, `.o`, or `lib*.a` artifact.
pub fn seal_direct_r2i(
    target: &str,
    module: &str,
    artifact_path: &Path,
    specs: &[DirectImportSpec],
    out_path: &Path,
    llvm_bin: Option<&Path>,
) -> Result<(), Refusal> {
    if !target_matches(target) {
        return RefusalReason::TargetMismatch.err(
            format!("unsupported target `{target}` for direct import"),
            artifact_path.display().to_string(),
            "use a supported native target triple or `wasm64-unknown-unknown`",
        );
    }
    let io_fail = RefusalReason::BuildFailed.io("seal-direct", "check artifact and output paths");
    let bytes = std::fs::read(artifact_path).map_err(&io_fail)?;
    let artifact_name = artifact_path
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| {
            Refusal::new(
                "direct artifact path has no UTF-8 basename",
                artifact_path.display().to_string(),
                RefusalReason::InvalidManifest,
                "pass a basename matching `lib*.a`, `*.thin.o`, `*.bc`, or `*.o`",
            )
        })?;
    let defined = llvm_bin
        .map(|bin| query_defined_symbols(bin, artifact_path))
        .transpose()?;
    let default_frame = FrameObservation {
        fixed_bytes: 0,
        has_calls: false,
        has_tail_call: false,
        has_opaque_sp_adjustment: false,
    };
    let mut operations = Vec::with_capacity(specs.len());
    for spec in specs {
        if let Some(ref defs) = defined
            && !defs.contains(&spec.symbol)
        {
            return RefusalReason::AbiMismatch.err(
                format!("direct import symbol `{}` is not defined in `{artifact_name}`", spec.symbol),
                artifact_path.display().to_string(),
                "verify the exported symbol name and target artifact",
            );
        }
        operations.push(NativeDescriptor {
            entry: Entry::Direct,
            symbol_name: spec.symbol.clone(),
            idris_name: spec.as_name.clone(),
            operands: spec.operands.clone(),
            result: spec.result,
            effects: spec.effects,
            mem_effect: spec.mem_effect,
            allocates: spec.allocates,
            local_frame: default_frame,
        });
    }
    let pkg = R2iPackage {
        kind: PackageKind::DirectImport,
        target: target.to_owned(),
        digest: sha256_bytes(&bytes),
        artifact: artifact_name.to_owned(),
        module: module.to_owned(),
        operations,
        reactor: false,
        helpers: BTreeMap::new(),
    };
    let encoded = encode_imports(&pkg);
    decode_imports(&encoded)?;
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent).map_err(&io_fail)?;
    }
    std::fs::write(out_path, encoded).map_err(&io_fail)?;
    Ok(())
}

pub struct Provider {
    pub report: WrapperVerifyReport,
    pub descriptors: Vec<NativeDescriptor>,
    pub archive: PathBuf,
}

pub fn build_native_artifacts(
    build: &AdapterBuild<'_>,
    staging_dir: &Path,
) -> Result<Provider, Refusal> {
    let contract = build.contract;
    let tools = build.tools;
    let native_dir = staging_dir.join("native");
    let leaf_dir = native_dir.join("leaf");
    let static_dir = native_dir.join("staticlib");
    let bc_dir = native_dir.join("bitcode");
    let cargo_target = native_dir.join("cargo-target");

    let io_fail = RefusalReason::BuildFailed.io("hosts/native", "check staging permissions and LLVM tool paths");
    std::fs::create_dir_all(&bc_dir).map_err(&io_fail)?;
    let leaf = generate_adapter(build, HostKind::NativeIdrisLlvm, &leaf_dir)?;
    let top = generate_native_staticlib_crate(build, &leaf, &static_dir)?;

    let mut command = tools.command(
        "rustc",
        "-Dwarnings -Cembed-bitcode=yes -Ccodegen-units=1 -Cpanic=abort",
    );
    command
        .arg("--manifest-path")
        .arg(static_dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&cargo_target)
        .args([
            "-Zbuild-std=core",
            "-Zbuild-std-features=",
            "--lib",
            "--offline",
            "--message-format=json-render-diagnostics",
            "--release",
            "--",
            "-Clto=fat",
            "-Clinker-plugin-lto",
            "-Zllvm-module-flag=ThinLTO:u32:1:override",
        ]);
    let report = build.compile(&mut command, &leaf, &leaf_dir, &cargo_target)?;

    let archive_name = format!("lib{}.a", top);
    let built_archive =
        cargo_target.join(&contract.target.rust_triple).join("release").join(&archive_name);
    let staged_archive = native_dir.join(&archive_name);
    let bc_path = bc_dir.join(format!("{}.bc", top));
    let helpers = compose(&tools.llvm_bin, &built_archive, &staged_archive, &bc_path, &top)?;
    let leaves: Vec<_> = contract.leaves().collect();
    let (mut stack_facts, reactor) =
        frames::inspect(&tools.llvm_bin, &bc_path, &cargo_target, &contract.target, &leaves, &helpers)?;

    let mut wrappers = report.exports()?;
    let descriptors: Vec<NativeDescriptor> = leaves
        .into_iter()
        .map(|op| {
            let local_frame = stack_facts.remove(&op.symbol).ok_or_else(|| {
                Refusal::new(
                    format!("missing or incomplete machine frame for {}", op.idris),
                    native_dir.display().to_string(),
                    RefusalReason::AbiMismatch,
                    "check the leaf export and pinned LLVM target",
                )
            })?;
            let (operands, result) = wrappers.native(&op)?;
            let (effects, mem_effect, allocates) = match op.entry {
                Entry::Digest => (Effects::PURE, MemEffect::None, false),
                Entry::Start => (Effects::IO_WAIT, MemEffect::Write, true),
                Entry::Poll | Entry::Wait | Entry::Request | Entry::Cancel | Entry::Close => {
                    (Effects::IO_WAIT, MemEffect::Write, false)
                }
                Entry::Direct | Entry::DirectPure => (Effects::ALL, MemEffect::Write, false),
            };
            Ok(NativeDescriptor {
                entry: op.entry,
                symbol_name: op.symbol,
                idris_name: op.idris,
                operands,
                result,
                effects,
                mem_effect,
                allocates,
                local_frame,
            })
        })
        .collect::<Result<_, Refusal>>()?;
    wrappers.finish()?;

    let descriptors_json = serde_json::to_string_pretty(&descriptors).map_err(|e| {
        Refusal::new(
            format!("cannot serialize native descriptors: {e}"),
            "hosts/native",
            RefusalReason::BuildFailed,
            "inspect NativeDescriptor fields",
        )
    })?;
    std::fs::write(native_dir.join("native-descriptors.json"), descriptors_json)
        .map_err(&io_fail)?;
    let r2i_bytes = imports(contract, &archive_name, &descriptors, reactor, &stack_facts);
    decode_imports(&r2i_bytes)?;
    std::fs::write(native_dir.join("imports.r2i"), r2i_bytes)
        .map_err(&io_fail)?;
    r2i_idris::generate_runtime_package(
        contract,
        &descriptors,
        r2i_contract::HostKind::NativeIdrisLlvm,
    )
    .write_to(&native_dir)
    .map_err(&io_fail)?;
    std::fs::remove_dir_all(cargo_target).map_err(&io_fail)?;
    Ok(Provider { report, descriptors, archive: staged_archive })
}

// Rust's staticlib also contains compiler-builtins, which conflict with
// compiler-rt's CPU initialization. Publish only the composed bitcode unit.
fn compose(
    llvm: &Path,
    input: &Path,
    archive: &Path,
    bc: &Path,
    stem: &str,
) -> Result<Vec<String>, Refusal> {
    let io_fail = RefusalReason::BuildFailed.io("hosts/native", "check staging permissions and LLVM tool paths");
    let call = |cmd: &mut Command| -> Result<Vec<u8>, Refusal> {
        Ok(run_checked(
            cmd,
            RefusalReason::BuildFailed,
            "cannot isolate the native Rust import unit",
            &input.display().to_string(),
            "check LLVM bitcode tools and staticlib output",
        )?
        .stdout)
    };
    let ar = llvm.join("llvm-ar");
    let list = call(Command::new(&ar).arg("t").arg(input))?;
    let list = String::from_utf8_lossy(&list);
    let prefix = format!("{stem}-");
    let mut members = list.lines().filter(|s| s.starts_with(&prefix) && s.ends_with(".o"));
    let (Some(root), None) = (members.next(), members.next()) else {
        return RefusalReason::BuildFailed.err(
            "cannot isolate the native Rust import unit",
            &input.display().to_string(),
            "expected one staticlib codegen unit",
        );
    };
    let unit = input.with_extension("bc");
    std::fs::write(&unit, call(Command::new(&ar).arg("p").arg(input).arg(root))?)
        .map_err(&io_fail)?;

    // After Rust LTO, panicking core operations reach a private forwarding
    // chain. Inline the pinned Rust shims so every failure reaches the same
    // runtime handler and no import owns a panic implementation.
    let names = call(Command::new(llvm.join("llvm-nm")).args(["-j", "--defined-only"]).arg(&unit))?;
    let mut opt = Command::new(llvm.join("opt"));
    opt.args(["-S", "-passes=forceattrs,forceattrs,always-inline,globaldce,verify"]);
    for name in String::from_utf8_lossy(&names).lines() {
        let name =
            name.strip_prefix("__R").map(|s| format!("_R{s}")).unwrap_or_else(|| name.into());
        if name.ends_with("___rustc17rust_begin_unwind")
            || name.ends_with("_4core9panicking9panic_fmt")
            || name.ends_with("_4core9panicking11panic_const28panic_const_async_fn_resumed")
        {
            opt.arg(format!("--force-remove-attribute={name}:noinline"))
                .arg(format!("--force-attribute={name}:alwaysinline"));
        }
    }
    let text = call(opt.arg(&unit).args(["-o", "-"]))?;

    // ThinLTO renames a local function when it copies a caller of it into
    // another module. A hidden one keeps the name its frame is recorded under.
    let mut helpers = Vec::new();
    let mut module = String::new();
    for line in String::from_utf8_lossy(&text).lines() {
        if let Some(rest) = line.strip_prefix("define internal ") {
            let name = rest.split_once('@').and_then(|(_, s)| s.split_once('('));
            helpers.extend(name.map(|(s, _)| s.to_owned()));
            module.push_str("define hidden ");
            module.push_str(rest);
        } else {
            module.push_str(line);
        }
        module.push('\n');
    }
    std::fs::write(&unit, module).map_err(&io_fail)?;
    call(Command::new(llvm.join("opt")).args(["--module-summary", "-passes=verify"]).arg(&unit).arg("-o").arg(bc))?;
    call(Command::new(ar).arg("rcsD").arg(archive).arg(bc))?;
    Ok(helpers)
}
