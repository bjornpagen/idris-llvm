// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native `idris-llvm` sealed descriptor emitter, LLVM 24 binary bitcode verifier,
//! and frame inspector for generated leaf functions.

use r2i_cargo::AdapterBuild;
use r2i_contract::native::{Entry, Leaf, imports};
use r2i_contract::{
    AbiScalar, EffectProfile, ExtractedAbi, FrameObservation, MemAccess,
    NATIVE_BUFFER_HEADER_BYTES, NativeDescriptor, NativeOperand, NativeResult, NativeScalar,
    ParamContract, Passing, Refusal, RefusalReason, ReturnContract, SealedContract,
    WrapperVerifyReport,
};
use r2i_rust::{generate_native_leaf_crate, generate_native_staticlib_crate};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
mod frames;

pub struct Provider {
    pub report: WrapperVerifyReport,
    pub descriptors: Vec<NativeDescriptor>,
    pub archive: PathBuf,
}

pub fn build_native_artifacts(
    build: &AdapterBuild<'_>,
    dependencies_toml: &str,
    consumer_lock: &Path,
    staging_dir: &Path,
) -> Result<Provider, Refusal> {
    let contract = build.contract;
    let tools = build.tools;
    let native_dir = staging_dir.join("native");
    let leaf_dir = native_dir.join("leaf");
    let leaf_src = leaf_dir.join("src");
    let static_dir = native_dir.join("staticlib");
    let static_src = static_dir.join("src");
    let bc_dir = native_dir.join("bitcode");
    let cargo_target = native_dir.join("cargo-target");

    for d in [&leaf_src, &static_src, &bc_dir] {
        std::fs::create_dir_all(d).map_err(io_fail)?;
    }

    let leaf = generate_native_leaf_crate(contract, dependencies_toml)?;
    std::fs::write(leaf_dir.join("Cargo.toml"), &leaf.cargo_toml).map_err(io_fail)?;
    std::fs::copy(consumer_lock, leaf_dir.join("Cargo.lock")).map_err(io_fail)?;
    std::fs::write(leaf_src.join("lib.rs"), &leaf.lib_rs).map_err(io_fail)?;
    std::fs::write(leaf_src.join("r2i_core.rs"), &leaf.core_rs).map_err(io_fail)?;
    std::fs::write(leaf_src.join("adapter.rs"), &leaf.adapter_rs).map_err(io_fail)?;

    let top = generate_native_staticlib_crate(contract, &leaf.crate_name)?;
    std::fs::write(static_dir.join("Cargo.toml"), &top.cargo_toml).map_err(io_fail)?;
    std::fs::copy(consumer_lock, static_dir.join("Cargo.lock")).map_err(io_fail)?;
    std::fs::write(static_src.join("lib.rs"), &top.lib_rs).map_err(io_fail)?;

    let rustflags = format!(
        "-Dwarnings -Cembed-bitcode=yes -Ctarget-cpu={} -Ccodegen-units=1 -Cpanic=abort",
        contract.target.cpu
    );
    let mut command = Command::new(&tools.cargo);
    // Cargo also builds executable build scripts and procedural macros.
    // An explicit target confines bitcode and abort semantics to the library.
    command
        .arg("rustc")
        .arg("--target")
        .arg(&contract.target.rust_triple)
        .arg("--manifest-path")
        .arg(static_dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&cargo_target)
        .arg("-Zbuild-std=core")
        .arg("-Zbuild-std-features=")
        .arg("--lib")
        .arg("--offline")
        .arg("--release")
        .arg("--")
        .arg("-Clto=fat")
        .arg("-Clinker-plugin-lto")
        .arg("-Zllvm-module-flag=ThinLTO:u32:1:override")
        .env("RUSTFLAGS", &rustflags);
    let report = build.compile(&mut command, &leaf.crate_name, &leaf_dir, &cargo_target)?;

    let archive_name = format!("lib{}.a", top.lib_stem);
    let built_archive = cargo_target
        .join(&contract.target.rust_triple)
        .join("release")
        .join(&archive_name);
    let staged_archive = native_dir.join(&archive_name);
    let bc_path = bc_dir.join(format!("{}.bc", top.lib_stem));
    compose(
        &tools.llvm_bin,
        &built_archive,
        &staged_archive,
        &bc_path,
        &top.lib_stem,
    )?;
    let leaves: Vec<_> = std::iter::once(Leaf::digest(contract))
        .chain(contract.operations.iter().flat_map(Leaf::operation))
        .collect();
    let (mut stack_facts, reactor) = frames::inspect(
        &tools.llvm_bin,
        &bc_path,
        &cargo_target,
        &contract.target,
        &leaves,
    )?;

    let mut wrappers = BTreeMap::new();
    for entry in &report.wrappers {
        if wrappers.insert(&entry.symbol_name, &entry.abi).is_some() {
            return Err(Refusal::new(
                "ambiguous native wrapper ABI",
                &entry.symbol_name,
                RefusalReason::AbiMismatch,
                "each wrapper must have a unique export",
            ));
        }
    }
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
            let abi = wrappers.get(&op.symbol).ok_or_else(|| {
                Refusal::new(
                    "missing native wrapper ABI",
                    &op.idris,
                    RefusalReason::AbiMismatch,
                    "check the leaf export",
                )
            })?;
            build_descriptor(contract, op, local_frame, abi)
        })
        .collect::<Result<_, Refusal>>()?;

    let descriptors_json = serde_json::to_string_pretty(&descriptors).map_err(|e| {
        Refusal::new(
            format!("cannot serialize native descriptors: {e}"),
            "hosts/native",
            RefusalReason::BuildFailed,
            "inspect NativeDescriptor fields",
        )
    })?;
    std::fs::write(native_dir.join("native-descriptors.json"), descriptors_json)
        .map_err(io_fail)?;
    std::fs::write(
        native_dir.join("imports.r2i"),
        imports(contract, &archive_name, &descriptors, reactor, &stack_facts),
    )
    .map_err(io_fail)?;
    r2i_idris::generate_runtime_package(
        contract,
        &descriptors,
        r2i_contract::HostKind::NativeIdrisLlvm,
    )
    .write_to(&native_dir)
    .map_err(io_fail)?;
    std::fs::remove_dir_all(cargo_target).map_err(io_fail)?;
    Ok(Provider {
        report,
        descriptors,
        archive: staged_archive,
    })
}

// Rust's staticlib also contains compiler-builtins, which conflict with
// compiler-rt's CPU initialization. Publish only the composed bitcode unit.
fn compose(
    llvm: &Path,
    input: &Path,
    archive: &Path,
    bc: &Path,
    stem: &str,
) -> Result<(), Refusal> {
    let fail = |why| {
        Refusal::new(
            "cannot isolate the native Rust import unit",
            input.display().to_string(),
            RefusalReason::BuildFailed,
            why,
        )
    };
    let call = |cmd: &mut Command| {
        let out = cmd.output().map_err(io_fail)?;
        if out.status.success() {
            Ok(out.stdout)
        } else {
            Err(fail(String::from_utf8_lossy(&out.stderr).into_owned()))
        }
    };
    let ar = llvm.join("llvm-ar");
    let list = call(Command::new(&ar).arg("t").arg(input))?;
    let list = String::from_utf8_lossy(&list);
    let prefix = format!("{stem}-");
    let mut members = list
        .lines()
        .filter(|s| s.starts_with(&prefix) && s.ends_with(".o"));
    let (Some(root), None) = (members.next(), members.next()) else {
        return Err(fail("expected one staticlib codegen unit".to_owned()));
    };
    let unit = input.with_extension("bc");
    std::fs::write(
        &unit,
        call(Command::new(&ar).arg("p").arg(input).arg(root))?,
    )
    .map_err(io_fail)?;

    // After Rust LTO, panicking core operations reach a private forwarding
    // chain. Inline the pinned Rust shims so every failure reaches the same
    // runtime handler and no import owns a panic implementation.
    let names = call(
        Command::new(llvm.join("llvm-nm"))
            .args(["-j", "--defined-only"])
            .arg(&unit),
    )?;
    let mut opt = Command::new(llvm.join("opt"));
    opt.args([
        "--module-summary",
        "-passes=forceattrs,forceattrs,always-inline,globaldce,verify",
    ]);
    for name in String::from_utf8_lossy(&names).lines() {
        let name = name
            .strip_prefix("__R")
            .map(|s| format!("_R{s}"))
            .unwrap_or_else(|| name.into());
        if name.ends_with("___rustc17rust_begin_unwind")
            || name.ends_with("_4core9panicking9panic_fmt")
            || name.ends_with("_4core9panicking11panic_const28panic_const_async_fn_resumed")
        {
            opt.arg(format!("--force-remove-attribute={name}:noinline"))
                .arg(format!("--force-attribute={name}:alwaysinline"));
        }
    }
    call(opt.arg(unit).arg("-o").arg(bc))?;
    call(Command::new(ar).arg("rcsD").arg(archive).arg(bc))?;
    Ok(())
}

fn build_descriptor(
    contract: &SealedContract,
    op: Leaf<'_>,
    local_frame: FrameObservation,
    abi: &ExtractedAbi,
) -> Result<NativeDescriptor, Refusal> {
    let needs_owner = || {
        Refusal::new(
            "native result or operand requires a registered owner and drop function",
            &op.idris,
            RefusalReason::AbiMismatch,
            "use the Chez host for this import until native ownership transfer is available",
        )
    };
    let mismatch = || {
        Refusal::new(
            "leaf ABI does not match the native transport",
            &op.idris,
            RefusalReason::AbiMismatch,
            "check the fixed C calling convention, argument and result passing modes",
        )
    };
    if !abi.fixed_c || abi.can_unwind || abi.fixed_count != abi.args.len() {
        return Err(mismatch());
    }
    let mut args = abi.args.iter();
    let mut operands = Vec::new();
    for param in op.params {
        match param {
            ParamContract::Scalar { ty, .. } => {
                let pass = args.next().and_then(|a| a.native_scalar(ty.transport()));
                operands.push(NativeOperand::Copy(pass.ok_or_else(mismatch)?));
            }
            ParamContract::SharedByteSlice { .. } | ParamContract::SharedStr { .. } => {
                if !args
                    .next()
                    .is_some_and(|a| a.passing == Passing::ConstBytes && a.size_bytes == 8)
                    || args.next().and_then(|a| a.native_scalar(AbiScalar::I64))
                        != Some(NativeScalar::Plain(AbiScalar::I64))
                {
                    return Err(mismatch());
                }
                operands.push(NativeOperand::BorrowedSlice);
            }
            ParamContract::OpaqueHandle { .. } if op.entry == Entry::Start => {
                let pass = args.next().and_then(|a| a.native_scalar(AbiScalar::U64));
                operands.push(NativeOperand::Copy(pass.ok_or_else(mismatch)?));
            }
            ParamContract::OpaqueHandle { .. } | ParamContract::OwnedCopyMutSlice { .. } => {
                return Err(needs_owner());
            }
        }
    }
    if op.entry.writes_receipt() {
        if !args
            .next()
            .is_some_and(|a| a.passing == Passing::MutBytes && a.size_bytes == 8)
            || args.next().and_then(|a| a.native_scalar(AbiScalar::I64))
                != Some(NativeScalar::Plain(AbiScalar::I64))
        {
            return Err(mismatch());
        }
        operands.push(NativeOperand::Receipt);
    }
    if args.next().is_some() {
        return Err(mismatch());
    }
    let scalar = |ty| {
        abi.ret
            .native_scalar(ty)
            .map(NativeResult::Scalar)
            .ok_or_else(mismatch)
    };
    let result = match op.returns {
        ReturnContract::Unit if abi.ret.passing == Passing::Unit => NativeResult::Unit,
        ReturnContract::Unit => return Err(mismatch()),
        ReturnContract::Scalar(ty) => scalar(ty.transport())?,
        ReturnContract::OptionScalar(_)
        | ReturnContract::OptionIndex { .. }
        | ReturnContract::OptionPrefix { .. } => scalar(AbiScalar::I64)?,
        _ => return Err(needs_owner()),
    };
    Ok(NativeDescriptor {
        entry: op.entry,
        contract_sha256: contract.contract_sha256.clone(),
        op_hash: op.op_hash.to_owned(),
        symbol_name: op.symbol,
        idris_name: op.idris,
        operands,
        result,
        effects: EffectProfile::CONSERVATIVE_ALL,
        mem_access: MemAccess::MemWrite,
        can_hash_cons: false,
        captures_pointers: true,
        buffer_header_bytes: NATIVE_BUFFER_HEADER_BYTES,
        target_llvm: contract.target.llvm_target.clone(),
        target_data_layout: contract.target.data_layout.clone(),
        local_frame,
    })
}

fn io_fail(e: std::io::Error) -> Refusal {
    Refusal::new(
        format!("filesystem error during native artifact generation: {e}"),
        "hosts/native",
        RefusalReason::BuildFailed,
        "check staging permissions and LLVM tool paths",
    )
}
