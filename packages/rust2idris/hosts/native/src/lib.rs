// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native `idris-llvm` sealed descriptor emitter, LLVM 24 binary bitcode verifier,
//! and frame inspector for generated leaf functions.

use r2i_cargo::AdapterBuild;
use r2i_contract::{
    AbiScalar, ExtractedAbi, FrameObservation, NATIVE_BUFFER_HEADER_BYTES, NativeDescriptor,
    NativeOperand, NativeResult, NativeScalar, ParamContract, Passing, Refusal, RefusalReason,
    ReturnContract, SealedContract, VerifiedOperation, WrapperVerifyReport,
};
use r2i_rust::{
    contract_supports_no_std, generate_native_leaf_crate, generate_native_staticlib_crate,
};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

pub fn build_native_artifacts(
    build: &AdapterBuild<'_>,
    dependencies_toml: &str,
    consumer_lock: &Path,
    staging_dir: &Path,
) -> Result<WrapperVerifyReport, Refusal> {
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

    let no_std = contract_supports_no_std(contract);
    let leaf = generate_native_leaf_crate(contract, dependencies_toml)?;
    std::fs::write(leaf_dir.join("Cargo.toml"), &leaf.cargo_toml).map_err(io_fail)?;
    std::fs::copy(consumer_lock, leaf_dir.join("Cargo.lock")).map_err(io_fail)?;
    std::fs::write(leaf_src.join("lib.rs"), &leaf.lib_rs).map_err(io_fail)?;
    std::fs::write(leaf_src.join("r2i_core.rs"), &leaf.core_rs).map_err(io_fail)?;
    std::fs::write(leaf_src.join("adapter.rs"), &leaf.adapter_rs).map_err(io_fail)?;

    let top = generate_native_staticlib_crate(contract, &leaf.crate_name, no_std)?;
    std::fs::write(static_dir.join("Cargo.toml"), &top.cargo_toml).map_err(io_fail)?;
    std::fs::copy(consumer_lock, static_dir.join("Cargo.lock")).map_err(io_fail)?;
    std::fs::write(static_src.join("lib.rs"), &top.lib_rs).map_err(io_fail)?;

    let rustflags = format!(
        "-Dwarnings -Clinker-plugin-lto -Ctarget-cpu={} -Ccodegen-units=1 -Cpanic=abort",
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
        .arg("--config")
        .arg("profile.release.lto=false")
        .arg("--lib")
        .arg("--offline")
        .arg("--release")
        .arg("--")
        .arg("--emit=llvm-bc")
        .env("RUSTFLAGS", &rustflags);
    let report = build.compile(&mut command, &leaf.crate_name, &leaf_dir, &cargo_target)?;

    let archive_name = format!("lib{}.a", top.lib_stem);
    let built_archive = cargo_target
        .join(&contract.target.rust_triple)
        .join("release")
        .join(&archive_name);
    let staged_archive = native_dir.join(&archive_name);
    std::fs::copy(&built_archive, &staged_archive).map_err(io_fail)?;

    // Extract LLVM bitcode members from the staticlib and verify EVERY binary .bc member
    // with pinned LLVM 24 `opt -passes=verify` (never textual .ll across LLVM 23 -> 24!).
    let llvm_ar = tools.llvm_bin.join("llvm-ar");
    let llvm_opt = tools.llvm_bin.join("opt");
    let llvm_llc = tools.llvm_bin.join("llc");

    // Inspect the archive once, independently of the dependency names.
    let objects = cargo_target.join("objects");
    std::fs::create_dir(&objects).map_err(io_fail)?;
    let archive = std::fs::canonicalize(&staged_archive).map_err(io_fail)?;
    let unpack = Command::new(llvm_ar)
        .arg("x")
        .arg(&archive)
        .current_dir(&objects)
        .output()
        .map_err(io_fail)?;
    if !unpack.status.success() {
        return Err(Refusal::new(
            "cannot extract native archive",
            archive.display().to_string(),
            RefusalReason::BuildFailed,
            String::from_utf8_lossy(&unpack.stderr).into_owned(),
        ));
    }
    let mut stack_facts = BTreeMap::new();
    let leaf_prefix = format!("{}-", leaf.crate_name);
    for file in std::fs::read_dir(&objects).map_err(io_fail)? {
        let file = file.map_err(io_fail)?;
        let path = file.path();
        let bytes = std::fs::read(&path).map_err(io_fail)?;
        let is_bc =
            bytes.starts_with(b"BC\xc0\xde") || bytes.starts_with(&[0xde, 0xc0, 0x17, 0x0b]);
        if !is_bc {
            continue;
        }
        let bc_path = bc_dir.join(file.file_name()).with_extension("bc");
        std::fs::rename(&path, &bc_path).map_err(io_fail)?;
        let bc_name = bc_path.display();
        let verify_out = Command::new(&llvm_opt)
            .arg("-passes=verify")
            .arg("-disable-output")
            .arg(&bc_path)
            .output()
            .map_err(io_fail)?;
        if !verify_out.status.success() {
            return Err(Refusal::new(
                format!("LLVM 24 bitcode verification failed on `{bc_name}`"),
                bc_path.display().to_string(),
                RefusalReason::TargetMismatch,
                "verify binary bitcode auto-upgrade compatibility between pinned rustc and LLVM 24",
            )
            .with_notes(vec![
                String::from_utf8_lossy(&verify_out.stderr)
                    .trim()
                    .to_owned(),
            ]));
        }
        if file.file_name().to_string_lossy().starts_with(&leaf_prefix) {
            inspect_frames(
                &llvm_llc,
                &bc_path,
                &contract.target.llvm_target,
                &contract.target.cpu,
                &mut stack_facts,
            )?;
        }
    }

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
    let descriptors: Vec<NativeDescriptor> = contract
        .operations
        .iter()
        .map(|op| {
            let local_frame = stack_facts.get(&op.symbol_name).copied().ok_or_else(|| {
                Refusal::new(
                    format!("missing or incomplete machine frame for {}", op.as_name),
                    native_dir.display().to_string(),
                    RefusalReason::AbiMismatch,
                    "check the leaf export and pinned LLVM target",
                )
            })?;
            let abi = wrappers.get(&op.symbol_name).ok_or_else(|| {
                Refusal::new(
                    "missing native wrapper ABI",
                    &op.as_name,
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
    std::fs::remove_dir_all(cargo_target).map_err(io_fail)?;
    Ok(report)
}

// Only the top-level frameInfo mapping belongs to this machine function.
// An opcode search cannot prove that all call targets are known.
fn frame_observation(document: &str) -> Option<(&str, FrameObservation)> {
    let name = document
        .lines()
        .next()?
        .strip_prefix("name:")?
        .trim()
        .trim_matches('\'');
    let (_, frame) = document.split_once("\nframeInfo:\n")?;
    let fields = frame.lines().map_while(|line| line.strip_prefix("  "));
    let field = |key: &str| {
        fields
            .clone()
            .find_map(|l| l.strip_prefix(key).map(str::trim))
    };
    Some((
        name,
        FrameObservation {
            fixed_bytes: field("stackSize:")?.parse().ok()?,
            has_calls: field("hasCalls:")?.parse().ok()?,
            has_tail_call: field("hasTailCall:")?.parse().ok()?,
            has_opaque_sp_adjustment: field("hasOpaqueSPAdjustment:")?.parse().ok()?,
        },
    ))
}

fn inspect_frames(
    llvm_llc: &Path,
    bc_path: &Path,
    llvm_target: &str,
    cpu: &str,
    facts: &mut BTreeMap<String, FrameObservation>,
) -> Result<(), Refusal> {
    let out = Command::new(llvm_llc)
        .arg("-O3")
        .arg(format!("-mtriple={llvm_target}"))
        .arg(format!("-mcpu={cpu}"))
        .arg("-stop-after=prolog-epilog")
        .arg(bc_path)
        .args(["-o", "-"])
        .output()
        .map_err(io_fail)?;
    if !out.status.success() {
        return Err(Refusal::new(
            "cannot inspect machine frames",
            bc_path.display().to_string(),
            RefusalReason::BuildFailed,
            String::from_utf8_lossy(&out.stderr).into_owned(),
        ));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    for (name, frame) in text.split("\n---\n").filter_map(frame_observation) {
        if facts.insert(name.to_owned(), frame).is_some() {
            return Err(Refusal::new(
                format!("duplicate machine function {name}"),
                bc_path.display().to_string(),
                RefusalReason::AbiMismatch,
                "emit each wrapper in exactly one codegen unit",
            ));
        }
    }
    Ok(())
}

fn build_descriptor(
    contract: &SealedContract,
    op: &VerifiedOperation,
    local_frame: FrameObservation,
    abi: &ExtractedAbi,
) -> Result<NativeDescriptor, Refusal> {
    let needs_owner = || {
        Refusal::new(
            "native result or operand requires a registered owner and drop function",
            &op.as_name,
            RefusalReason::AbiMismatch,
            "use the Chez host for this import until native ownership transfer is available",
        )
    };
    let mismatch = || {
        Refusal::new(
            "leaf ABI does not match the native transport",
            &op.as_name,
            RefusalReason::AbiMismatch,
            "check the fixed C calling convention, argument and result passing modes",
        )
    };
    if !abi.fixed_c || abi.can_unwind || abi.fixed_count != abi.args.len() {
        return Err(mismatch());
    }
    let mut args = abi.args.iter();
    let mut operands = Vec::new();
    for param in &op.params {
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
            ParamContract::OpaqueHandle { .. } | ParamContract::OwnedCopyMutSlice { .. } => {
                return Err(needs_owner());
            }
        }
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
        contract_sha256: contract.contract_sha256.clone(),
        op_hash: op.op_hash.clone(),
        symbol_name: op.symbol_name.clone(),
        idris_name: op.as_name.clone(),
        operands,
        result,
        effects: op.effects,
        mem_access: op.mem_access,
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
