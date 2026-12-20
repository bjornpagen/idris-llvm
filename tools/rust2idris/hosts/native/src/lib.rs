// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native `idris-llvm` sealed descriptor emitter, LLVM 24 binary bitcode verifier,
//! stack-frame & indirect-call inspector, and minimal Codex integration proposal.

use r2i_contract::{
    NATIVE_BUFFER_HEADER_BYTES, NativeDescriptor, ParamContract, Refusal, RefusalReason,
    ReturnContract, ScalarTy, SealedContract, VerifiedOperation, sha256_bytes,
};
use r2i_rust::{
    contract_supports_no_std, generate_native_leaf_crate, generate_native_staticlib_crate,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug, Clone)]
pub struct NativeHostTools {
    pub cargo: PathBuf,
    pub rustc: PathBuf,
    pub rust_sysroot: PathBuf,
    pub llvm_bin: PathBuf,
}

#[derive(Debug, Clone)]
pub struct NativeBuildResult {
    pub staticlib_path: PathBuf,
    pub bitcode_members: Vec<PathBuf>,
    pub descriptors: Vec<NativeDescriptor>,
    pub descriptors_json: String,
    pub descriptors_idr: String,
    pub codex_proposal_md: String,
    pub generated_files: BTreeMap<String, String>,
}

pub fn build_native_artifacts(
    contract: &SealedContract,
    dep_entries: &BTreeMap<String, toml::Value>,
    consumer_dir: &Path,
    consumer_lock: &Path,
    staging_dir: &Path,
    tools: &NativeHostTools,
) -> Result<NativeBuildResult, Refusal> {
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
    let leaf = generate_native_leaf_crate(contract, dep_entries, consumer_dir)?;
    std::fs::write(leaf_dir.join("Cargo.toml"), &leaf.cargo_toml).map_err(io_fail)?;
    std::fs::write(leaf_src.join("lib.rs"), &leaf.lib_rs).map_err(io_fail)?;
    std::fs::write(leaf_src.join("r2i_core.rs"), &leaf.core_rs).map_err(io_fail)?;
    std::fs::write(leaf_src.join("adapter.rs"), &leaf.adapter_rs).map_err(io_fail)?;

    let top = generate_native_staticlib_crate(contract, &leaf.crate_name, &leaf_dir, no_std)?;
    std::fs::write(static_dir.join("Cargo.toml"), &top.cargo_toml).map_err(io_fail)?;
    std::fs::copy(consumer_lock, static_dir.join("Cargo.lock")).map_err(io_fail)?;
    std::fs::write(static_src.join("lib.rs"), &top.lib_rs).map_err(io_fail)?;

    let rustflags = format!(
        "-Clinker-plugin-lto -Ctarget-cpu={} -Ccodegen-units=1 -Cpanic=abort",
        contract.target.cpu
    );
    let build_out = Command::new(&tools.cargo)
        .arg("rustc")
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
        .arg("-Dwarnings")
        .arg("--emit=llvm-bc")
        .env("RUSTC", &tools.rustc)
        .env("RUST_SYSROOT", &tools.rust_sysroot)
        .env("RUSTFLAGS", &rustflags)
        .output()
        .map_err(|e| {
            Refusal::new(
                format!("failed to invoke cargo rustc for native staticlib: {e}"),
                static_dir.display().to_string(),
                RefusalReason::BuildFailed,
                "verify pinned cargo and rustc are available",
            )
        })?;
    if !build_out.status.success() {
        return Err(Refusal::new(
            format!("native staticlib `{}` failed compilation", top.crate_name),
            static_dir.display().to_string(),
            RefusalReason::BuildFailed,
            "inspect rustc stderr notes",
        )
        .with_notes(vec![
            String::from_utf8_lossy(&build_out.stderr).trim().to_owned(),
        ]));
    }

    let archive_name = format!("lib{}.a", top.lib_stem);
    let built_archive = cargo_target.join("release").join(&archive_name);
    let staged_archive = native_dir.join(&archive_name);
    std::fs::copy(&built_archive, &staged_archive).map_err(io_fail)?;

    // Extract LLVM bitcode members from the staticlib and verify EVERY binary .bc member
    // with pinned LLVM 24 `opt -passes=verify` (never textual .ll across LLVM 23 -> 24!).
    let llvm_ar = tools.llvm_bin.join("llvm-ar");
    let llvm_opt = tools.llvm_bin.join("opt");
    let llvm_llc = tools.llvm_bin.join("llc");

    let list_out = Command::new(&llvm_ar)
        .arg("t")
        .arg(&staged_archive)
        .output()
        .map_err(io_fail)?;
    if !list_out.status.success() {
        return Err(Refusal::new(
            "llvm-ar failed to list staticlib members",
            staged_archive.display().to_string(),
            RefusalReason::BuildFailed,
            "verify pinned llvm-ar exists",
        ));
    }

    let mut bitcode_members = Vec::new();
    let mut verified_bc_for_leaf: Option<PathBuf> = None;
    for member in String::from_utf8_lossy(&list_out.stdout).lines() {
        let member = member.trim();
        if member.is_empty() || !member.ends_with(".o") {
            continue;
        }
        // Only inspect our generated leaf/top/dependency crate members (skip compiler_builtins native objects).
        let is_ours = member.contains(&leaf.crate_name)
            || member.contains(&top.crate_name)
            || member.contains("memchr")
            || member.contains("import_graph");
        if !is_ours {
            continue;
        }
        let extract_out = Command::new(&llvm_ar)
            .arg("p")
            .arg(&staged_archive)
            .arg(member)
            .output()
            .map_err(io_fail)?;
        if !extract_out.status.success() {
            continue;
        }
        // LLVM bitcode starts with 'BC\xc0\xde' or Mach-O/wrapper magic 0x0b17c0de.
        let bytes = &extract_out.stdout;
        let is_bc = bytes.starts_with(b"BC\xc0\xde")
            || bytes.starts_with(&[0xde, 0xc0, 0x17, 0x0b]);
        if !is_bc {
            continue;
        }
        let bc_name = member.replace('/', "_").replace(".o", ".bc");
        let bc_path = bc_dir.join(&bc_name);
        std::fs::write(&bc_path, bytes).map_err(io_fail)?;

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
                String::from_utf8_lossy(&verify_out.stderr).trim().to_owned(),
            ]));
        }
        if member.contains(&leaf.crate_name) {
            verified_bc_for_leaf = Some(bc_path.clone());
        }
        bitcode_members.push(bc_path);
    }

    // Collect machine-level stack frame sizes (`prolog-epilog`) and indirect-call detection.
    let stack_facts = if let Some(ref leaf_bc) = verified_bc_for_leaf {
        inspect_stack_and_calls(&llvm_llc, leaf_bc, &contract.target.llvm_target, &contract.target.cpu)
    } else {
        BTreeMap::new()
    };

    let descriptors: Vec<NativeDescriptor> = contract
        .operations
        .iter()
        .map(|op| {
            let (stack_bytes, has_indirect) = stack_facts
                .get(&op.symbol_name)
                .copied()
                .unwrap_or((None, None));
            build_descriptor(contract, op, stack_bytes, has_indirect)
        })
        .collect();

    let descriptors_json = serde_json::to_string_pretty(&descriptors).map_err(|e| {
        Refusal::new(
            format!("cannot serialize native descriptors: {e}"),
            "hosts/native",
            RefusalReason::BuildFailed,
            "inspect NativeDescriptor fields",
        )
    })?;
    let descriptors_idr = emit_native_descriptors_idr(contract, &descriptors);
    let codex_proposal_md = emit_codex_integration_proposal(contract, &descriptors, no_std);

    let desc_json_path = native_dir.join("native-descriptors.json");
    let desc_idr_path = native_dir.join("NativeDescriptors.idr");
    let proposal_path = native_dir.join("CODEX_INTEGRATION_REQUEST.md");
    std::fs::write(&desc_json_path, &descriptors_json).map_err(io_fail)?;
    std::fs::write(&desc_idr_path, &descriptors_idr).map_err(io_fail)?;
    std::fs::write(&proposal_path, &codex_proposal_md).map_err(io_fail)?;

    let mut generated_files = BTreeMap::new();
    record_file(&mut generated_files, &format!("native/{archive_name}"), &staged_archive)?;
    record_file(&mut generated_files, "native/native-descriptors.json", &desc_json_path)?;
    record_file(&mut generated_files, "native/NativeDescriptors.idr", &desc_idr_path)?;
    record_file(&mut generated_files, "native/CODEX_INTEGRATION_REQUEST.md", &proposal_path)?;
    for bc in &bitcode_members {
        if let Some(name) = bc.file_name().and_then(|n| n.to_str()) {
            record_file(&mut generated_files, &format!("native/bitcode/{name}"), bc)?;
        }
    }

    Ok(NativeBuildResult {
        staticlib_path: staged_archive,
        bitcode_members,
        descriptors,
        descriptors_json,
        descriptors_idr,
        codex_proposal_md,
        generated_files,
    })
}

fn inspect_stack_and_calls(
    llvm_llc: &Path,
    bc_path: &Path,
    llvm_target: &str,
    cpu: &str,
) -> BTreeMap<String, (Option<u64>, Option<bool>)> {
    let mut facts = BTreeMap::new();
    let Ok(out) = Command::new(llvm_llc)
        .arg("-O3")
        .arg(format!("-mtriple={llvm_target}"))
        .arg(format!("-mcpu={cpu}"))
        .arg("-stop-after=prolog-epilog")
        .arg(bc_path)
        .arg("-o")
        .arg("-")
        .output()
    else {
        return facts;
    };
    if !out.status.success() {
        return facts;
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let mut cur_name: Option<String> = None;
    let mut cur_stack: Option<u64> = None;
    let mut cur_indirect = false;

    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("name:") {
            if let Some(prev) = cur_name.take() {
                facts.insert(prev, (cur_stack, Some(cur_indirect)));
            }
            cur_name = Some(rest.trim().trim_matches('\'').to_owned());
            cur_stack = None;
            cur_indirect = false;
        } else if let Some(rest) = trimmed.strip_prefix("stackSize:") {
            cur_stack = rest.trim().parse::<u64>().ok();
        } else if trimmed.contains("BLR ")
            || trimmed.contains("BLRAA")
            || trimmed.contains("CALL64r")
            || trimmed.contains("TAILJMPr")
        {
            cur_indirect = true;
        }
    }
    if let Some(prev) = cur_name.take() {
        facts.insert(prev, (cur_stack, Some(cur_indirect)));
    }
    facts
}

fn build_descriptor(
    contract: &SealedContract,
    op: &VerifiedOperation,
    static_stack_bytes: Option<u64>,
    has_indirect_calls: Option<bool>,
) -> NativeDescriptor {
    let mut operand_uop_types = Vec::new();
    let mut operand_modes = Vec::new();
    for p in &op.params {
        match p {
            ParamContract::Scalar { ty, .. } => {
                operand_uop_types.push(ty.uop_type_name().to_owned());
                operand_modes.push("Copy".to_owned());
            }
            ParamContract::SharedByteSlice { .. }
            | ParamContract::SharedStr { .. }
            | ParamContract::OwnedCopyMutSlice { .. } => {
                operand_uop_types.push("TBuffer".to_owned());
                operand_modes.push("Borrow".to_owned());
                operand_uop_types.push("TInt W64 Signed".to_owned());
                operand_modes.push("Copy".to_owned());
            }
            ParamContract::OpaqueHandle { access, .. } => {
                operand_uop_types.push("TForeign".to_owned());
                operand_modes.push(format!("{access:?}"));
            }
        }
    }
    let result_uop_type = match &op.returns {
        ReturnContract::Unit => "TUnit".to_owned(),
        ReturnContract::Scalar(ScalarTy::Bool) => "TInt W8 Unsigned".to_owned(),
        ReturnContract::Scalar(ScalarTy::Usize | ScalarTy::Isize) => "TInt W64 Signed".to_owned(),
        ReturnContract::Scalar(s) => s.uop_type_name().to_owned(),
        ReturnContract::OptionScalar(_)
        | ReturnContract::OptionIndex { .. }
        | ReturnContract::OptionPrefix { .. } => "TInt W64 Signed".to_owned(),
        _ => "TForeign".to_owned(),
    };

    NativeDescriptor {
        contract_sha256: contract.contract_sha256.clone(),
        op_hash: op.op_hash.clone(),
        symbol_name: op.symbol_name.clone(),
        idris_name: op.as_name.clone(),
        operand_uop_types,
        operand_modes,
        result_uop_type,
        effects: op.effects,
        mem_access: op.mem_access,
        can_hash_cons: false,
        captures_pointers: true,
        buffer_header_bytes: NATIVE_BUFFER_HEADER_BYTES,
        target_llvm: contract.target.llvm_target.clone(),
        target_data_layout: contract.target.data_layout.clone(),
        static_stack_bytes,
        has_indirect_calls,
        closed_callee_set: None,
    }
}

fn emit_native_descriptors_idr(
    contract: &SealedContract,
    descriptors: &[NativeDescriptor],
) -> String {
    let mut s = String::new();
    let _ = writeln!(
        &mut s,
        "-- Generated sealed native descriptor table for idris-llvm\n-- Contract SHA-256: {}\n-- Target: {} ({})\nmodule {}.NativeDescriptors\n",
        contract.contract_sha256,
        contract.target.llvm_target,
        contract.target.cpu,
        contract.module
    );
    s.push_str("%default total\n\n");
    s.push_str(
        r#"public export
record SealedExtDescriptor where
  constructor MkSealedExtDescriptor
  contractDigest    : String
  opHash            : String
  cSymbol           : String
  idrisName         : String
  operandTypes      : List String
  operandModes      : List String
  resultType        : String
  canHashCons       : Bool
  capturesPointers  : Bool
  bufferHeaderBytes : Nat
  staticStackBytes  : Maybe Nat
  hasIndirectCalls  : Maybe Bool

"#,
    );
    let _ = writeln!(
        &mut s,
        "public export\ncontractDigest : String\ncontractDigest = \"{}\"\n",
        contract.contract_sha256
    );
    let _ = writeln!(
        &mut s,
        "public export\ntargetDataLayout : String\ntargetDataLayout = \"{}\"\n",
        contract.target.data_layout
    );
    s.push_str("public export\ndescriptors : List SealedExtDescriptor\ndescriptors =\n");
    if descriptors.is_empty() {
        s.push_str("  []\n");
    } else {
        for (idx, d) in descriptors.iter().enumerate() {
            let lead = if idx == 0 { "  [ " } else { "  , " };
            let op_tys: Vec<String> = d
                .operand_uop_types
                .iter()
                .map(|t| format!("\"{t}\""))
                .collect();
            let op_modes: Vec<String> = d
                .operand_modes
                .iter()
                .map(|m| format!("\"{m}\""))
                .collect();
            let stack_str = match d.static_stack_bytes {
                Some(n) => format!("Just {n}"),
                None => "Nothing".to_owned(),
            };
            let ind_str = match d.has_indirect_calls {
                Some(b) => format!("Just {}", if b { "True" } else { "False" }),
                None => "Nothing".to_owned(),
            };
            let _ = writeln!(
                &mut s,
                "{lead}MkSealedExtDescriptor \"{}\" \"{}\" \"{}\" \"{}\" [{}] [{}] \"{}\" False True {} ({stack_str}) ({ind_str})",
                d.contract_sha256,
                d.op_hash,
                d.symbol_name,
                d.idris_name,
                op_tys.join(", "),
                op_modes.join(", "),
                d.result_uop_type,
                d.buffer_header_bytes,
            );
        }
        s.push_str("  ]\n");
    }
    s
}

fn emit_codex_integration_proposal(
    contract: &SealedContract,
    descriptors: &[NativeDescriptor],
    no_std: bool,
) -> String {
    let mut s = String::new();
    let _ = writeln!(
        &mut s,
        "# Codex Minimal Native Integration Proposal — `{}`\n",
        contract.module
    );
    let _ = writeln!(
        &mut s,
        "- **Contract SHA-256**: `{}`",
        contract.contract_sha256
    );
    let _ = writeln!(&mut s, "- **Pinned rustc**: `{}`", contract.rustc_version);
    let _ = writeln!(
        &mut s,
        "- **Target / CPU / Page**: `{}` / `{}` / {} bytes",
        contract.target.llvm_target, contract.target.cpu, contract.target.page_size_bytes
    );
    let _ = writeln!(
        &mut s,
        "- **Data Layout**: `{}`",
        contract.target.data_layout
    );
    let _ = writeln!(
        &mut s,
        "- **Leaf `no_std`**: `{}` (leaf crate defines zero `#[panic_handler]`; top-level staticlib owns final link)",
        no_std
    );
    s.push_str(
        r#"
## Minimal Compiler Interface Required (No User `%foreign`, No Sequential IDs)

1. **`UOp.Wire` / `UOp.Arena` (per-module finite import table)**:
   - Carry a finite `importTable : List ImportedExtDesc` inside `UIRModule` bound to `contract_sha256` and `target_data_layout`.
   - Resolve `EXT_CALL` imported symbols against `importTable` at admission/verification time; refuse unknown IDs or target/digest mismatches before `Borrow`, `Perceus`, `ExpandReuse`, or emission.
   - Preserve all-5-effects (`IO|CRASH|DIVERGE|EXIT|WAIT`), `MemWrite`, `canHashCons = False`, and `capturesPointers = True` (`Emit/LLVM/MemoStr.idr` must NOT attach `readonly captures(none)` or `noalias` to imported Rust calls).
2. **`Front.Lower.Hooks.Buffer`**:
   - For each descriptor entry whose parameter is `(TBuffer, TInt W64 Signed)`, extract `(cell, sz)` directly from the live `Data.Buffer` sum (`bufSid`) so the application never fabricates a length.
   - Pass the buffer header size witness (`8` bytes on all 4 CPU profiles) from the shared runtime layout table rather than duplicating it.
3. **`UOp.Emit.Driver` (final link & stack accounting)**:
   - Link binary `.bc` members extracted from the single top-level staticlib (never textual `.ll` across LLVM 23 -> 24).
   - On Apple arm64 (`aarch64-apple-darwin`), place Clang 24's `libclang_rt.osx.a` ahead of the Rust staticlib so `___init_cpu_features_resolver` and `___aarch64_cpu_features` resolve together from Clang 24 (avoiding Rust LLVM 23's 10-byte `hw.optional.arm.caps` mismatch).
   - Include `EXT_CALL` edges and verified `prolog-epilog` stack sizes (plus closed callee sets for indirect calls such as x86_64 `memchr` dispatch) in the native stack certificate; never default missing foreign frames to `0`.
4. **Rust-owned opaque handles (`TForeign`)**:
   - Do not route `TForeign` handles through `Emit/LLVM/Drop.idr`'s counted cell-free path; consume via the contract's explicit `r2i_drop_*` `EXT_CALL`.

## Sealed Operations in This Contract

| Idris Name | Symbol | Operands | Result | Static Stack (B) | Indirect Calls |
|---|---|---|---|---:|---|
"#,
    );
    for d in descriptors {
        let stack = d
            .static_stack_bytes
            .map(|n| n.to_string())
            .unwrap_or_else(|| "unobserved".to_owned());
        let ind = d
            .has_indirect_calls
            .map(|b| if b { "yes" } else { "no" })
            .unwrap_or("unobserved");
        let _ = writeln!(
            &mut s,
            "| `{}` | `{}` | `{}` | `{}` | {} | {} |",
            d.idris_name,
            d.symbol_name,
            d.operand_uop_types.join(", "),
            d.result_uop_type,
            stack,
            ind
        );
    }
    s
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
        format!("filesystem error during native artifact generation: {e}"),
        "hosts/native",
        RefusalReason::BuildFailed,
        "check staging permissions and LLVM tool paths",
    )
}
