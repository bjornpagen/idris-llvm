// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Checked semantic contract IR and sealed construction.
//!
//! Every downstream generator consumes [`SealedContract`], which can only be built
//! via [`SealedContract::seal`] after validating manifest requests against real
//! `rustc` [`ProbeReport`] output.

use crate::extract_wire::{
    ExtractedAbi, ExtractedArgAbi, ExtractedCall, ExtractedLifetimeOrigin, ExtractedTy,
    ProbeReport, RefKind,
};
use crate::manifest::{GenericArgSpec, ImportSpec, Manifest, ResultAnnotation};
use crate::refusal::{Refusal, RefusalReason};
use crate::{CONTRACT_SCHEMA_VERSION, NATIVE_BUFFER_HEADER_BYTES, PINNED_RUSTC_COMMIT};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

pub fn sha256_bytes(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    let digest = h.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut hex, "{b:02x}");
    }
    hex
}

pub fn sha256_str(s: &str) -> String {
    sha256_bytes(s.as_bytes())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum HostKind {
    StockChez,
    NativeIdrisLlvm,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScalarTy {
    Bool,
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    Usize,
    Isize,
    F32,
    F64,
}

impl ScalarTy {
    pub fn rust_name(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::Usize => "usize",
            Self::Isize => "isize",
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }

    pub fn idris_public_type(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::U8 => "Bits8",
            Self::U16 => "Bits16",
            Self::U32 => "Bits32",
            Self::U64 => "Bits64",
            Self::I8 => "Int8",
            Self::I16 => "Int16",
            Self::I32 => "Int32",
            Self::I64 => "Int64",
            Self::Usize => "Nat",
            Self::Isize => "Int64",
            Self::F32 | Self::F64 => "Double",
        }
    }

    /// Chez `%foreign "C:..."` scalar type. Never uses plain `Int` (which Chez maps to 32-bit C `int`).
    pub fn idris_chez_ffi_type(self) -> &'static str {
        match self {
            Self::Bool | Self::U8 => "Bits8",
            Self::U16 => "Bits16",
            Self::U32 => "Bits32",
            Self::U64 => "Bits64",
            Self::I8 => "Int8",
            Self::I16 => "Int16",
            Self::I32 => "Int32",
            Self::I64 | Self::Usize | Self::Isize => "Int64",
            Self::F32 | Self::F64 => "Double",
        }
    }

    pub fn transport(self) -> AbiScalar {
        use AbiScalar::*;
        match self {
            Self::Bool | Self::U8 => U8,
            Self::U16 => U16,
            Self::U32 => U32,
            Self::U64 => U64,
            Self::I8 => I8,
            Self::I16 => I16,
            Self::I32 => I32,
            Self::I64 | Self::Usize | Self::Isize => I64,
            Self::F32 | Self::F64 => F64,
        }
    }
    pub fn c_abi_rust_type(self) -> &'static str {
        self.transport().rust_name()
    }
}

/// The wrapper's physical scalar. Rust bool, usize and f32 have distinct
/// semantic types but cross the host boundary as u8, i64 and f64.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AbiScalar {
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    F64,
}

impl AbiScalar {
    pub fn rust_name(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::F64 => "f64",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum NativeOperand {
    Copy(AbiScalar),
    BorrowedBuffer,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum NativeResult {
    Unit,
    Scalar(AbiScalar),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum HandleAccess {
    BorrowShared,
    ConsumeOwned,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ErrorShape {
    Utf8Text,
    OpaqueDisplay,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParamContract {
    Scalar {
        index: usize,
        label: String,
        ty: ScalarTy,
    },
    SharedByteSlice {
        index: usize,
        label: String,
    },
    SharedStr {
        index: usize,
        label: String,
    },
    /// Explicit owned-copy parameter backing a Rust `&mut [u8]` callee.
    /// Raw in-place `&mut [u8]` without an exclusivity proof is refused.
    OwnedCopyMutSlice {
        index: usize,
        label: String,
    },
    OpaqueHandle {
        index: usize,
        label: String,
        handle_name: String,
        def_path_hash: String,
        access: HandleAccess,
    },
}

impl ParamContract {
    pub fn index(&self) -> usize {
        match self {
            Self::Scalar { index, .. }
            | Self::SharedByteSlice { index, .. }
            | Self::SharedStr { index, .. }
            | Self::OwnedCopyMutSlice { index, .. }
            | Self::OpaqueHandle { index, .. } => *index,
        }
    }

    pub fn label(&self) -> &str {
        match self {
            Self::Scalar { label, .. }
            | Self::SharedByteSlice { label, .. }
            | Self::SharedStr { label, .. }
            | Self::OwnedCopyMutSlice { label, .. }
            | Self::OpaqueHandle { label, .. } => label,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ReturnContract {
    Unit,
    Scalar(ScalarTy),
    OptionScalar(ScalarTy),
    /// Validated `Option<usize>` strictly `< haystack_len` -> `Either BoundaryError (Maybe (Fin n))`.
    OptionIndex {
        haystack_param: usize,
    },
    /// Validated `Option<&[u8]>` checked via `subslice_range == [0, count)` -> `Either BoundaryError (Maybe (Window n k))`.
    OptionPrefix {
        input_param: usize,
        count_param: usize,
    },
    /// Owned byte buffer returned by allocating a fresh copy of an `&mut [u8]` input.
    OwnedCopyBytes {
        input_param: usize,
    },
    /// Owned byte buffer returned directly from Rust `Vec<u8>`.
    OwnedBytes,
    /// Owned UTF-8 string returned from Rust `String`.
    OwnedString,
    /// Fallible owned bytes (`Result<Vec<u8>, E>`).
    ResultOwnedBytes {
        error_shape: ErrorShape,
    },
    /// Fallible owned UTF-8 string (`Result<String, E>`).
    ResultOwnedString {
        error_shape: ErrorShape,
    },
    /// Fallible scalar (`Result<T, E>`).
    ResultScalar {
        ok: ScalarTy,
        error_shape: ErrorShape,
    },
    /// Infallible opaque Rust-owned resource constructor.
    OpaqueHandle {
        handle_name: String,
        def_path_hash: String,
        is_send: bool,
        needs_drop: bool,
    },
    /// Fallible opaque Rust-owned resource constructor (`Result<H, E>`).
    ResultOpaqueHandle {
        handle_name: String,
        def_path_hash: String,
        is_send: bool,
        needs_drop: bool,
        error_shape: ErrorShape,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BorrowOrigin {
    None,
    SingleOwner { param_index: usize },
}

/// Conservative 5-bit UOp effect row matching `UOp.Effects`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectProfile {
    pub io: bool,
    pub crash: bool,
    pub diverge: bool,
    pub exit: bool,
    pub wait: bool,
}

impl EffectProfile {
    /// Default for all safe Rust foreign calls: arbitrary safe Rust may do IO,
    /// abort, diverge, exit, or block. Never optimistically weakened by name.
    pub const CONSERVATIVE_ALL: Self = Self {
        io: true,
        crash: true,
        diverge: true,
        exit: true,
        wait: true,
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MemAccess {
    MemWrite,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetProfile {
    pub rust_triple: String,
    pub llvm_target: String,
    pub data_layout: String,
    pub cpu: String,
    pub page_size_bytes: u64,
    pub native_buffer_header_bytes: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbiSummary {
    pub conv: String,
    pub can_unwind: bool,
    pub fixed_count: usize,
    pub args: Vec<ArgAbi>,
    pub ret: ArgAbi,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArgAbi {
    pub ty_display: String,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub backend_repr: String,
    pub pass_mode: String,
}

impl From<&ExtractedAbi> for AbiSummary {
    fn from(a: &ExtractedAbi) -> Self {
        Self {
            conv: a.conv.clone(),
            can_unwind: a.can_unwind,
            fixed_count: a.fixed_count,
            args: a.args.iter().map(ArgAbi::from).collect(),
            ret: ArgAbi::from(&a.ret),
        }
    }
}

impl From<&ExtractedArgAbi> for ArgAbi {
    fn from(a: &ExtractedArgAbi) -> Self {
        Self {
            ty_display: a.ty_display.clone(),
            size_bytes: a.size_bytes,
            align_bytes: a.align_bytes,
            backend_repr: a.backend_repr.clone(),
            pass_mode: a.pass_mode.clone(),
        }
    }
}

/// Checked, normalized, monomorphic operation bound to real `rustc` evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedOperation {
    /// Deterministic content hash of this operation's semantic contract (never selection-order index).
    pub op_hash: String,
    /// Stable private C ABI symbol name exported by generated Rust adapters (`r2i_<hash12>_<as>`).
    pub symbol_name: String,
    /// Public Idris identifier requested by `as`.
    pub as_name: String,
    /// Callable public Rust route from the consumer crate (NEVER `tcx.def_path_str`).
    pub public_path: String,
    /// Resolved defining crate name (may differ from public alias due to re-exports).
    pub resolved_crate: String,
    /// Diagnostic-only display path (`tcx.def_path_str`).
    pub diagnostic_def_path: String,
    /// Stable Rust definition hash (`tcx.def_path_hash`).
    pub def_path_hash: String,
    pub generic_args: Vec<GenericArgSpec>,
    pub self_type: Option<String>,
    pub params: Vec<ParamContract>,
    pub returns: ReturnContract,
    pub borrow_origin: BorrowOrigin,
    pub effects: EffectProfile,
    pub mem_access: MemAccess,
    pub callee_abi: AbiSummary,
}

/// Registered opaque Rust-owned handle family discovered across the contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HandleFamily {
    pub name: String,
    pub def_path_hash: String,
    pub drop_symbol: String,
    pub is_send: bool,
    pub needs_drop: bool,
}

/// Sealed, content-addressed contract consumed by every code generator and host builder.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SealedContract {
    pub schema_version: u32,
    pub rustc_commit: String,
    pub rustc_version: String,
    pub module: String,
    pub package_name: String,
    pub target: TargetProfile,
    pub cargo_lock_sha256: String,
    pub manifest_sha256: String,
    pub handles: Vec<HandleFamily>,
    pub operations: Vec<VerifiedOperation>,
    /// Canonical SHA-256 digest of the entire contract (excluding this field).
    pub contract_sha256: String,
}

impl NativeDescriptor {
    pub fn agrees_with(&self, abi: &crate::ExtractedAbi) -> bool {
        abi.conv == "C"
            && !abi.can_unwind
            && abi.fixed_count == self.operands.len()
            && abi.args.len() == self.operands.len()
            && abi
                .args
                .iter()
                .zip(&self.operands)
                .all(|(arg, expected)| match expected {
                    NativeOperand::Copy(scalar) => arg.ty_display == scalar.rust_name(),
                    NativeOperand::BorrowedBuffer => {
                        arg.ty_display == "*const u8" && arg.size_bytes == 8
                    }
                })
            && abi.ret.ty_display
                == match self.result {
                    NativeResult::Unit => "()",
                    NativeResult::Scalar(scalar) => scalar.rust_name(),
                }
    }
}

/// Finite native descriptor row emitted for `idris-llvm` consumption.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NativeDescriptor {
    pub contract_sha256: String,
    pub op_hash: String,
    pub symbol_name: String,
    pub idris_name: String,
    pub operands: Vec<NativeOperand>,
    pub result: NativeResult,
    pub effects: EffectProfile,
    pub mem_access: MemAccess,
    pub can_hash_cons: bool,
    pub captures_pointers: bool,
    pub buffer_header_bytes: u64,
    pub target_llvm: String,
    pub target_data_layout: String,
    pub static_stack_bytes: Option<u64>,
    pub has_indirect_calls: Option<bool>,
    pub closed_callee_set: Option<Vec<String>>,
}

/// Publication receipt recording exact provenance and freshness inputs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractReceipt {
    pub schema_version: u32,
    pub contract_sha256: String,
    pub rustc_commit: String,
    pub rustc_version: String,
    pub cargo_lock_sha256: String,
    pub manifest_sha256: String,
    pub target: TargetProfile,
    pub hosts_built: Vec<HostKind>,
    pub artifacts: BTreeMap<String, String>,
}

impl SealedContract {
    /// Validate every selected operation against the checked `rustc` probe report
    /// and seal the resulting contract with a deterministic SHA-256 digest.
    pub fn seal(
        manifest: &Manifest,
        probe: &ProbeReport,
        rust_triple: &str,
        cpu: &str,
        page_size_bytes: u64,
        cargo_lock_sha256: String,
        manifest_sha256: String,
    ) -> Result<Self, Refusal> {
        if !probe.rustc_version.contains(PINNED_RUSTC_COMMIT) {
            return Err(Refusal::new(
                format!(
                    "extractor ran under unpinned rustc `{}` (expected commit `{}`)",
                    probe.rustc_version, PINNED_RUSTC_COMMIT
                ),
                "toolchain pin",
                RefusalReason::ToolchainMismatch,
                "use the pinned nightly-2026-10-09 toolchain from tools/rust2idris/rust-toolchain.toml",
            ));
        }

        let target = TargetProfile {
            rust_triple: rust_triple.to_owned(),
            llvm_target: probe.target_llvm.clone(),
            data_layout: probe.target_data_layout.clone(),
            cpu: cpu.to_owned(),
            page_size_bytes,
            native_buffer_header_bytes: NATIVE_BUFFER_HEADER_BYTES,
        };

        let mut call_map: BTreeMap<&str, &ExtractedCall> = BTreeMap::new();
        for c in &probe.calls {
            call_map.insert(c.as_name.as_str(), c);
        }

        let mut handles_by_name: BTreeMap<String, HandleFamily> = BTreeMap::new();
        let mut operations = Vec::with_capacity(manifest.imports.len());

        for spec in &manifest.imports {
            let extracted = call_map.get(spec.as_name.as_str()).ok_or_else(|| {
                Refusal::new(
                    format!(
                        "checked probe report is missing resolved call for `{}` ({})",
                        spec.as_name, spec.path
                    ),
                    format!("import {}", spec.as_name),
                    RefusalReason::BuildFailed,
                    "re-run rust2idris extraction cleanly against the consumer Cargo workspace",
                )
            })?;

            let op = verify_operation(spec, extracted, &target, &mut handles_by_name)?;
            operations.push(op);
        }

        let handles: Vec<HandleFamily> = handles_by_name.into_values().collect();
        let mut contract = Self {
            schema_version: CONTRACT_SCHEMA_VERSION,
            rustc_commit: PINNED_RUSTC_COMMIT.to_owned(),
            rustc_version: probe.rustc_version.clone(),
            module: manifest.module.clone(),
            package_name: manifest.package_name.clone(),
            target,
            cargo_lock_sha256,
            manifest_sha256,
            handles,
            operations,
            contract_sha256: String::new(),
        };

        let canonical = serde_json::to_string(&contract).map_err(|e| {
            Refusal::new(
                format!("failed to serialize canonical contract: {e}"),
                "contract sealing",
                RefusalReason::BuildFailed,
                "inspect contract IR fields for non-serializable values",
            )
        })?;
        contract.contract_sha256 = sha256_str(&canonical);
        Ok(contract)
    }
}

fn resolve_label_to_index(
    label: &str,
    extracted: &ExtractedCall,
    where_: &str,
) -> Result<usize, Refusal> {
    if let Some(num) = label.strip_prefix('#') {
        let one_based: usize = num.parse().unwrap_or(0);
        if one_based >= 1 && one_based <= extracted.params.len() {
            return Ok(one_based - 1);
        }
        return Err(Refusal::new(
            format!(
                "parameter position `{label}` is out of range for `{}` (arity {})",
                extracted.public_path,
                extracted.params.len()
            ),
            where_,
            RefusalReason::MissingParamLabel,
            format!(
                "choose a valid formal parameter label or position #1..#{}",
                extracted.params.len()
            ),
        ));
    }

    if let Some(p) = extracted
        .params
        .iter()
        .find(|p| p.label.as_deref() == Some(label))
    {
        return Ok(p.index);
    }

    let available: Vec<String> = extracted
        .params
        .iter()
        .map(|p| match &p.label {
            Some(l) => format!("#{} `{l}`", p.index + 1),
            None => format!("#{} <unnamed>", p.index + 1),
        })
        .collect();
    Err(Refusal::new(
        format!(
            "parameter label `{label}` not found on `{}`",
            extracted.public_path
        ),
        where_,
        RefusalReason::MissingParamLabel,
        format!(
            "use one of the actual parameter labels ({})",
            if available.is_empty() {
                "none".to_owned()
            } else {
                available.join(", ")
            }
        ),
    ))
}

fn verify_operation(
    spec: &ImportSpec,
    ex: &ExtractedCall,
    target: &TargetProfile,
    handles: &mut BTreeMap<String, HandleFamily>,
) -> Result<VerifiedOperation, Refusal> {
    let loc = format!("import {} ({})", spec.as_name, spec.path);

    if ex.is_async {
        return Err(Refusal::new(
            format!(
                "`{}` is async; synchronous import path cannot bind an async fn",
                spec.path
            ),
            loc,
            RefusalReason::UnsupportedAsync,
            "wrap synchronous completion in Rust or defer until the linear owner-poll receipt protocol is enabled",
        ));
    }
    if ex.is_unsafe {
        return Err(Refusal::new(
            format!(
                "`{}` is an `unsafe fn` and cannot be imported directly",
                spec.path
            ),
            loc,
            RefusalReason::UnsupportedParamType,
            "expose a safe Rust wrapper function that enforces the required preconditions",
        ));
    }

    let mut owned_copy_param: Option<usize> = None;
    if let ResultAnnotation::OwnedCopy { ref input_label } = spec.result {
        let idx = resolve_label_to_index(input_label, ex, &format!("{loc}, result"))?;
        owned_copy_param = Some(idx);
    }

    let mut params = Vec::with_capacity(ex.params.len());
    for p in &ex.params {
        let ploc = format!("{loc}, param #{}", p.index + 1);
        let label = p
            .label
            .clone()
            .unwrap_or_else(|| format!("arg{}", p.index + 1));

        if p.requires_static {
            return Err(Refusal::new(
                format!(
                    "`{}` parameter #{} (`{label}`) requires `'static` lifetime",
                    spec.path,
                    p.index + 1
                ),
                ploc,
                RefusalReason::StaticBorrowRequired,
                "use genuinely static bytes or an owned operation instead of borrowing a transient buffer",
            ));
        }

        let pc = match &p.ty {
            ExtractedTy::Scalar(s) => ParamContract::Scalar {
                index: p.index,
                label,
                ty: *s,
            },
            ExtractedTy::SharedByteSlice { .. } => ParamContract::SharedByteSlice {
                index: p.index,
                label,
            },
            ExtractedTy::SharedStr { .. } => ParamContract::SharedStr {
                index: p.index,
                label,
            },
            ExtractedTy::MutByteSlice { .. } => {
                if owned_copy_param == Some(p.index) {
                    ParamContract::OwnedCopyMutSlice {
                        index: p.index,
                        label,
                    }
                } else {
                    return Err(Refusal::new(
                        format!(
                            "`{}` parameter #{} (`{label}`) takes `&mut [u8]` without an Idris exclusivity proof",
                            spec.path,
                            p.index + 1
                        ),
                        ploc,
                        RefusalReason::UnprovenMutableExclusivity,
                        format!(
                            "either request an explicit owned copy via `result = \"owned-copy:{label}\"` (with visible copy cost) or omit direct mutation until exclusive-loan proofs land"
                        ),
                    ));
                }
            }
            ExtractedTy::OpaqueAdt {
                def_path_hash,
                by_ref,
                ..
            } => {
                let Some(handle_name) = spec.handle.as_ref() else {
                    return Err(Refusal::new(
                        format!(
                            "`{}` parameter #{} (`{label}`) is an opaque Rust type without a declared handle family",
                            spec.path,
                            p.index + 1
                        ),
                        ploc,
                        RefusalReason::UnsupportedParamType,
                        "declare `handle = \"<HandleName>\"` on this import and register its constructor with `result = \"handle:<HandleName>\"`",
                    ));
                };
                let access = match by_ref {
                    Some(RefKind::Shared) => HandleAccess::BorrowShared,
                    None => HandleAccess::ConsumeOwned,
                    Some(RefKind::Mutable) => {
                        return Err(Refusal::new(
                            format!(
                                "`{}` parameter #{} (`{label}`) takes `&mut` on handle `{handle_name}` without an exclusivity proof",
                                spec.path,
                                p.index + 1
                            ),
                            ploc,
                            RefusalReason::UnprovenMutableExclusivity,
                            "use a shared-borrow method (`&Self`) or a consuming state-transition method (`self -> Self`)",
                        ));
                    }
                };
                ParamContract::OpaqueHandle {
                    index: p.index,
                    label,
                    handle_name: handle_name.clone(),
                    def_path_hash: def_path_hash.clone(),
                    access,
                }
            }
            ExtractedTy::Callback { description } => {
                return Err(Refusal::new(
                    format!(
                        "`{}` requires a callback parameter `{description}`",
                        spec.path
                    ),
                    ploc,
                    RefusalReason::CallbackNotAllowed,
                    "specialize the callback on the Rust side; Rust callbacks into Idris are forbidden",
                ));
            }
            ExtractedTy::Future { description } => {
                return Err(Refusal::new(
                    format!("`{}` takes a Future parameter `{description}`", spec.path),
                    ploc,
                    RefusalReason::UnsupportedAsync,
                    "keep future construction inside Rust and expose a synchronous or receipt-governed boundary",
                ));
            }
            other => {
                return Err(Refusal::new(
                    format!("`{}` has unsupported parameter type `{other:?}`", spec.path),
                    ploc,
                    RefusalReason::UnsupportedParamType,
                    "use scalars, `&[u8]`, `&str`, explicit owned-copy `&mut [u8]`, or declared opaque handles",
                ));
            }
        };
        params.push(pc);
    }

    let (returns, borrow_origin) = classify_return(spec, ex, &params, handles, &loc)?;

    let op_seed = format!(
        "v{CONTRACT_SCHEMA_VERSION}|{}|{}|{}|{}|{:?}|{:?}",
        ex.def_path_hash,
        spec.public_path_key(),
        target.rust_triple,
        target.data_layout,
        params,
        returns
    );
    let op_hash = sha256_str(&op_seed);
    let symbol_name = format!("r2i_{}_{}", &op_hash[..12], spec.as_name);

    Ok(VerifiedOperation {
        op_hash,
        symbol_name,
        as_name: spec.as_name.clone(),
        public_path: spec.path.clone(),
        resolved_crate: ex.resolved_crate.clone(),
        diagnostic_def_path: ex.diagnostic_def_path.clone(),
        def_path_hash: ex.def_path_hash.clone(),
        generic_args: spec.args.clone(),
        self_type: spec.self_type.clone(),
        params,
        returns,
        borrow_origin,
        effects: EffectProfile::CONSERVATIVE_ALL,
        mem_access: MemAccess::MemWrite,
        callee_abi: AbiSummary::from(&ex.abi),
    })
}

impl ImportSpec {
    fn public_path_key(&self) -> String {
        format!("{}|{:?}|{:?}", self.path, self.self_type, self.args)
    }
}

fn classify_return(
    spec: &ImportSpec,
    ex: &ExtractedCall,
    params: &[ParamContract],
    handles: &mut BTreeMap<String, HandleFamily>,
    loc: &str,
) -> Result<(ReturnContract, BorrowOrigin), Refusal> {
    match &spec.result {
        ResultAnnotation::IndexOf { haystack_label } => {
            let h_idx = resolve_label_to_index(haystack_label, ex, &format!("{loc}, result"))?;
            if !matches!(params[h_idx], ParamContract::SharedByteSlice { .. }) {
                return Err(Refusal::new(
                    format!(
                        "`index-of:{haystack_label}` targets parameter #{} which is not `&[u8]`",
                        h_idx + 1
                    ),
                    format!("{loc}, result"),
                    RefusalReason::InvalidResultAnnotation,
                    "point `index-of:<label>` at a `&[u8]` parameter",
                ));
            }
            match &ex.return_ty {
                ExtractedTy::Option(inner)
                    if matches!(**inner, ExtractedTy::Scalar(ScalarTy::Usize)) =>
                {
                    Ok((
                        ReturnContract::OptionIndex {
                            haystack_param: h_idx,
                        },
                        BorrowOrigin::None,
                    ))
                }
                other => Err(Refusal::new(
                    format!(
                        "`index-of:{haystack_label}` requires return type `Option<usize>`, got `{other:?}`"
                    ),
                    format!("{loc}, result"),
                    RefusalReason::UnsupportedReturnType,
                    "omit `result` for non-index returns or target a Rust function returning `Option<usize>`",
                )),
            }
        }
        ResultAnnotation::PrefixOf {
            input_label,
            count_label,
        } => {
            let i_idx = resolve_label_to_index(input_label, ex, &format!("{loc}, result"))?;
            let c_idx = resolve_label_to_index(count_label, ex, &format!("{loc}, result"))?;
            if !matches!(params[i_idx], ParamContract::SharedByteSlice { .. }) {
                return Err(Refusal::new(
                    format!("`prefix-of` input `{input_label}` is not `&[u8]`"),
                    format!("{loc}, result"),
                    RefusalReason::InvalidResultAnnotation,
                    "point the first label of `prefix-of:<input>:<count>` at a `&[u8]` parameter",
                ));
            }
            if !matches!(
                params[c_idx],
                ParamContract::Scalar {
                    ty: ScalarTy::Usize,
                    ..
                }
            ) {
                return Err(Refusal::new(
                    format!("`prefix-of` count `{count_label}` is not `usize`"),
                    format!("{loc}, result"),
                    RefusalReason::InvalidResultAnnotation,
                    "point the second label of `prefix-of:<input>:<count>` at a `usize` parameter",
                ));
            }
            match &ex.return_ty {
                ExtractedTy::Option(inner)
                    if matches!(**inner, ExtractedTy::SharedByteSlice { .. }) => {}
                other => {
                    return Err(Refusal::new(
                        format!(
                            "`prefix-of` requires return type `Option<&[u8]>`, got `{other:?}`"
                        ),
                        format!("{loc}, result"),
                        RefusalReason::UnsupportedReturnType,
                        "select a Rust function returning `Option<&[u8]>` or omit `prefix-of`",
                    ));
                }
            }
            match &ex.borrow_origin {
                ExtractedLifetimeOrigin::SingleInput(origin_idx) if *origin_idx == i_idx => Ok((
                    ReturnContract::OptionPrefix {
                        input_param: i_idx,
                        count_param: c_idx,
                    },
                    BorrowOrigin::SingleOwner { param_index: i_idx },
                )),
                ExtractedLifetimeOrigin::MultipleInputs(idxs) => Err(Refusal::new(
                    format!(
                        "`{}` cannot return a borrowed view tied uniquely to `{input_label}` (lifetime shared across parameters {:?})",
                        spec.as_name,
                        idxs.iter().map(|i| i + 1).collect::<Vec<_>>()
                    ),
                    format!("{loc}, result"),
                    RefusalReason::AmbiguousBorrowOrigin,
                    "consume the view in Rust, copy it into an owned buffer, or use a tagged-origin Rust wrapper",
                )),
                other => Err(Refusal::new(
                    format!(
                        "`{}` return lifetime ({other:?}) does not uniquely borrow from `{input_label}`",
                        spec.as_name
                    ),
                    format!("{loc}, result"),
                    RefusalReason::AmbiguousBorrowOrigin,
                    "ensure the Rust signature binds the returned slice lifetime exclusively to the designated input slice",
                )),
            }
        }
        ResultAnnotation::OwnedCopy { input_label } => {
            let i_idx = resolve_label_to_index(input_label, ex, &format!("{loc}, result"))?;
            if !matches!(ex.return_ty, ExtractedTy::Unit) {
                return Err(Refusal::new(
                    format!(
                        "`owned-copy:{input_label}` requires a `()`-returning in-place `&mut [u8]` callee, got `{:?}`",
                        ex.return_ty
                    ),
                    format!("{loc}, result"),
                    RefusalReason::UnsupportedReturnType,
                    "use `owned-copy:<label>` on `fn(&mut [u8]) -> ()` operations",
                ));
            }
            Ok((
                ReturnContract::OwnedCopyBytes { input_param: i_idx },
                BorrowOrigin::None,
            ))
        }
        ResultAnnotation::Handle { name } => match &ex.return_ty {
            ExtractedTy::OpaqueAdt {
                def_path_hash,
                by_ref: None,
                is_send,
                needs_drop,
                ..
            } => {
                register_handle(handles, name, def_path_hash, *is_send, *needs_drop, loc)?;
                Ok((
                    ReturnContract::OpaqueHandle {
                        handle_name: name.clone(),
                        def_path_hash: def_path_hash.clone(),
                        is_send: *is_send,
                        needs_drop: *needs_drop,
                    },
                    BorrowOrigin::None,
                ))
            }
            ExtractedTy::Result { ok, err } => match ok.as_ref() {
                ExtractedTy::OpaqueAdt {
                    def_path_hash,
                    by_ref: None,
                    is_send,
                    needs_drop,
                    ..
                } => {
                    let error_shape = classify_error_shape(err);
                    register_handle(handles, name, def_path_hash, *is_send, *needs_drop, loc)?;
                    Ok((
                        ReturnContract::ResultOpaqueHandle {
                            handle_name: name.clone(),
                            def_path_hash: def_path_hash.clone(),
                            is_send: *is_send,
                            needs_drop: *needs_drop,
                            error_shape,
                        },
                        BorrowOrigin::None,
                    ))
                }
                other => Err(Refusal::new(
                    format!(
                        "`handle:{name}` expects an owned Rust struct or `Result<T, E>`, got `Result<{other:?}, _>`"
                    ),
                    format!("{loc}, result"),
                    RefusalReason::UnsupportedReturnType,
                    "return an owned Rust struct from the handle constructor",
                )),
            },
            other => Err(Refusal::new(
                format!(
                    "`handle:{name}` expects an owned Rust struct or `Result<T, E>`, got `{other:?}`"
                ),
                format!("{loc}, result"),
                RefusalReason::UnsupportedReturnType,
                "return an owned Rust struct (not a reference or primitive) for `result = \"handle:<Name>\"`",
            )),
        },
        ResultAnnotation::Ordinary => match &ex.return_ty {
            ExtractedTy::Unit => Ok((ReturnContract::Unit, BorrowOrigin::None)),
            ExtractedTy::Scalar(s) => Ok((ReturnContract::Scalar(*s), BorrowOrigin::None)),
            ExtractedTy::Option(inner) => match inner.as_ref() {
                ExtractedTy::Scalar(
                    s @ (ScalarTy::Bool
                    | ScalarTy::U8
                    | ScalarTy::U16
                    | ScalarTy::U32
                    | ScalarTy::Usize),
                ) => Ok((ReturnContract::OptionScalar(*s), BorrowOrigin::None)),
                ExtractedTy::Scalar(s) => Err(Refusal::new(
                    format!(
                        "Option<{}> cannot use a signed absence code without losing values",
                        s.rust_name()
                    ),
                    format!("{loc}, return"),
                    RefusalReason::UnsupportedReturnType,
                    "return a tagged result or a bounded unsigned value",
                )),
                ExtractedTy::SharedByteSlice { .. } => Err(Refusal::new(
                    format!(
                        "`{}` returns `Option<&[u8]>` with no checked borrow relation",
                        spec.as_name
                    ),
                    format!("{loc}, return"),
                    RefusalReason::AmbiguousBorrowOrigin,
                    "either annotate `result = \"prefix-of:<input>:<count>\"`, copy into owned bytes in Rust, or consume in Rust",
                )),
                other => Err(Refusal::new(
                    format!("`{}` returns unsupported `Option<{other:?}>`", spec.as_name),
                    format!("{loc}, return"),
                    RefusalReason::UnsupportedReturnType,
                    "convert optional structured values into a supported scalar, owned bytes, or opaque handle",
                )),
            },
            ExtractedTy::SharedByteSlice { .. } | ExtractedTy::SharedStr { .. } => {
                Err(Refusal::new(
                    format!(
                        "`{}` returns a borrowed slice ({:?}) with no validated owner relation",
                        spec.as_name, ex.borrow_origin
                    ),
                    format!("{loc}, return"),
                    RefusalReason::AmbiguousBorrowOrigin,
                    "return an owned buffer (`Vec<u8>` / `String`), consume the slice in Rust, or declare a checked `prefix-of` relation",
                ))
            }
            ExtractedTy::OwnedBytes => Ok((ReturnContract::OwnedBytes, BorrowOrigin::None)),
            ExtractedTy::OwnedString => Ok((ReturnContract::OwnedString, BorrowOrigin::None)),
            ExtractedTy::Result { ok, err } => {
                let error_shape = classify_error_shape(err);
                match ok.as_ref() {
                    ExtractedTy::OwnedBytes => Ok((
                        ReturnContract::ResultOwnedBytes { error_shape },
                        BorrowOrigin::None,
                    )),
                    ExtractedTy::OwnedString => Ok((
                        ReturnContract::ResultOwnedString { error_shape },
                        BorrowOrigin::None,
                    )),
                    ExtractedTy::Scalar(s) => Ok((
                        ReturnContract::ResultScalar {
                            ok: *s,
                            error_shape,
                        },
                        BorrowOrigin::None,
                    )),
                    other => Err(Refusal::new(
                        format!(
                            "`{}` returns unsupported `Result<{other:?}, _>`",
                            spec.as_name
                        ),
                        format!("{loc}, return"),
                        RefusalReason::UnsupportedReturnType,
                        "return `Result<Vec<u8>, E>`, `Result<String, E>`, `Result<Scalar, E>`, or annotate `result = \"handle:<Name>\"`",
                    )),
                }
            }
            ExtractedTy::Future { description } => Err(Refusal::new(
                format!("`{}` returns a Future (`{description}`)", spec.as_name),
                format!("{loc}, return"),
                RefusalReason::UnsupportedAsync,
                "defer async imports until the linear owner-poll receipt protocol is enabled",
            )),
            ExtractedTy::Callback { description } => Err(Refusal::new(
                format!("`{}` returns a callback (`{description}`)", spec.as_name),
                format!("{loc}, return"),
                RefusalReason::CallbackNotAllowed,
                "do not return raw closures across the Idris/Rust boundary",
            )),
            other => Err(Refusal::new(
                format!("`{}` returns unsupported type `{other:?}`", spec.as_name),
                format!("{loc}, return"),
                RefusalReason::UnsupportedReturnType,
                "wrap opaque return values with `result = \"handle:<Name>\"` or return scalars / owned bytes",
            )),
        },
    }
}

fn classify_error_shape(err: &ExtractedTy) -> ErrorShape {
    match err {
        ExtractedTy::OwnedString => ErrorShape::Utf8Text,
        _ => ErrorShape::OpaqueDisplay,
    }
}

fn register_handle(
    handles: &mut BTreeMap<String, HandleFamily>,
    name: &str,
    def_path_hash: &str,
    is_send: bool,
    needs_drop: bool,
    loc: &str,
) -> Result<(), Refusal> {
    let drop_hash = sha256_str(&format!("drop|{name}|{def_path_hash}"));
    let drop_symbol = format!(
        "r2i_drop_{}_{}",
        &drop_hash[..12],
        name.to_ascii_lowercase()
    );
    if let Some(existing) = handles.get(name) {
        if existing.def_path_hash != def_path_hash {
            return Err(Refusal::new(
                format!("handle `{name}` bound to two incompatible Rust types"),
                loc,
                RefusalReason::InvalidResultAnnotation,
                "assign distinct Idris handle names to distinct Rust opaque types",
            ));
        }
        return Ok(());
    }
    handles.insert(
        name.to_owned(),
        HandleFamily {
            name: name.to_owned(),
            def_path_hash: def_path_hash.to_owned(),
            drop_symbol,
            is_send,
            needs_drop,
        },
    );
    Ok(())
}
