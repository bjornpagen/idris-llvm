// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Checked semantic contract IR and sealed construction.
//!
//! Every downstream generator consumes [`SealedContract`], which can only be built
//! via [`SealedContract::seal`] after validating manifest requests against real
//! `rustc` [`ProbeReport`] output.

use crate::extract_wire::{
    Extension, ExtractedAbi, ExtractedArgAbi, ExtractedCall, ExtractedLifetimeOrigin, ExtractedTy,
    Passing, ProbeReport, RefKind,
};
use crate::manifest::{Driver, GenericArgSpec, ImportSpec, Manifest, ResultAnnotation};
use crate::refusal::{Refusal, RefusalReason};
use crate::{CONTRACT_SCHEMA_VERSION, PINNED_RUSTC_COMMIT};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

pub fn sha256_bytes(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for b in Sha256::digest(bytes) {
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
            Self::Usize => "usize",
            Self::Isize => "isize",
            Self::F32 => "f32",
            _ => self.transport().rust_name(),
        }
    }

    pub fn idris_public_type(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Usize => "Nat",
            _ => self.transport().idris_name(),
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
    fn names(self) -> (&'static str, &'static str) {
        match self {
            Self::U8 => ("u8", "Bits8"),
            Self::U16 => ("u16", "Bits16"),
            Self::U32 => ("u32", "Bits32"),
            Self::U64 => ("u64", "Bits64"),
            Self::I8 => ("i8", "Int8"),
            Self::I16 => ("i16", "Int16"),
            Self::I32 => ("i32", "Int32"),
            Self::I64 => ("i64", "Int64"),
            Self::F64 => ("f64", "Double"),
        }
    }

    pub fn rust_name(self) -> &'static str {
        self.names().0
    }

    pub fn idris_name(self) -> &'static str {
        self.names().1
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum NativeScalar {
    Plain(AbiScalar),
    ZeroExt8,
    SignExt8,
    ZeroExt16,
    SignExt16,
    ZeroExt32,
    SignExt32,
    Bool,
    Char,
}

impl NativeScalar {
    /// Physical C transport scalar for wrapper ABI checks.
    /// `Bool` crosses C as `u8` (`i1 zeroext` in LLVM); `Char` crosses as `u32`.
    pub fn abi_scalar(self) -> AbiScalar {
        match self {
            Self::Plain(s) => s,
            Self::ZeroExt8 | Self::Bool => AbiScalar::U8,
            Self::SignExt8 => AbiScalar::I8,
            Self::ZeroExt16 => AbiScalar::U16,
            Self::SignExt16 => AbiScalar::I16,
            Self::ZeroExt32 | Self::Char => AbiScalar::U32,
            Self::SignExt32 => AbiScalar::I32,
        }
    }
}

/// Per-argument ownership convention matching `UOp.ExtSym.OwnershipMode`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[repr(u8)]
pub enum OwnershipMode {
    Borrow = 0,
    Owned = 1,
    Unique = 2,
}

impl OwnershipMode {
    pub fn from_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(Self::Borrow),
            1 => Some(Self::Owned),
            2 => Some(Self::Unique),
            _ => None,
        }
    }
}

/// LLVM memory effect summary matching `UOp.ExtSym.MemEffect`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[repr(u8)]
pub enum MemEffect {
    None = 0,
    Read = 1,
    ArgMemRead = 2,
    Write = 3,
}

impl MemEffect {
    pub fn from_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(Self::None),
            1 => Some(Self::Read),
            2 => Some(Self::ArgMemRead),
            3 => Some(Self::Write),
            _ => None,
        }
    }
}

/// Five-bit effect row matching `UOp.Effects.Effects`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Effects {
    pub io: bool,
    pub crash: bool,
    pub diverge: bool,
    pub exit: bool,
    pub wait: bool,
}

impl Effects {
    pub const PURE: Self = Self { io: false, crash: false, diverge: false, exit: false, wait: false };
    pub const IO: Self = Self { io: true, crash: false, diverge: false, exit: false, wait: false };
    pub const CRASH: Self = Self { io: false, crash: true, diverge: false, exit: false, wait: false };
    pub const DIVERGE: Self = Self { io: false, crash: false, diverge: true, exit: false, wait: false };
    pub const EXIT: Self = Self { io: false, crash: false, diverge: false, exit: true, wait: false };
    pub const WAIT: Self = Self { io: false, crash: false, diverge: false, exit: false, wait: true };
    pub const IO_WAIT: Self = Self { io: true, crash: false, diverge: false, exit: false, wait: true };
    pub const ALL: Self = Self { io: true, crash: true, diverge: true, exit: true, wait: true };

    pub const fn to_bits(self) -> u8 {
        (self.io as u8)
            | ((self.crash as u8) << 1)
            | ((self.diverge as u8) << 2)
            | ((self.exit as u8) << 3)
            | ((self.wait as u8) << 4)
    }

    pub const fn from_bits(bits: u8) -> Option<Self> {
        if bits > 0x1F {
            return None;
        }
        Some(Self {
            io: (bits & 0x01) != 0,
            crash: (bits & 0x02) != 0,
            diverge: (bits & 0x04) != 0,
            exit: (bits & 0x08) != 0,
            wait: (bits & 0x10) != 0,
        })
    }
}

pub fn is_wasm64_target(triple: &str) -> bool {
    triple == "wasm64-unknown-unknown"
}

impl ExtractedArgAbi {
    /// Match the physical wrapper type exactly. Semantic widening belongs
    /// in the wrapper, so usize and bool are never substitutes here.
    pub fn native_scalar(&self, expected: AbiScalar) -> Option<NativeScalar> {
        let Passing::Direct(ty, ext) = self.passing else {
            return None;
        };
        if ty.transport() != expected {
            return None;
        }
        use NativeScalar::*;
        use ScalarTy::*;
        let (bytes, pass) = match (ty, ext) {
            (U8 | I8, Extension::None) => (1, Plain(expected)),
            (U16 | I16, Extension::None) => (2, Plain(expected)),
            (U32 | I32, Extension::None) => (4, Plain(expected)),
            (U64 | I64 | F64, Extension::None) => (8, Plain(expected)),
            (U8, Extension::Zero) => (1, ZeroExt8),
            (I8, Extension::Sign) => (1, SignExt8),
            (U16, Extension::Zero) => (2, ZeroExt16),
            (I16, Extension::Sign) => (2, SignExt16),
            (U32, Extension::Zero) => (4, ZeroExt32),
            (I32, Extension::Sign) => (4, SignExt32),
            _ => return None,
        };
        (self.size_bytes == bytes).then_some(pass)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum NativeOperand {
    /// Unmanaged copy scalar (mode is always `Borrow`).
    Copy(NativeScalar),
    /// Flattened `(payload_ptr, i64 len)` slice (`TBuffer + Int64`, skips 16B header).
    BorrowedSlice(OwnershipMode),
    /// Private writable `(payload_ptr, i64 len)` receipt area (mode is always `Borrow`).
    Receipt,
    /// UTF-8 Idris string cell pointer (`TStr`).
    Str(OwnershipMode),
    /// Sized Idris byte buffer cell pointer (`TBuffer` directly, no 16B header skip).
    Buffer(OwnershipMode),
    /// `0`-tagged `2x` fixnum or `(ptr | 1)` bignum word (`TBig`).
    Big(OwnershipMode),
    /// Opaque non-forging runtime handle (`TInt W64 Signed`).
    PtrHandle(OwnershipMode),
}

impl NativeOperand {
    pub const fn mode(self) -> OwnershipMode {
        match self {
            Self::Copy(_) | Self::Receipt => OwnershipMode::Borrow,
            Self::BorrowedSlice(m)
            | Self::Str(m)
            | Self::Buffer(m)
            | Self::Big(m)
            | Self::PtrHandle(m) => m,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum NativeResult {
    Unit,
    Scalar(NativeScalar),
    Str,
    Buffer,
    Big,
    PtrHandle,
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
        type_id: String,
        receiver: RefKind,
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
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FutureOutput {
    Unit,
    Value(ScalarTy),
    /// Signed i32 application errors remain distinct from reactor failures.
    Fallible(Option<ScalarTy>),
    Open {
        handle: String,
        fallible: bool,
    },
    /// A pull consumes the receiver. None retires it permanently.
    Item(ScalarTy),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ReturnContract {
    /// A fresh, owner-polled admission. Drops synchronously on the owner.
    Owner(FutureOutput),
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
    },
    /// Fallible opaque Rust-owned resource constructor (`Result<H, E>`).
    ResultOpaqueHandle {
        handle_name: String,
        error_shape: ErrorShape,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BorrowOrigin {
    None,
    SingleOwner { param_index: usize },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetProfile {
    pub rust_triple: String,
    pub llvm_target: String,
    pub data_layout: String,
    pub runtime: Option<RuntimeProfile>,
}

impl TargetProfile {
    pub fn is_wasm64(&self) -> bool {
        is_wasm64_target(&self.rust_triple) || is_wasm64_target(&self.llvm_target)
    }
}

/// A standalone stock package does not link the native runtime.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuntimeProfile {
    pub cpu: String,
    pub features: String,
    pub page_size_bytes: u64,
}

impl RuntimeProfile {
    pub fn matches(profile: Option<&Self>, cpu: &str, features: &str) -> bool {
        profile.map_or(("", ""), |p| (p.cpu.as_str(), p.features.as_str())) == (cpu, features)
    }
}

/// Checked, normalized, monomorphic operation bound to real `rustc` evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedOperation {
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
    pub callee_abi: ExtractedAbi,
}

impl VerifiedOperation {
    pub fn receiver(&self) -> Option<&str> {
        self.params.iter().find_map(|p| match p {
            ParamContract::OpaqueHandle { handle_name, .. } => Some(handle_name.as_str()),
            _ => None,
        })
    }

    /// A retained receiver needs a new generation alongside the payload.
    pub fn receipt_bytes(&self) -> usize {
        if self.receiver().is_some()
            || matches!(
                self.returns,
                ReturnContract::Owner(FutureOutput::Open { .. })
            )
        {
            16
        } else {
            8
        }
    }
}

/// Registered opaque Rust-owned handle family discovered across the contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HandleFamily {
    pub name: String,
    pub type_id: String,
    pub is_sync: bool,
    pub is_send: bool,
    pub needs_drop: bool,
    /// An inherent constructor names its concrete type in Rust source.
    /// The generated Operation requires the exact output type at compile time.
    pub owner_type: Option<String>,
}

/// Sealed, content-addressed contract consumed by every code generator and host builder.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SealedContract {
    pub schema_version: u32,
    pub has_panic_impl: bool,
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

/// MachineFrameInfo for one wrapper before final linking. This cannot certify
/// a closed call graph or a bound on transitive stack use.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrameObservation {
    pub fixed_bytes: u64,
    pub has_calls: bool,
    pub has_tail_call: bool,
    pub has_opaque_sp_adjustment: bool,
}

/// Finite native descriptor row emitted for `idris-llvm` consumption (R2I v6).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NativeDescriptor {
    pub entry: crate::native::Entry,
    pub symbol_name: String,
    pub idris_name: String,
    pub operands: Vec<NativeOperand>,
    pub result: NativeResult,
    pub effects: Effects,
    pub mem_effect: MemEffect,
    pub allocates: bool,
    pub local_frame: FrameObservation,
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
        runtime: Option<RuntimeProfile>,
        cargo_lock_sha256: String,
        manifest_sha256: String,
    ) -> Result<Self, Refusal> {
        if !probe.rustc_version.contains(PINNED_RUSTC_COMMIT) {
            return RefusalReason::ToolchainMismatch.err(
                format!("extractor ran under unpinned rustc `{}` (expected commit `{PINNED_RUSTC_COMMIT}`)", probe.rustc_version),
                "toolchain pin",
                "use the pinned nightly-2026-10-09 toolchain from packages/rust2idris/rust-toolchain.toml",
            );
        }
        if !RuntimeProfile::matches(runtime.as_ref(), &probe.cpu, &probe.features) {
            return RefusalReason::TargetMismatch.err(
                format!("probe used cpu={} features={}", probe.cpu, probe.features),
                &manifest.module,
                "compile with the selected runtime profile",
            );
        }
        if probe.calls.len() != manifest.imports.len() {
            return RefusalReason::BuildFailed.err(
                "resolved calls do not cover the selected imports exactly",
                &manifest.module,
                "regenerate the probe for this import manifest",
            );
        }

        let mut handles_by_name: BTreeMap<String, HandleFamily> = BTreeMap::new();
        let mut operations = Vec::with_capacity(manifest.imports.len());
        for (index, (spec, extracted)) in manifest.imports.iter().zip(&probe.calls).enumerate() {
            if extracted.probe_fn != spec.probe_name(index)
                || extracted.as_name != spec.as_name
                || extracted.public_path != spec.path
                || extracted.params.iter().enumerate().any(|(i, p)| p.index != i)
            {
                return RefusalReason::BuildFailed.err(
                    "resolved call or parameter order differs from the selected import",
                    format!("import {}", spec.as_name),
                    "regenerate the probe for this import manifest",
                );
            }
            operations.push(verify_operation(spec, extracted, &mut handles_by_name)?);
        }

        // Constructors and their methods may appear in either order.
        for (spec, op) in manifest.imports.iter().zip(&operations) {
            let mut has_receiver = false;
            for p in &op.params {
                if let ParamContract::OpaqueHandle { handle_name, type_id, .. } = p {
                    if has_receiver
                        || matches!(
                            op.returns,
                            ReturnContract::OpaqueHandle { .. }
                                | ReturnContract::ResultOpaqueHandle { .. }
                                | ReturnContract::Owner(FutureOutput::Open { .. })
                        )
                    {
                        return RefusalReason::UnsupportedParamType.err(
                            "an operation cannot combine multiple resource owners",
                            &op.as_name,
                            "borrow one owner per method and construct it separately",
                        );
                    }
                    if !handles_by_name.get(handle_name).is_some_and(|h| {
                        h.type_id == *type_id
                            && h.owner_type.is_some() == matches!(op.returns, ReturnContract::Owner(_))
                    }) {
                        return RefusalReason::UnsupportedParamType.err(
                            format!("no matching constructor for {handle_name}"),
                            &op.as_name,
                            "register a constructor for this exact Rust type including generic arguments",
                        );
                    }
                    has_receiver = true;
                }
            }
            if !has_receiver && spec.handle.is_some() {
                return RefusalReason::InvalidResultAnnotation.err(
                    "handle annotation has no resource receiver",
                    &op.as_name,
                    "use handle only on a method borrowing its registered family",
                );
            }
        }

        let mut contract = Self {
            schema_version: CONTRACT_SCHEMA_VERSION,
            has_panic_impl: probe.has_panic_impl,
            rustc_commit: PINNED_RUSTC_COMMIT.to_owned(),
            rustc_version: probe.rustc_version.clone(),
            module: manifest.module.clone(),
            package_name: manifest.package_name.clone(),
            target: TargetProfile {
                rust_triple: rust_triple.to_owned(),
                llvm_target: probe.target_llvm.clone(),
                data_layout: probe.target_data_layout.clone(),
                runtime,
            },
            cargo_lock_sha256,
            manifest_sha256,
            handles: handles_by_name.into_values().collect(),
            operations,
            contract_sha256: String::new(),
        };
        contract.contract_sha256 = contract.digest()?;
        contract.validate_names()?;
        Ok(contract)
    }

    /// The digest field is empty in the canonical projection.
    pub fn digest(&self) -> Result<String, Refusal> {
        let mut body = self.clone();
        body.contract_sha256.clear();
        let canonical = serde_json::to_string(&body).map_err(|e| {
            Refusal::new(
                format!("failed to serialize canonical contract: {e}"),
                "contract sealing",
                RefusalReason::BuildFailed,
                "inspect contract IR fields for non-serializable values",
            )
        })?;
        Ok(sha256_str(&canonical))
    }
}

fn resolve_label_to_index(label: &str, ex: &ExtractedCall, where_: &str) -> Result<usize, Refusal> {
    if let Some(num) = label.strip_prefix('#') {
        let one_based: usize = num.parse().unwrap_or(0);
        if (1..=ex.params.len()).contains(&one_based) {
            return Ok(one_based - 1);
        }
        return RefusalReason::MissingParamLabel.err(
            format!("parameter position `{label}` is out of range for `{}` (arity {})", ex.public_path, ex.params.len()),
            where_,
            format!("choose a valid formal parameter label or position #1..#{}", ex.params.len()),
        );
    }
    if let Some(p) = ex.params.iter().find(|p| p.label.as_deref() == Some(label)) {
        return Ok(p.index);
    }
    let available: Vec<_> = ex
        .params
        .iter()
        .map(|p| match &p.label {
            Some(l) => format!("#{} `{l}`", p.index + 1),
            None => format!("#{} <unnamed>", p.index + 1),
        })
        .collect();
    RefusalReason::MissingParamLabel.err(
        format!("parameter label `{label}` not found on `{}`", ex.public_path),
        where_,
        format!("use one of the actual parameter labels ({})", if available.is_empty() { "none".to_owned() } else { available.join(", ") }),
    )
}

fn verify_operation(
    spec: &ImportSpec,
    ex: &ExtractedCall,
    handles: &mut BTreeMap<String, HandleFamily>,
) -> Result<VerifiedOperation, Refusal> {
    let loc = format!("import {} ({})", spec.as_name, spec.path);
    if ex.is_unsafe {
        return RefusalReason::UnsupportedParamType.err(
            format!("`{}` is an `unsafe fn` and cannot be imported directly", spec.path),
            loc,
            "expose a safe Rust wrapper function that enforces the required preconditions",
        );
    }

    let owned_copy_param = match &spec.result {
        ResultAnnotation::OwnedCopy { input_label } => {
            Some(resolve_label_to_index(input_label, ex, &format!("{loc}, result"))?)
        }
        _ => None,
    };

    let mut params = Vec::with_capacity(ex.params.len());
    for p in &ex.params {
        let ploc = format!("{loc}, param #{}", p.index + 1);
        let label = p.label.clone().unwrap_or_else(|| format!("arg{}", p.index + 1));
        let reject = |why: RefusalReason, what: String, guidance: &str| why.err(what, &ploc, guidance);

        if p.requires_static {
            return reject(
                RefusalReason::StaticBorrowRequired,
                format!("`{}` parameter #{} (`{label}`) requires `'static` lifetime", spec.path, p.index + 1),
                "use genuinely static bytes or an owned operation instead of borrowing a transient buffer",
            );
        }

        let pc = match &p.ty {
            ExtractedTy::Scalar(s) => ParamContract::Scalar { index: p.index, label, ty: *s },
            ExtractedTy::SharedByteSlice { .. } => ParamContract::SharedByteSlice { index: p.index, label },
            ExtractedTy::SharedStr { .. } => ParamContract::SharedStr { index: p.index, label },
            ExtractedTy::MutByteSlice { .. } if owned_copy_param == Some(p.index) => {
                ParamContract::OwnedCopyMutSlice { index: p.index, label }
            }
            ExtractedTy::MutByteSlice { .. } => {
                return reject(
                    RefusalReason::UnprovenMutableExclusivity,
                    format!("`{}` parameter #{} (`{label}`) takes `&mut [u8]` without an Idris exclusivity proof", spec.path, p.index + 1),
                    &format!("either request an explicit owned copy via `result = \"owned-copy:{label}\"` (with visible copy cost) or omit direct mutation until exclusive-loan proofs land"),
                );
            }
            ExtractedTy::OpaqueAdt { type_id, by_ref, .. } => {
                let Some(handle_name) = spec.handle.as_ref() else {
                    return reject(
                        RefusalReason::UnsupportedParamType,
                        format!("`{}` parameter #{} (`{label}`) is an opaque Rust type without a declared handle family", spec.path, p.index + 1),
                        "declare `handle = \"<HandleName>\"` on this import and register its constructor with `result = \"handle:<HandleName>\"`",
                    );
                };
                let Some(receiver) = by_ref.filter(|kind| spec.driver == Driver::Owner || *kind == RefKind::Shared) else {
                    return reject(
                        RefusalReason::UnprovenMutableExclusivity,
                        "a resource method needs a supported receiver borrow".into(),
                        "accept &Self, or &mut Self with the owner driver",
                    );
                };
                ParamContract::OpaqueHandle {
                    receiver,
                    index: p.index,
                    label,
                    handle_name: handle_name.clone(),
                    type_id: type_id.clone(),
                }
            }
            ExtractedTy::Callback { description } => {
                return reject(
                    RefusalReason::CallbackNotAllowed,
                    format!("`{}` requires a callback parameter `{description}`", spec.path),
                    "specialize the callback on the Rust side; Rust callbacks into Idris are forbidden",
                );
            }
            ExtractedTy::Future(_) => {
                return reject(
                    RefusalReason::UnsupportedAsync,
                    format!("`{}` takes a Future parameter", spec.path),
                    "keep future construction inside Rust and expose a synchronous or receipt-governed boundary",
                );
            }
            other => {
                return reject(
                    RefusalReason::UnsupportedParamType,
                    format!("`{}` has unsupported parameter type `{other:?}`", spec.path),
                    "use scalars, `&[u8]`, `&str`, explicit owned-copy `&mut [u8]`, or declared opaque handles",
                );
            }
        };
        params.push(pc);
    }

    let (returns, borrow_origin) = classify_return(spec, ex, &params, handles, &loc)?;
    Ok(VerifiedOperation {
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
        callee_abi: ex.abi.clone(),
    })
}

impl ImportSpec {
    pub fn probe_name(&self, index: usize) -> String {
        format!(
            "__r2i_probe_{index}_{}",
            sha256_str(&format!("{}|{:?}|{:?}", self.path, self.self_type, self.args))
        )
    }

    /// Only the checked probe establishes whether this candidate spelling
    /// names the exact resource produced by the selected constructor.
    pub fn open_type(&self) -> Option<&str> {
        (self.driver == Driver::Owner && matches!(self.result, ResultAnnotation::Handle { .. }))
            .then(|| self.self_type.as_deref().or_else(|| self.path.rsplit_once("::").map(|p| p.0)))
            .flatten()
    }
}

fn validate_future(
    ex: &ExtractedCall,
    spec: &ImportSpec,
    params: &[ParamContract],
    loc: &str,
) -> Result<FutureOutput, Refusal> {
    let reject = |why: &str| {
        Refusal::new(
            format!("{}: {why}", spec.path),
            loc,
            RefusalReason::UnsupportedAsync,
            "use a no_std owner-polled future over copied inputs or a scoped receiver with a checked result",
        )
    };
    let ExtractedTy::Future(output) = &ex.return_ty else {
        return Err(reject("expected a Future with a concrete Output"));
    };
    let receiver = params.iter().any(|p| matches!(p, ParamContract::OpaqueHandle { .. }));
    if !matches!(spec.result, ResultAnnotation::Ordinary) {
        return Err(reject("a future requires an owner result"));
    }
    let scalar = |ty: &ExtractedTy| match ty {
        ExtractedTy::Scalar(s) => Ok(*s),
        _ => Err(reject("future output does not fit the owner receipt")),
    };
    match output.as_ref() {
        ExtractedTy::Unit => Ok(FutureOutput::Unit),
        ExtractedTy::Result { ok, err } if **err == ExtractedTy::Scalar(ScalarTy::I32) => {
            Ok(FutureOutput::Fallible(if **ok == ExtractedTy::Unit {
                None
            } else {
                Some(scalar(ok)?)
            }))
        }
        ExtractedTy::Option(item) if receiver => Ok(FutureOutput::Item(scalar(item)?)),
        ty => Ok(FutureOutput::Value(scalar(ty)?)),
    }
}

fn classify_return(
    spec: &ImportSpec,
    ex: &ExtractedCall,
    params: &[ParamContract],
    handles: &mut BTreeMap<String, HandleFamily>,
    loc: &str,
) -> Result<(ReturnContract, BorrowOrigin), Refusal> {
    if spec.driver == Driver::Owner && !matches!(spec.result, ResultAnnotation::Handle { .. }) {
        return validate_future(ex, spec, params, loc)
            .map(|result| (ReturnContract::Owner(result), BorrowOrigin::None));
    }
    let rloc = format!("{loc}, result");
    let ret_loc = format!("{loc}, return");
    let bad_ret = |why: RefusalReason, what: String, guidance: &str| why.err(what, &ret_loc, guidance);
    let error_shape = |err: &ExtractedTy| match err {
        ExtractedTy::OwnedString => ErrorShape::Utf8Text,
        _ => ErrorShape::OpaqueDisplay,
    };

    match &spec.result {
        ResultAnnotation::IndexOf { haystack_label } => {
            let h_idx = resolve_label_to_index(haystack_label, ex, &rloc)?;
            if !matches!(params[h_idx], ParamContract::SharedByteSlice { .. }) {
                return RefusalReason::InvalidResultAnnotation.err(
                    format!("`index-of:{haystack_label}` targets parameter #{} which is not `&[u8]`", h_idx + 1),
                    &rloc,
                    "point `index-of:<label>` at a `&[u8]` parameter",
                );
            }
            match &ex.return_ty {
                ExtractedTy::Option(inner) if matches!(**inner, ExtractedTy::Scalar(ScalarTy::Usize)) => {
                    Ok((ReturnContract::OptionIndex { haystack_param: h_idx }, BorrowOrigin::None))
                }
                other => RefusalReason::UnsupportedReturnType.err(
                    format!("`index-of:{haystack_label}` requires return type `Option<usize>`, got `{other:?}`"),
                    &rloc,
                    "omit `result` for non-index returns or target a Rust function returning `Option<usize>`",
                ),
            }
        }
        ResultAnnotation::PrefixOf { input_label, count_label } => {
            let i_idx = resolve_label_to_index(input_label, ex, &rloc)?;
            let c_idx = resolve_label_to_index(count_label, ex, &rloc)?;
            if !matches!(params[i_idx], ParamContract::SharedByteSlice { .. }) {
                return RefusalReason::InvalidResultAnnotation.err(
                    format!("`prefix-of` input `{input_label}` is not `&[u8]`"),
                    &rloc,
                    "point the first label of `prefix-of:<input>:<count>` at a `&[u8]` parameter",
                );
            }
            if !matches!(params[c_idx], ParamContract::Scalar { ty: ScalarTy::Usize, .. }) {
                return RefusalReason::InvalidResultAnnotation.err(
                    format!("`prefix-of` count `{count_label}` is not `usize`"),
                    &rloc,
                    "point the second label of `prefix-of:<input>:<count>` at a `usize` parameter",
                );
            }
            if !matches!(&ex.return_ty, ExtractedTy::Option(inner) if matches!(**inner, ExtractedTy::SharedByteSlice { .. })) {
                return RefusalReason::UnsupportedReturnType.err(
                    format!("`prefix-of` requires return type `Option<&[u8]>`, got `{:?}`", ex.return_ty),
                    &rloc,
                    "select a Rust function returning `Option<&[u8]>` or omit `prefix-of`",
                );
            }
            match &ex.borrow_origin {
                ExtractedLifetimeOrigin::SingleInput(origin_idx) if *origin_idx == i_idx => Ok((
                    ReturnContract::OptionPrefix { input_param: i_idx, count_param: c_idx },
                    BorrowOrigin::SingleOwner { param_index: i_idx },
                )),
                ExtractedLifetimeOrigin::MultipleInputs(idxs) => RefusalReason::AmbiguousBorrowOrigin.err(
                    format!(
                        "`{}` cannot return a borrowed view tied uniquely to `{input_label}` (lifetime shared across parameters {:?})",
                        spec.as_name,
                        idxs.iter().map(|i| i + 1).collect::<Vec<_>>()
                    ),
                    &rloc,
                    "consume the view in Rust, copy it into an owned buffer, or use a tagged-origin Rust wrapper",
                ),
                other => RefusalReason::AmbiguousBorrowOrigin.err(
                    format!("`{}` return lifetime ({other:?}) does not uniquely borrow from `{input_label}`", spec.as_name),
                    &rloc,
                    "ensure the Rust signature binds the returned slice lifetime exclusively to the designated input slice",
                ),
            }
        }
        ResultAnnotation::OwnedCopy { input_label } => {
            let Some(i_idx) = params.iter().position(|p| matches!(p, ParamContract::OwnedCopyMutSlice { .. })) else {
                return RefusalReason::InvalidResultAnnotation.err(
                    format!("owned-copy parameter `{input_label}` is not `&mut [u8]`"),
                    loc,
                    "name the mutable byte slice receiving the owned copy",
                );
            };
            if !matches!(ex.return_ty, ExtractedTy::Unit) {
                return RefusalReason::UnsupportedReturnType.err(
                    format!("`owned-copy:{input_label}` requires a `()`-returning in-place `&mut [u8]` callee, got `{:?}`", ex.return_ty),
                    &rloc,
                    "use `owned-copy:<label>` on `fn(&mut [u8]) -> ()` operations",
                );
            }
            Ok((ReturnContract::OwnedCopyBytes { input_param: i_idx }, BorrowOrigin::None))
        }
        ResultAnnotation::Handle { name } => {
            let (result, owner_type) = match (&ex.return_ty, spec.driver) {
                (ExtractedTy::Future(output), Driver::Owner)
                    if spec.handle.is_none()
                        && !matches!(output.as_ref(), ExtractedTy::Result { err, .. } if **err != ExtractedTy::Scalar(ScalarTy::I32)) =>
                {
                    (output.as_ref(), spec.open_type().map(str::to_owned))
                }
                (_, Driver::Owner) => {
                    return RefusalReason::UnsupportedAsync.err(
                        "invalid owner constructor",
                        loc,
                        "select an async T::open returning T or Result<T, i32>",
                    );
                }
                (ty, Driver::Direct) => (ty, None),
            };
            let (owner, error) = match result {
                ExtractedTy::Result { ok, err } => (ok.as_ref(), Some(error_shape(err))),
                ty => (ty, None),
            };
            let ExtractedTy::OpaqueAdt { type_id, by_ref: None, is_send, is_sync, needs_drop, .. } = owner else {
                return RefusalReason::UnsupportedReturnType.err(
                    format!("handle {name} requires an owned Rust type, got {owner:?}"),
                    loc,
                    "construct an owned resource or a Result containing one",
                );
            };
            if spec.driver == Driver::Owner
                && (owner_type.is_none() || ex.owner_type_id.as_ref() != Some(type_id))
            {
                return RefusalReason::UnsupportedAsync.err(
                    "async constructor does not establish the selected Rust owner type",
                    loc,
                    "select an associated constructor returning its own static resource type",
                );
            }
            let family = HandleFamily {
                name: name.clone(),
                type_id: type_id.clone(),
                is_send: *is_send,
                is_sync: *is_sync,
                needs_drop: *needs_drop,
                owner_type,
            };
            if handles.insert(name.clone(), family.clone()).is_some_and(|prev| prev != family) {
                return RefusalReason::InvalidResultAnnotation.err(
                    format!("handle {name} has incompatible Rust types"),
                    loc,
                    "assign a distinct name to each concrete Rust type",
                );
            }
            let handle_name = name.clone();
            if spec.driver == Driver::Owner {
                return Ok((
                    ReturnContract::Owner(FutureOutput::Open { handle: handle_name, fallible: error.is_some() }),
                    BorrowOrigin::None,
                ));
            }
            let ret = match error {
                Some(error_shape) => ReturnContract::ResultOpaqueHandle { handle_name, error_shape },
                None => ReturnContract::OpaqueHandle { handle_name },
            };
            Ok((ret, BorrowOrigin::None))
        }
        ResultAnnotation::Ordinary => match &ex.return_ty {
            ExtractedTy::Unit => Ok((ReturnContract::Unit, BorrowOrigin::None)),
            ExtractedTy::Scalar(s) => Ok((ReturnContract::Scalar(*s), BorrowOrigin::None)),
            ExtractedTy::Option(inner) => match inner.as_ref() {
                ExtractedTy::Scalar(
                    s @ (ScalarTy::Bool | ScalarTy::U8 | ScalarTy::U16 | ScalarTy::U32 | ScalarTy::Usize),
                ) => Ok((ReturnContract::OptionScalar(*s), BorrowOrigin::None)),
                ExtractedTy::Scalar(s) => bad_ret(
                    RefusalReason::UnsupportedReturnType,
                    format!("Option<{}> cannot use a signed absence code without losing values", s.rust_name()),
                    "return a tagged result or a bounded unsigned value",
                ),
                ExtractedTy::SharedByteSlice { .. } => bad_ret(
                    RefusalReason::AmbiguousBorrowOrigin,
                    format!("`{}` returns `Option<&[u8]>` with no checked borrow relation", spec.as_name),
                    "either annotate `result = \"prefix-of:<input>:<count>\"`, copy into owned bytes in Rust, or consume in Rust",
                ),
                other => bad_ret(
                    RefusalReason::UnsupportedReturnType,
                    format!("`{}` returns unsupported `Option<{other:?}>`", spec.as_name),
                    "convert optional structured values into a supported scalar, owned bytes, or opaque handle",
                ),
            },
            ExtractedTy::SharedByteSlice { .. } | ExtractedTy::SharedStr { .. } => bad_ret(
                RefusalReason::AmbiguousBorrowOrigin,
                format!("`{}` returns a borrowed slice ({:?}) with no validated owner relation", spec.as_name, ex.borrow_origin),
                "return an owned buffer (`Vec<u8>` / `String`), consume the slice in Rust, or declare a checked `prefix-of` relation",
            ),
            ExtractedTy::OwnedBytes => Ok((ReturnContract::OwnedBytes, BorrowOrigin::None)),
            ExtractedTy::OwnedString => Ok((ReturnContract::OwnedString, BorrowOrigin::None)),
            ExtractedTy::Result { ok, err } => {
                let error_shape = error_shape(err);
                match ok.as_ref() {
                    ExtractedTy::OwnedBytes => Ok((ReturnContract::ResultOwnedBytes { error_shape }, BorrowOrigin::None)),
                    ExtractedTy::OwnedString => Ok((ReturnContract::ResultOwnedString { error_shape }, BorrowOrigin::None)),
                    ExtractedTy::Scalar(s) => Ok((ReturnContract::ResultScalar { ok: *s, error_shape }, BorrowOrigin::None)),
                    other => bad_ret(
                        RefusalReason::UnsupportedReturnType,
                        format!("`{}` returns unsupported `Result<{other:?}, _>`", spec.as_name),
                        "return `Result<Vec<u8>, E>`, `Result<String, E>`, `Result<Scalar, E>`, or annotate `result = \"handle:<Name>\"`",
                    ),
                }
            }
            ExtractedTy::Future(_) => bad_ret(
                RefusalReason::UnsupportedAsync,
                format!("`{}` returns a Future", spec.as_name),
                "choose driver = \"owner\" for a freestanding, nonblocking, drop-safe future",
            ),
            ExtractedTy::Callback { description } => bad_ret(
                RefusalReason::CallbackNotAllowed,
                format!("`{}` returns a callback (`{description}`)", spec.as_name),
                "do not return raw closures across the Idris/Rust boundary",
            ),
            other => bad_ret(
                RefusalReason::UnsupportedReturnType,
                format!("`{}` returns unsupported type `{other:?}`", spec.as_name),
                "wrap opaque return values with `result = \"handle:<Name>\"` or return scalars / owned bytes",
            ),
        },
    }
}
