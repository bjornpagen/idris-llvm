// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Typed JSON wire schema exchanged with the standalone `rustc_private` extractor process.
//!
//! The extractor runs in its own pinned host process (never linked into Idris or
//! target artifacts) and emits [`ProbeReport`] / [`WrapperVerifyReport`] JSON only
//! when `rustc` exits with success after full analysis and type-checking.

use crate::ir::ScalarTy;
use serde::{Deserialize, Serialize};

/// Request passed to the extractor via `R2I_EXTRACT_REQUEST` JSON file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProbeRequest {
    pub probe_crate: String,
    pub mode: ExtractMode,
    pub items: Vec<ProbeItemRequest>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExtractMode {
    ProbeCalls,
    VerifyWrappers,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProbeItemRequest {
    pub probe_fn: String,
    pub as_name: String,
    pub public_path: String,
}

/// Complete report emitted by the extractor on successful compilation of the probe crate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProbeReport {
    pub cpu: String,
    pub features: String,
    pub has_panic_impl: bool,
    pub rustc_version: String,
    pub target_llvm: String,
    pub target_data_layout: String,
    pub calls: Vec<ExtractedCall>,
}

/// One resolved, type-checked downstream Rust call extracted from `tcx.typeck`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExtractedCall {
    pub probe_fn: String,
    pub as_name: String,
    pub public_path: String,
    pub resolved_crate: String,
    /// Diagnostic-only display spelling from `tcx.def_path_str`. NEVER used for Rust codegen.
    pub diagnostic_def_path: String,
    /// Stable per-definition hash (`tcx.def_path_hash`), never a session-local `DefId`.
    pub def_path_hash: String,
    /// Present only after rustc matches the nameable owner type with the
    /// normalized successful output of the selected future.
    pub owner_type_id: Option<String>,
    pub is_unsafe: bool,
    pub params: Vec<ExtractedParam>,
    pub return_ty: ExtractedTy,
    pub borrow_origin: ExtractedLifetimeOrigin,
    pub abi: ExtractedAbi,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExtractedParam {
    pub index: usize,
    pub label: Option<String>,
    pub ty: ExtractedTy,
    /// True if the declared signature constrains this reference parameter to `'static`.
    pub requires_static: bool,
}

/// Normalized concrete Rust type shape classified by `rustc_middle::ty::Ty`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExtractedTy {
    Unit,
    Scalar(ScalarTy),
    SharedByteSlice {
        region_id: Option<String>,
    },
    MutByteSlice {
        region_id: Option<String>,
    },
    SharedStr {
        region_id: Option<String>,
    },
    OwnedBytes,
    OwnedString,
    Option(Box<ExtractedTy>),
    Result {
        ok: Box<ExtractedTy>,
        err: Box<ExtractedTy>,
    },
    /// Concrete opaque nominal type (ADT), optionally borrowed by shared or mutable ref.
    OpaqueAdt {
        crate_name: String,
        diagnostic_path: String,
        type_id: String,
        by_ref: Option<RefKind>,
        is_send: bool,
        is_sync: bool,
        needs_drop: bool,
    },
    /// Function pointer / closure / trait object — refused for one-way imports.
    Callback {
        description: String,
    },
    /// Output of the concrete future projected by rustc before erasure.
    Future(Box<ExtractedTy>),
    /// Any other type not in the supported transport vocabulary.
    Unsupported {
        description: String,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum RefKind {
    Shared,
    Mutable,
}

/// Lifetime relationship between output reference(s) and input reference parameter(s),
/// extracted directly from the declared binder regions before erasing regions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExtractedLifetimeOrigin {
    NoBorrowedOutput,
    SingleInput(usize),
    MultipleInputs(Vec<usize>),
    StaticOutput,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExtractedAbi {
    pub conv: String,
    pub fixed_c: bool,
    pub can_unwind: bool,
    pub fixed_count: usize,
    pub args: Vec<ExtractedArgAbi>,
    pub ret: ExtractedArgAbi,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Extension {
    None,
    Sign,
    Zero,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Passing {
    Unit,
    Direct(ScalarTy, Extension),
    ConstBytes,
    MutBytes,
    ConstVoid,
    MutVoid,
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExtractedArgAbi {
    pub passing: Passing,
    pub ty_display: String,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub backend_repr: String,
    pub pass_mode: String,
}

/// Wrapper ABI verification report collected by compiling the generated wrapper crate itself.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WrapperVerifyReport {
    pub cpu: String,
    pub features: String,
    pub rustc_version: String,
    pub target_llvm: String,
    pub target_data_layout: String,
    pub wrappers: Vec<WrapperAbiEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WrapperAbiEntry {
    pub symbol_name: String,
    pub abi: ExtractedAbi,
}
