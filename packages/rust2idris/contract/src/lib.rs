// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Single checked semantic contract for Rust2Idris.
//!
//! All downstream generators (Rust wrappers, Idris public/private modules,
//! stock Chez package metadata, and native `idris-llvm` sealed descriptors)
//! consume only [`SealedContract`] values verified against an actual
//! downstream `rustc` compilation.

pub mod extract_wire;
pub mod ir;
pub mod manifest;
pub mod native;
pub mod refusal;
pub mod runtime_catalog;

pub const CONTRACT_SCHEMA_VERSION: u32 = 14;
pub const MANIFEST_SCHEMA_VERSION: u32 = 1;
pub const PINNED_RUSTC_CHANNEL: &str = "nightly-2027-01-01";
pub const PINNED_RUSTC_COMMIT: &str = include_str!("../../rustc-commit").trim_ascii();

pub use extract_wire::{
    Extension, ExtractedAbi, ExtractedArgAbi, ExtractedCall, ExtractedLifetimeOrigin,
    ExtractedParam, ExtractedTy, Passing, ProbeReport, ProbeRequest, WrapperAbiEntry,
    WrapperVerifyReport,
};
pub use ir::{
    AbiScalar, BorrowOrigin, ContractReceipt, Effects, ErrorShape, FrameObservation, FutureOutput,
    HandleFamily, HostKind, MemEffect, NativeDescriptor, NativeOperand, NativeResult, NativeScalar,
    OwnershipMode, ParamContract, ReturnContract, ScalarTy, SealedContract, TargetProfile,
    VerifiedOperation, is_wasm64_target, sha256_bytes, sha256_str,
};
pub use manifest::{
    DirectImportSpec, GenericArgSpec, ImportSpec, Manifest, ResultAnnotation,
};
pub use native::{
    PackageKind, R2I_MAGIC, R2I_VERSION, R2iPackage, decode_imports, encode_imports,
    is_valid_artifact_basename, target_matches,
};
pub use refusal::{Refusal, RefusalReason};
