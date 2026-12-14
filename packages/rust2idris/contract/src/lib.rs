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

pub const CONTRACT_SCHEMA_VERSION: u32 = 8;
pub const MANIFEST_SCHEMA_VERSION: u32 = 1;
pub const PINNED_RUSTC_CHANNEL: &str = "nightly-2026-10-09";
pub const PINNED_RUSTC_COMMIT: &str = include_str!("../../rustc-commit").trim_ascii();
pub const NATIVE_BUFFER_HEADER_BYTES: u64 = 8;

pub use extract_wire::{
    Extension, ExtractedAbi, ExtractedArgAbi, ExtractedCall, ExtractedLifetimeOrigin,
    ExtractedParam, ExtractedTy, Passing, ProbeReport, ProbeRequest, WrapperAbiEntry,
    WrapperVerifyReport,
};
pub use ir::{
    AbiScalar, BorrowOrigin, ContractReceipt, EffectProfile, ErrorShape, FrameObservation,
    FutureOutput, HandleFamily, HostKind, MemAccess, NativeDescriptor, NativeOperand, NativeResult,
    NativeScalar, ParamContract, ReturnContract, ScalarTy, SealedContract, TargetProfile,
    VerifiedOperation, sha256_bytes, sha256_str,
};
pub use manifest::{GenericArgSpec, ImportSpec, Manifest, ResultAnnotation};
pub use refusal::{Refusal, RefusalReason};
