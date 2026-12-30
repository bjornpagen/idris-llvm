// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use serde::{Deserialize, Serialize};
use std::fmt;

/// Closed enumeration of every refusal reason produced by Rust2Idris.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RefusalReason {
    InvalidManifest,
    UnsupportedSchemaVersion,
    DuplicateImportName,
    InvalidIdentifier,
    InvalidResultAnnotation,
    MissingParamLabel,
    RustcRejected { code: Option<String> },
    UnsupportedParamType,
    UnsupportedReturnType,
    AmbiguousBorrowOrigin,
    StaticBorrowRequired,
    UnprovenMutableExclusivity,
    UnsupportedAsync,
    CallbackNotAllowed,
    AbiMismatch,
    TargetMismatch,
    ToolchainMismatch,
    BuildFailed,
}

impl fmt::Display for RefusalReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RustcRejected { code: Some(c) } => write!(f, "RustcRejected({c})"),
            Self::RustcRejected { code: None } => f.write_str("RustcRejected"),
            other => write!(f, "{other:?}"),
        }
    }
}

impl RefusalReason {
    pub fn err<T>(
        self,
        what: impl Into<String>,
        where_: impl Into<String>,
        guidance: impl Into<String>,
    ) -> Result<T, Refusal> {
        Err(Refusal::new(what, where_, self, guidance))
    }

    pub fn io(
        self,
        where_: &'static str,
        guidance: &'static str,
    ) -> impl Fn(std::io::Error) -> Refusal {
        move |e| Refusal::new(e.to_string(), where_, self.clone(), guidance)
    }
}

/// Structured 4-field refusal required across every boundary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Refusal {
    pub what: String,
    pub where_: String,
    pub why: RefusalReason,
    pub guidance: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

impl Refusal {
    pub fn new(
        what: impl Into<String>,
        where_: impl Into<String>,
        why: RefusalReason,
        guidance: impl Into<String>,
    ) -> Self {
        Self {
            what: what.into(),
            where_: where_.into(),
            why,
            guidance: guidance.into(),
            notes: Vec::new(),
        }
    }

    pub fn with_notes(mut self, notes: Vec<String>) -> Self {
        self.notes = notes;
        self
    }

    pub fn render(&self) -> String {
        let mut out = format!(
            "what      {}\nwhere     {}\nwhy       {}\nguidance  {}",
            self.what, self.where_, self.why, self.guidance
        );
        for note in &self.notes {
            out.push_str("\nnote      ");
            out.push_str(note);
        }
        out
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.render())
    }
}

impl std::error::Error for Refusal {}
