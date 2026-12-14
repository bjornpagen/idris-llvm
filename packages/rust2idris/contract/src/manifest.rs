// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use crate::MANIFEST_SCHEMA_VERSION;
use crate::refusal::{Refusal, RefusalReason};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::path::Path;

/// Raw TOML surface parsed once at the manifest boundary.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawManifest {
    version: u32,
    module: String,
    #[serde(default)]
    package: Option<String>,
    #[serde(default, rename = "import")]
    imports: Vec<RawImportSpec>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawImportSpec {
    path: String,
    #[serde(rename = "as")]
    as_name: String,
    #[serde(default)]
    args: Vec<RawGenericArg>,
    #[serde(default, rename = "self")]
    self_type: Option<RawTypeArg>,
    #[serde(default)]
    result: Option<String>,
    #[serde(default)]
    handle: Option<String>,
    #[serde(default)]
    driver: Driver,
}

/// Choosing the owner driver attests that polling is nonblocking and drop
/// retires all external loans. Rust's Future bound alone cannot prove this.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Driver {
    #[default]
    Direct,
    Owner,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawTypeArg {
    #[serde(rename = "type")]
    ty: String,
}

#[derive(Debug, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum RawGenericArg {
    Type {
        #[serde(rename = "type")]
        ty: String,
    },
    Const {
        #[serde(rename = "const")]
        value: u64,
    },
}

/// Ordered non-lifetime generic argument supplied for an import selection.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum GenericArgSpec {
    Type(String),
    Const(u64),
}

/// Render the same Rust item for the resolving probe and the emitted call.
pub fn rust_item(path: &str, owner: Option<&str>, args: &[GenericArgSpec]) -> String {
    let mut item = match (owner, path.rsplit_once("::")) {
        (Some(ty), Some((iface, method))) => format!("<{ty} as {iface}>::{method}"),
        _ => path.to_owned(),
    };
    if !args.is_empty() {
        let params: Vec<_> = args.iter().map(|arg| match arg {
            GenericArgSpec::Type(t) => t.clone(),
            GenericArgSpec::Const(n) => n.to_string(),
        }).collect();
        item.push_str(&format!("::<{}>", params.join(", ")));
    }
    item
}

/// Parsed result annotation before formal parameter labels are bound to indices.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ResultAnnotation {
    Ordinary,
    /// `index-of:<label>` where `<label>` is a formal parameter name or `#1`-based index.
    IndexOf {
        haystack_label: String,
    },
    /// `prefix-of:<input_label>:<count_label>`.
    PrefixOf {
        input_label: String,
        count_label: String,
    },
    /// `owned-copy:<mut_slice_label>` — explicit owned copy over an `&mut [u8]` callee.
    OwnedCopy {
        input_label: String,
    },
    /// `handle:<HandleName>` — constructor returning an opaque Rust-owned handle (or Result of one).
    Handle {
        name: String,
    },
}

/// Validated single import request from `RustImports.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImportSpec {
    pub driver: Driver,
    pub path: String,
    pub as_name: String,
    pub args: Vec<GenericArgSpec>,
    pub self_type: Option<String>,
    pub result: ResultAnnotation,
    /// Opaque family for a method borrowing one registered receiver.
    pub handle: Option<String>,
}

/// Validated `RustImports.toml` manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Manifest {
    pub version: u32,
    pub module: String,
    pub package_name: String,
    pub imports: Vec<ImportSpec>,
}

impl Manifest {
    pub fn from_file(path: &Path) -> Result<Self, Refusal> {
        let text = std::fs::read_to_string(path).map_err(|e| {
            Refusal::new(
                format!("cannot read manifest: {e}"),
                path.display().to_string(),
                RefusalReason::InvalidManifest,
                "provide a readable RustImports.toml beside Cargo.toml",
            )
        })?;
        Self::parse_str(&text, &path.display().to_string())
    }

    pub fn parse_str(text: &str, source_label: &str) -> Result<Self, Refusal> {
        let raw: RawManifest = toml::from_str(text).map_err(|e| {
            Refusal::new(
                format!("invalid RustImports.toml syntax or unknown key: {e}"),
                source_label,
                RefusalReason::InvalidManifest,
                "check version, module, and [[import]] fields (path, as, args, self, result, handle, driver)",
            )
        })?;

        if raw.version != MANIFEST_SCHEMA_VERSION {
            return Err(Refusal::new(
                format!(
                    "manifest version {} is unsupported (expected {})",
                    raw.version, MANIFEST_SCHEMA_VERSION
                ),
                format!("{source_label}, version"),
                RefusalReason::UnsupportedSchemaVersion,
                format!("set version = {MANIFEST_SCHEMA_VERSION} in RustImports.toml"),
            ));
        }

        validate_idris_module(&raw.module, source_label)?;
        if raw.imports.is_empty() {
            return Err(Refusal::new(
                "manifest declares zero [[import]] entries",
                source_label,
                RefusalReason::InvalidManifest,
                "add at least one [[import]] selection with path and as",
            ));
        }

        let package_name = match raw.package {
            Some(p) => {
                validate_pkg_name(&p, source_label)?;
                p
            }
            None => default_package_name(&raw.module),
        };

        let mut seen_names = BTreeSet::new();
        let mut imports = Vec::with_capacity(raw.imports.len());
        for item in raw.imports {
            let loc = format!("{source_label}, import {}", item.as_name);
            validate_idris_ident(&item.as_name, &loc)?;
            if !seen_names.insert(item.as_name.clone()) {
                return Err(Refusal::new(
                    format!("duplicate Idris import name `{}`", item.as_name),
                    loc,
                    RefusalReason::DuplicateImportName,
                    "give every [[import]] entry a distinct `as` identifier",
                ));
            }
            validate_rust_path(&item.path, &loc)?;
            let mut args = Vec::with_capacity(item.args.len());
            for (idx, a) in item.args.into_iter().enumerate() {
                match a {
                    RawGenericArg::Type { ty } => {
                        validate_rust_type_expr(&ty, &format!("{loc}, args[{}]", idx + 1))?;
                        args.push(GenericArgSpec::Type(ty));
                    }
                    RawGenericArg::Const { value } => {
                        args.push(GenericArgSpec::Const(value));
                    }
                }
            }
            let self_type = match item.self_type {
                Some(st) => {
                    validate_rust_type_expr(&st.ty, &format!("{loc}, self"))?;
                    Some(st.ty)
                }
                None => None,
            };
            let result = match item.result.as_deref() {
                None => ResultAnnotation::Ordinary,
                Some(r) => parse_result_annotation(r, &format!("{loc}, result"))?,
            };
            if let Some(ref h) = item.handle {
                validate_idris_type_ident(h, &format!("{loc}, handle"))?;
            }
            imports.push(ImportSpec {
                driver: item.driver,
                path: item.path,
                as_name: item.as_name,
                args,
                self_type,
                result,
                handle: item.handle,
            });
        }

        Ok(Self {
            version: raw.version,
            module: raw.module,
            package_name,
            imports,
        })
    }

    /// Root Cargo dependency alias (first path segment) required by each import.
    pub fn dependency_aliases(&self) -> BTreeSet<String> {
        self.imports
            .iter()
            .filter_map(|i| i.path.split("::").next().map(str::to_owned))
            .collect()
    }
}

fn default_package_name(module: &str) -> String {
    module
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() {
                c.to_ascii_lowercase()
            } else {
                '-'
            }
        })
        .collect()
}

fn validate_pkg_name(name: &str, where_: &str) -> Result<(), Refusal> {
    if name.is_empty()
        || !name
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '_')
        || !name.chars().next().is_some_and(|c| c.is_ascii_lowercase())
    {
        return Err(Refusal::new(
            format!("invalid package name `{name}`"),
            format!("{where_}, package"),
            RefusalReason::InvalidIdentifier,
            "use a lowercase ASCII identifier with optional `-` or `_`",
        ));
    }
    Ok(())
}

fn validate_idris_module(module: &str, where_: &str) -> Result<(), Refusal> {
    let segs: Vec<&str> = module.split('.').collect();
    if segs.is_empty() || segs.iter().any(|s| !is_upper_ident(s)) {
        return Err(Refusal::new(
            format!("invalid Idris module name `{module}`"),
            format!("{where_}, module"),
            RefusalReason::InvalidIdentifier,
            "use a dot-separated CamelCase Idris module path such as `Rust.Search`",
        ));
    }
    Ok(())
}

fn validate_idris_ident(ident: &str, where_: &str) -> Result<(), Refusal> {
    let mut chars = ident.chars();
    let ok = chars.next().is_some_and(|c| c.is_ascii_lowercase())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !ok {
        return Err(Refusal::new(
            format!("invalid Idris value identifier `{ident}`"),
            where_,
            RefusalReason::InvalidIdentifier,
            "use a lowercase ASCII identifier such as `findByte`",
        ));
    }
    Ok(())
}

fn validate_idris_type_ident(ident: &str, where_: &str) -> Result<(), Refusal> {
    if !is_upper_ident(ident) {
        return Err(Refusal::new(
            format!("invalid Idris type/handle identifier `{ident}`"),
            where_,
            RefusalReason::InvalidIdentifier,
            "use an uppercase ASCII CamelCase identifier such as `Matcher`",
        ));
    }
    Ok(())
}

fn is_upper_ident(s: &str) -> bool {
    let mut chars = s.chars();
    chars.next().is_some_and(|c| c.is_ascii_uppercase())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn validate_rust_ident(s: &str) -> bool {
    let mut chars = s.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn validate_rust_path(path: &str, where_: &str) -> Result<(), Refusal> {
    let segs: Vec<&str> = path.split("::").collect();
    if segs.len() < 2 || segs.iter().any(|s| !validate_rust_ident(s)) {
        return Err(Refusal::new(
            format!("invalid public Rust path `{path}`"),
            format!("{where_}, path"),
            RefusalReason::InvalidIdentifier,
            "provide a public crate-qualified Rust path such as `memchr::memchr` or `api::find`",
        ));
    }
    Ok(())
}

fn validate_rust_type_expr(ty: &str, where_: &str) -> Result<(), Refusal> {
    // Allow scalars, public routes, and simple generic type applications (e.g. `u32`, `api::Code`, `Vec<u8>`).
    // Reject arbitrary Rust expressions, semicolons, braces, closures, or unsafe tokens.
    let trimmed = ty.trim();
    if trimmed.is_empty()
        || !trimmed.chars().all(|c| {
            c.is_ascii_alphanumeric()
                || matches!(c, '_' | ':' | '<' | '>' | ',' | ' ' | '[' | ']' | '&')
        })
        || trimmed.contains(";;")
    {
        return Err(Refusal::new(
            format!("unsupported Rust type argument syntax `{ty}`"),
            where_,
            RefusalReason::InvalidIdentifier,
            "supply a concrete Rust scalar or public type route such as `u32` or `api::Code`",
        ));
    }
    Ok(())
}

fn validate_label_token(label: &str, where_: &str) -> Result<(), Refusal> {
    if let Some(num) = label.strip_prefix('#') {
        let n: usize = num.parse().map_err(|_| {
            Refusal::new(
                format!("invalid positional parameter reference `{label}`"),
                where_,
                RefusalReason::InvalidResultAnnotation,
                "use a 1-based positional reference `#1`, `#2`, ... or a formal parameter name",
            )
        })?;
        if n == 0 {
            return Err(Refusal::new(
                "positional parameter references are 1-based (`#1`, not `#0`)",
                where_,
                RefusalReason::InvalidResultAnnotation,
                "replace `#0` with `#1` for the first formal parameter",
            ));
        }
        return Ok(());
    }
    if !validate_rust_ident(label) {
        return Err(Refusal::new(
            format!("invalid parameter label `{label}` in result annotation"),
            where_,
            RefusalReason::InvalidResultAnnotation,
            "use a formal Rust parameter identifier or 1-based `#1` position",
        ));
    }
    Ok(())
}

fn parse_result_annotation(spec: &str, where_: &str) -> Result<ResultAnnotation, Refusal> {
    let parts: Vec<&str> = spec.split(':').collect();
    match parts.as_slice() {
        ["index-of", haystack] => {
            validate_label_token(haystack, where_)?;
            Ok(ResultAnnotation::IndexOf {
                haystack_label: (*haystack).to_owned(),
            })
        }
        ["prefix-of", input, count] => {
            validate_label_token(input, where_)?;
            validate_label_token(count, where_)?;
            Ok(ResultAnnotation::PrefixOf {
                input_label: (*input).to_owned(),
                count_label: (*count).to_owned(),
            })
        }
        ["owned-copy", input] => {
            validate_label_token(input, where_)?;
            Ok(ResultAnnotation::OwnedCopy {
                input_label: (*input).to_owned(),
            })
        }
        ["handle", name] => {
            validate_idris_type_ident(name, where_)?;
            Ok(ResultAnnotation::Handle {
                name: (*name).to_owned(),
            })
        }
        _ => Err(Refusal::new(
            format!("unrecognized result annotation `{spec}`"),
            where_,
            RefusalReason::InvalidResultAnnotation,
            "use `index-of:<label>`, `prefix-of:<input>:<count>`, `owned-copy:<input>`, `handle:<Name>`, or omit `result`",
        )),
    }
}
