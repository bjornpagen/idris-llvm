// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use crate::MANIFEST_SCHEMA_VERSION;
use crate::ir::{AbiScalar, Effects, MemEffect, NativeOperand, NativeResult, NativeScalar, OwnershipMode};
use crate::refusal::{Refusal, RefusalReason};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Raw TOML surface parsed once at the manifest boundary.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawManifest {
    version: u32,
    module: String,
    #[serde(default)]
    package: Option<String>,
    /// Optional direct bitcode/object/archive artifact for direct file/crate imports.
    #[serde(default)]
    artifact: Option<String>,
    #[serde(default, rename = "import")]
    imports: Vec<RawImportSpec>,
    #[serde(default, rename = "direct")]
    direct: Vec<RawDirectImport>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawDirectImport {
    symbol: String,
    #[serde(rename = "as")]
    as_name: String,
    #[serde(default)]
    args: Vec<String>,
    #[serde(default = "default_unit")]
    ret: String,
    #[serde(default)]
    effects: Vec<String>,
    #[serde(default = "default_mem")]
    mem: String,
    #[serde(default)]
    allocates: bool,
}

fn default_unit() -> String {
    "unit".to_owned()
}

fn default_mem() -> String {
    "write".to_owned()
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

/// Validated direct file/crate import binding targeting a `.bc`, `.o`, or `lib*.a` symbol.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DirectImportSpec {
    pub symbol: String,
    pub as_name: String,
    pub operands: Vec<NativeOperand>,
    pub result: NativeResult,
    pub effects: Effects,
    pub mem_effect: MemEffect,
    pub allocates: bool,
}

/// Validated `RustImports.toml` manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Manifest {
    pub version: u32,
    pub module: String,
    pub package_name: String,
    pub artifact: Option<String>,
    pub imports: Vec<ImportSpec>,
    pub direct: Vec<DirectImportSpec>,
}

impl Manifest {
    pub fn parse_str(text: &str, source_label: &str) -> Result<Self, Refusal> {
        let raw: RawManifest = toml::from_str(text).map_err(|e| {
            Refusal::new(
                format!("invalid RustImports.toml syntax or unknown key: {e}"),
                source_label,
                RefusalReason::InvalidManifest,
                "check version, module, optional artifact, [[import]], and [[direct]] fields",
            )
        })?;

        if raw.version != MANIFEST_SCHEMA_VERSION {
            return RefusalReason::UnsupportedSchemaVersion.err(
                format!("manifest version {} is unsupported (expected {})", raw.version, MANIFEST_SCHEMA_VERSION),
                format!("{source_label}, version"),
                format!("set version = {MANIFEST_SCHEMA_VERSION} in RustImports.toml"),
            );
        }

        if raw.module.split('.').any(|s| !is_upper_ident(s)) {
            return RefusalReason::InvalidIdentifier.err(
                format!("invalid Idris module name `{}`", raw.module),
                format!("{source_label}, module"),
                "use a dot-separated CamelCase Idris module path such as `Rust.Search`",
            );
        }
        if raw.imports.is_empty() && raw.direct.is_empty() {
            return RefusalReason::InvalidManifest.err(
                "manifest declares zero [[import]] or [[direct]] entries",
                source_label,
                "add at least one [[import]] or [[direct]] selection",
            );
        }
        if !raw.direct.is_empty() && !raw.imports.is_empty() {
            return RefusalReason::InvalidManifest.err(
                "manifest cannot mix Cargo [[import]] and direct file/crate [[direct]] entries",
                source_label,
                "split Cargo-probed imports and direct bitcode/archive imports into separate manifests",
            );
        }

        let package_name = match raw.package {
            Some(p) => {
                if !ident(&p, u8::is_ascii_lowercase, |b| {
                    b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'-' || *b == b'_'
                }) {
                    return RefusalReason::InvalidIdentifier.err(
                        format!("invalid package name `{p}`"),
                        format!("{source_label}, package"),
                        "use a lowercase ASCII identifier with optional `-` or `_`",
                    );
                }
                p
            }
            None => raw
                .module
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_lowercase() } else { '-' })
                .collect(),
        };

        let mut seen_names = BTreeSet::new();
        let mut imports = Vec::with_capacity(raw.imports.len());
        for item in raw.imports {
            let loc = format!("{source_label}, import {}", item.as_name);
            if !ident(&item.as_name, u8::is_ascii_lowercase, is_ident_tail) {
                return RefusalReason::InvalidIdentifier.err(
                    format!("invalid Idris value identifier `{}`", item.as_name),
                    loc,
                    "use a lowercase ASCII identifier such as `findByte`",
                );
            }
            if !seen_names.insert(item.as_name.clone()) {
                return RefusalReason::DuplicateImportName.err(
                    format!("duplicate Idris import name `{}`", item.as_name),
                    loc,
                    "give every [[import]] entry a distinct `as` identifier",
                );
            }
            let segs: Vec<&str> = item.path.split("::").collect();
            if segs.len() < 2 || segs.iter().any(|s| !is_rust_ident(s)) {
                return RefusalReason::InvalidIdentifier.err(
                    format!("invalid public Rust path `{}`", item.path),
                    format!("{loc}, path"),
                    "provide a public crate-qualified Rust path such as `memchr::memchr` or `api::find`",
                );
            }
            let mut args = Vec::with_capacity(item.args.len());
            for (idx, a) in item.args.into_iter().enumerate() {
                match a {
                    RawGenericArg::Type { ty } => {
                        validate_rust_type_expr(&ty, &format!("{loc}, args[{}]", idx + 1))?;
                        args.push(GenericArgSpec::Type(ty));
                    }
                    RawGenericArg::Const { value } => args.push(GenericArgSpec::Const(value)),
                }
            }
            let self_type = item
                .self_type
                .map(|st| {
                    validate_rust_type_expr(&st.ty, &format!("{loc}, self"))?;
                    Ok::<_, Refusal>(st.ty)
                })
                .transpose()?;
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

        let mut direct = Vec::with_capacity(raw.direct.len());
        for item in raw.direct {
            let loc = format!("{source_label}, direct {}", item.as_name);
            if !ident(&item.as_name, u8::is_ascii_lowercase, is_ident_tail) {
                return RefusalReason::InvalidIdentifier.err(
                    format!("invalid Idris value identifier `{}`", item.as_name),
                    loc,
                    "use a lowercase ASCII identifier such as `fastHash`",
                );
            }
            if !seen_names.insert(item.as_name.clone()) {
                return RefusalReason::DuplicateImportName.err(
                    format!("duplicate Idris import name `{}`", item.as_name),
                    loc,
                    "give every [[direct]] entry a distinct `as` identifier",
                );
            }
            if item.symbol.is_empty()
                || item.symbol.starts_with("idris_rt_")
                || !item.symbol.bytes().all(|b| b.is_ascii_alphanumeric() || b"_.$".contains(&b))
            {
                return RefusalReason::InvalidIdentifier.err(
                    format!("invalid direct import symbol `{}`", item.symbol),
                    format!("{loc}, symbol"),
                    "provide a valid C/LLVM symbol not starting with reserved `idris_rt_`",
                );
            }
            let operands = item
                .args
                .iter()
                .map(|a| parse_direct_operand(a, &loc))
                .collect::<Result<Vec<_>, _>>()?;
            let result = parse_direct_result(&item.ret, &loc)?;
            let effects = parse_direct_effects(&item.effects, &loc)?;
            let mem_effect = parse_direct_mem(&item.mem, &loc)?;
            direct.push(DirectImportSpec {
                symbol: item.symbol,
                as_name: item.as_name,
                operands,
                result,
                effects,
                mem_effect,
                allocates: item.allocates,
            });
        }

        Ok(Self {
            version: raw.version,
            module: raw.module,
            package_name,
            artifact: raw.artifact,
            imports,
            direct,
        })
    }
}

fn parse_direct_scalar(name: &str) -> Option<NativeScalar> {
    use AbiScalar::*;
    match name {
        "bool" => Some(NativeScalar::Bool),
        "char" => Some(NativeScalar::Char),
        "u8" => Some(NativeScalar::Plain(U8)),
        "i8" => Some(NativeScalar::Plain(I8)),
        "u16" => Some(NativeScalar::Plain(U16)),
        "i16" => Some(NativeScalar::Plain(I16)),
        "u32" => Some(NativeScalar::Plain(U32)),
        "i32" => Some(NativeScalar::Plain(I32)),
        "u64" => Some(NativeScalar::Plain(U64)),
        "i64" => Some(NativeScalar::Plain(I64)),
        "f64" => Some(NativeScalar::Plain(F64)),
        "zext8" => Some(NativeScalar::ZeroExt8),
        "sext8" => Some(NativeScalar::SignExt8),
        "zext16" => Some(NativeScalar::ZeroExt16),
        "sext16" => Some(NativeScalar::SignExt16),
        "zext32" => Some(NativeScalar::ZeroExt32),
        "sext32" => Some(NativeScalar::SignExt32),
        _ => None,
    }
}

fn parse_direct_mode(s: &str, where_: &str) -> Result<OwnershipMode, Refusal> {
    match s {
        "borrow" => Ok(OwnershipMode::Borrow),
        "own" | "owned" => Ok(OwnershipMode::Owned),
        "unique" | "uniq" => Ok(OwnershipMode::Unique),
        other => RefusalReason::InvalidManifest.err(
            format!("unknown ownership mode `{other}`"),
            where_,
            "use `borrow`, `own`, or `unique`",
        ),
    }
}

fn parse_direct_operand(spec: &str, where_: &str) -> Result<NativeOperand, Refusal> {
    let (ty, mode) = match spec.split_once(':') {
        Some((t, m)) => (t, Some(parse_direct_mode(m, where_)?)),
        None => (spec, None),
    };
    if let Some(s) = parse_direct_scalar(ty) {
        if mode.is_some_and(|m| m != OwnershipMode::Borrow) {
            return RefusalReason::InvalidManifest.err(
                format!("scalar operand `{spec}` cannot carry owned/unique mode"),
                where_,
                "omit ownership mode or use `:borrow` for scalar values",
            );
        }
        return Ok(NativeOperand::Copy(s));
    }
    let m = mode.unwrap_or(OwnershipMode::Borrow);
    match ty {
        "slice" => Ok(NativeOperand::BorrowedSlice(m)),
        "str" => Ok(NativeOperand::Str(m)),
        "buffer" => Ok(NativeOperand::Buffer(m)),
        "big" => Ok(NativeOperand::Big(m)),
        "handle" => Ok(NativeOperand::PtrHandle(m)),
        other => RefusalReason::UnsupportedParamType.err(
            format!("unsupported direct operand type `{other}`"),
            where_,
            "use bool, char, u8..u64, i8..i64, f64, slice, str, buffer, big, or handle (with optional :borrow/:own/:unique)",
        ),
    }
}

fn parse_direct_result(spec: &str, where_: &str) -> Result<NativeResult, Refusal> {
    if spec == "unit" {
        return Ok(NativeResult::Unit);
    }
    if let Some(s) = parse_direct_scalar(spec) {
        return Ok(NativeResult::Scalar(s));
    }
    match spec {
        "str" => Ok(NativeResult::Str),
        "buffer" => Ok(NativeResult::Buffer),
        "big" => Ok(NativeResult::Big),
        "handle" => Ok(NativeResult::PtrHandle),
        other => RefusalReason::UnsupportedReturnType.err(
            format!("unsupported direct return type `{other}`"),
            where_,
            "use unit, bool, char, u8..u64, i8..i64, f64, str, buffer, big, or handle",
        ),
    }
}

fn parse_direct_effects(list: &[String], where_: &str) -> Result<Effects, Refusal> {
    let mut eff = Effects::PURE;
    for item in list {
        match item.as_str() {
            "io" => eff.io = true,
            "crash" => eff.crash = true,
            "diverge" => eff.diverge = true,
            "exit" => eff.exit = true,
            "wait" => eff.wait = true,
            other => {
                return RefusalReason::InvalidManifest.err(
                    format!("unknown effect `{other}`"),
                    where_,
                    "use any subset of `io`, `crash`, `diverge`, `exit`, `wait`",
                );
            }
        }
    }
    Ok(eff)
}

fn parse_direct_mem(spec: &str, where_: &str) -> Result<MemEffect, Refusal> {
    match spec {
        "none" => Ok(MemEffect::None),
        "read" => Ok(MemEffect::Read),
        "argmem" => Ok(MemEffect::ArgMemRead),
        "write" => Ok(MemEffect::Write),
        other => RefusalReason::InvalidManifest.err(
            format!("unknown mem effect `{other}`"),
            where_,
            "use `none`, `read`, `argmem`, or `write`",
        ),
    }
}

fn is_ident_tail(b: &u8) -> bool {
    b.is_ascii_alphanumeric() || *b == b'_'
}

fn ident(s: &str, head: fn(&u8) -> bool, tail: fn(&u8) -> bool) -> bool {
    s.as_bytes()
        .split_first()
        .is_some_and(|(h, t)| head(h) && t.iter().all(tail))
}

fn is_upper_ident(s: &str) -> bool {
    ident(s, u8::is_ascii_uppercase, is_ident_tail)
}

fn is_rust_ident(s: &str) -> bool {
    ident(s, |b| b.is_ascii_alphabetic() || *b == b'_', is_ident_tail)
}

fn validate_idris_type_ident(ident_str: &str, where_: &str) -> Result<(), Refusal> {
    if !is_upper_ident(ident_str) {
        return RefusalReason::InvalidIdentifier.err(
            format!("invalid Idris type/handle identifier `{ident_str}`"),
            where_,
            "use an uppercase ASCII CamelCase identifier such as `Matcher`",
        );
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
        return RefusalReason::InvalidIdentifier.err(
            format!("unsupported Rust type argument syntax `{ty}`"),
            where_,
            "supply a concrete Rust scalar or public type route such as `u32` or `api::Code`",
        );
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
            return RefusalReason::InvalidResultAnnotation.err(
                "positional parameter references are 1-based (`#1`, not `#0`)",
                where_,
                "replace `#0` with `#1` for the first formal parameter",
            );
        }
        return Ok(());
    }
    if !is_rust_ident(label) {
        return RefusalReason::InvalidResultAnnotation.err(
            format!("invalid parameter label `{label}` in result annotation"),
            where_,
            "use a formal Rust parameter identifier or 1-based `#1` position",
        );
    }
    Ok(())
}

fn parse_result_annotation(spec: &str, where_: &str) -> Result<ResultAnnotation, Refusal> {
    let parts: Vec<&str> = spec.split(':').collect();
    match parts.as_slice() {
        ["index-of", haystack] => {
            validate_label_token(haystack, where_)?;
            Ok(ResultAnnotation::IndexOf { haystack_label: (*haystack).to_owned() })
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
            Ok(ResultAnnotation::OwnedCopy { input_label: (*input).to_owned() })
        }
        ["handle", name] => {
            validate_idris_type_ident(name, where_)?;
            Ok(ResultAnnotation::Handle { name: (*name).to_owned() })
        }
        _ => RefusalReason::InvalidResultAnnotation.err(
            format!("unrecognized result annotation `{spec}`"),
            where_,
            "use `index-of:<label>`, `prefix-of:<input>:<count>`, `owned-copy:<input>`, `handle:<Name>`, or omit `result`",
        ),
    }
}
