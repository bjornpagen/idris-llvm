// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Rust code generator producing one checked slice/handle core plus thin
//! host-specific adapters for stock Idris 2 on Chez (`cdylib`) and native
//! `idris-llvm` (`rlib` leaf + single top-level `staticlib`).

use r2i_contract::{
    GenericArgSpec, HandleAccess, HandleFamily, NATIVE_BUFFER_HEADER_BYTES, ParamContract,
    Refusal, ReturnContract, ScalarTy, SealedContract, VerifiedOperation,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct GeneratedRustCrate {
    pub cargo_toml: String,
    pub core_rs: String,
    pub adapter_rs: String,
    pub lib_rs: String,
    pub crate_name: String,
    pub lib_stem: String,
}

/// True when the entire contract uses only `core`-compatible scalars and shared
/// byte slices, requiring zero `std` allocation or panic machinery in native leaves.
pub fn contract_supports_no_std(contract: &SealedContract) -> bool {
    if !contract.handles.is_empty() {
        return false;
    }
    contract.operations.iter().all(|op| {
        let params_ok = op.params.iter().all(|p| {
            matches!(
                p,
                ParamContract::Scalar { .. } | ParamContract::SharedByteSlice { .. }
            )
        });
        let ret_ok = matches!(
            op.returns,
            ReturnContract::Unit
                | ReturnContract::Scalar(_)
                | ReturnContract::OptionScalar(_)
                | ReturnContract::OptionIndex { .. }
                | ReturnContract::OptionPrefix { .. }
        );
        params_ok && ret_ok
    })
}

pub fn contract_needs_owned_result_runtime(contract: &SealedContract) -> bool {
    contract.operations.iter().any(|op| {
        matches!(
            op.returns,
            ReturnContract::OwnedCopyBytes { .. }
                | ReturnContract::OwnedBytes
                | ReturnContract::OwnedString
                | ReturnContract::ResultOwnedBytes { .. }
                | ReturnContract::ResultOwnedString { .. }
                | ReturnContract::ResultScalar { .. }
                | ReturnContract::OpaqueHandle { .. }
                | ReturnContract::ResultOpaqueHandle { .. }
        )
    })
}

fn sanitize_crate_ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert_str(0, "r2i_");
    }
    out
}

fn format_deps_toml(dep_entries: &BTreeMap<String, toml::Value>, consumer_dir: &Path) -> String {
    let mut table = toml::map::Map::new();
    for (alias, val) in dep_entries {
        let mut cloned = val.clone();
        if let Some(t) = cloned.as_table_mut()
            && let Some(p) = t.get("path").and_then(|v| v.as_str()).map(str::to_owned)
        {
            let abs = std::fs::canonicalize(consumer_dir.join(&p))
                .unwrap_or_else(|_| consumer_dir.join(&p));
            t.insert(
                "path".to_owned(),
                toml::Value::String(abs.to_string_lossy().into_owned()),
            );
        }
        table.insert(alias.clone(), cloned);
    }
    toml::to_string(&toml::Value::Table(table)).unwrap_or_default()
}

fn call_expr(op: &VerifiedOperation) -> String {
    let suffix = if op.generic_args.is_empty() {
        String::new()
    } else {
        let items: Vec<String> = op
            .generic_args
            .iter()
            .map(|a| match a {
                GenericArgSpec::Type(t) => t.clone(),
                GenericArgSpec::Const(n) => n.to_string(),
            })
            .collect();
        format!("::<{}>", items.join(", "))
    };
    if let Some(ref st) = op.self_type
        && let Some((tr, meth)) = op.public_path.rsplit_once("::")
    {
        return format!("<{st} as {tr}>::{meth}{suffix}");
    }
    format!("{}{suffix}", op.public_path)
}

fn handle_type_tag(def_path_hash: &str) -> u64 {
    let digest = r2i_contract::sha256_str(def_path_hash);
    u64::from_str_radix(&digest[..16], 16).unwrap_or(0x5232_4948_414e_444c)
}

fn contract_prefix_u64(contract: &SealedContract) -> u64 {
    u64::from_str_radix(&contract.contract_sha256[..16], 16).unwrap_or(0)
}

/// Generate the Stock Idris 2 on Chez `cdylib` Rust wrapper crate.
pub fn generate_chez_crate(
    contract: &SealedContract,
    dep_entries: &BTreeMap<String, toml::Value>,
    consumer_dir: &Path,
) -> Result<GeneratedRustCrate, Refusal> {
    let stem = format!("{}_r2i", sanitize_crate_ident(&contract.package_name));
    let deps = format_deps_toml(dep_entries, consumer_dir);
    let cargo_toml = format!(
        "[package]\nname = \"{stem}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nname = \"{stem}\"\ncrate-type = [\"cdylib\"]\n\n[dependencies]\n{deps}\n\n[profile.release]\npanic = \"abort\"\ncodegen-units = 1\n"
    );
    let core_rs = emit_common_core(contract, false);
    let adapter_rs = emit_adapter(contract, AdapterTarget::Chez);
    let lib_rs = format!(
        "// Generated by rust2idris (contract {})\nmod r2i_core;\nmod adapter;\npub use adapter::*;\n",
        contract.contract_sha256
    );
    Ok(GeneratedRustCrate {
        cargo_toml,
        core_rs,
        adapter_rs,
        lib_rs,
        crate_name: stem.clone(),
        lib_stem: stem,
    })
}

/// Generate the Native `idris-llvm` leaf `rlib` crate (NEVER defines `#[panic_handler]`).
pub fn generate_native_leaf_crate(
    contract: &SealedContract,
    dep_entries: &BTreeMap<String, toml::Value>,
    consumer_dir: &Path,
) -> Result<GeneratedRustCrate, Refusal> {
    let no_std = contract_supports_no_std(contract);
    let stem = format!("{}_r2i_leaf", sanitize_crate_ident(&contract.package_name));
    let deps = format_deps_toml(dep_entries, consumer_dir);
    let cargo_toml = format!(
        "[package]\nname = \"{stem}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nname = \"{stem}\"\ncrate-type = [\"rlib\"]\n\n[dependencies]\n{deps}\n\n[profile.release]\npanic = \"abort\"\ncodegen-units = 1\n"
    );
    let core_rs = emit_common_core(contract, no_std);
    let adapter_rs = emit_adapter(contract, AdapterTarget::Native { no_std });
    let no_std_attr = if no_std { "#![no_std]\n" } else { "" };
    let lib_rs = format!(
        "{no_std_attr}// Generated native leaf by rust2idris (contract {})\n// Leaf crates never define #[panic_handler].\nmod r2i_core;\nmod adapter;\npub use adapter::*;\n",
        contract.contract_sha256
    );
    Ok(GeneratedRustCrate {
        cargo_toml,
        core_rs,
        adapter_rs,
        lib_rs,
        crate_name: stem.clone(),
        lib_stem: stem,
    })
}

/// Generate the single top-level native `staticlib` composition crate that re-exports
/// the leaf crate and provides the sole `#[panic_handler]` when `#![no_std]`.
pub fn generate_native_staticlib_crate(
    contract: &SealedContract,
    leaf_crate_name: &str,
    leaf_path: &Path,
    no_std_panic_handler: bool,
) -> Result<GeneratedRustCrate, Refusal> {
    let stem = format!("{}_r2i_native", sanitize_crate_ident(&contract.package_name));
    let abs_leaf = std::fs::canonicalize(leaf_path).unwrap_or_else(|_| leaf_path.to_path_buf());
    let cargo_toml = format!(
        "[package]\nname = \"{stem}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nname = \"{stem}\"\ncrate-type = [\"staticlib\"]\n\n[dependencies]\n{leaf_crate_name} = {{ path = \"{}\" }}\n\n[profile.release]\npanic = \"abort\"\ncodegen-units = 1\n",
        abs_leaf.display()
    );
    let mut lib_rs = String::new();
    if no_std_panic_handler {
        lib_rs.push_str("#![no_std]\n");
    }
    let _ = writeln!(
        &mut lib_rs,
        "// Top-level native staticlib composition unit (contract {})",
        contract.contract_sha256
    );
    let _ = writeln!(&mut lib_rs, "pub use {leaf_crate_name}::*;");
    if no_std_panic_handler {
        lib_rs.push_str(
            "\nunsafe extern \"C\" {\n    fn abort() -> !;\n}\n\n#[panic_handler]\nfn r2i_panic(_info: &core::panic::PanicInfo<'_>) -> ! {\n    unsafe { abort() }\n}\n",
        );
    }
    Ok(GeneratedRustCrate {
        cargo_toml,
        core_rs: String::new(),
        adapter_rs: String::new(),
        lib_rs,
        crate_name: stem.clone(),
        lib_stem: stem,
    })
}

#[derive(Clone, Copy)]
enum AdapterTarget {
    Chez,
    Native { no_std: bool },
}

fn emit_common_core(contract: &SealedContract, no_std: bool) -> String {
    let mut s = String::new();
    s.push_str("// Shared checked Rust core consuming real Rust slices and handles.\n");
    s.push_str("const _: () = assert!(usize::BITS == 64);\n\n");

    let needs_res = contract_needs_owned_result_runtime(contract);
    if needs_res && !no_std {
        s.push_str(
            r#"#[repr(C)]
pub(crate) struct R2iHandleHeader {
    pub(crate) data: *mut core::ffi::c_void,
    pub(crate) drop_fn: unsafe fn(*mut core::ffi::c_void),
    pub(crate) type_tag: u64,
}

unsafe fn drop_typed<T>(raw: *mut core::ffi::c_void) {
    if !raw.is_null() {
        unsafe { drop(Box::from_raw(raw as *mut T)); }
    }
}

#[allow(dead_code)]
pub(crate) fn wrap_handle<T>(val: T, type_tag: u64) -> *mut core::ffi::c_void {
    let inner = Box::into_raw(Box::new(val)) as *mut core::ffi::c_void;
    let hdr = Box::new(R2iHandleHeader {
        data: inner,
        drop_fn: drop_typed::<T>,
        type_tag,
    });
    Box::into_raw(hdr) as *mut core::ffi::c_void
}

#[allow(dead_code)]
pub(crate) unsafe fn with_handle_ref<T, R>(
    raw: *const core::ffi::c_void,
    expected_tag: u64,
    f: impl FnOnce(&T) -> R,
) -> Option<R> {
    if raw.is_null() {
        return None;
    }
    let hdr = unsafe { &*(raw as *const R2iHandleHeader) };
    if hdr.type_tag != expected_tag || hdr.data.is_null() {
        return None;
    }
    let inner = unsafe { &*(hdr.data as *const T) };
    Some(f(inner))
}

#[allow(dead_code)]
pub(crate) unsafe fn take_handle_owned<T>(
    raw: *mut core::ffi::c_void,
    expected_tag: u64,
) -> Option<T> {
    if raw.is_null() {
        return None;
    }
    let hdr = unsafe { Box::from_raw(raw as *mut R2iHandleHeader) };
    if hdr.type_tag != expected_tag || hdr.data.is_null() {
        // Put back to avoid double-free on tag mismatch, caller receives None.
        let _ = Box::into_raw(hdr);
        return None;
    }
    let val = unsafe { *Box::from_raw(hdr.data as *mut T) };
    Some(val)
}

#[allow(dead_code)]
pub(crate) unsafe fn drop_handle(raw: *mut core::ffi::c_void, expected_tag: u64) -> i64 {
    if raw.is_null() {
        return -2;
    }
    let hdr = unsafe { Box::from_raw(raw as *mut R2iHandleHeader) };
    if hdr.type_tag != expected_tag {
        let _ = Box::into_raw(hdr);
        return -2;
    }
    unsafe { (hdr.drop_fn)(hdr.data) };
    0
}

pub(crate) struct R2iOwnedResult {
    pub(crate) status: i64,
    pub(crate) bytes: Vec<u8>,
    pub(crate) scalar_i64: i64,
    pub(crate) handle: *mut core::ffi::c_void,
}

impl R2iOwnedResult {
    #[allow(dead_code)]
    pub(crate) fn ok_bytes(bytes: Vec<u8>) -> *mut Self {
        Box::into_raw(Box::new(Self {
            status: 0,
            bytes,
            scalar_i64: 0,
            handle: core::ptr::null_mut(),
        }))
    }

    #[allow(dead_code)]
    pub(crate) fn ok_scalar(scalar_i64: i64) -> *mut Self {
        Box::into_raw(Box::new(Self {
            status: 0,
            bytes: Vec::new(),
            scalar_i64,
            handle: core::ptr::null_mut(),
        }))
    }

    #[allow(dead_code)]
    pub(crate) fn ok_handle(handle: *mut core::ffi::c_void) -> *mut Self {
        Box::into_raw(Box::new(Self {
            status: 0,
            bytes: Vec::new(),
            scalar_i64: 0,
            handle,
        }))
    }

    #[allow(dead_code)]
    pub(crate) fn err_msg(msg: String) -> *mut Self {
        Box::into_raw(Box::new(Self {
            status: 1,
            bytes: msg.into_bytes(),
            scalar_i64: 0,
            handle: core::ptr::null_mut(),
        }))
    }

    #[allow(dead_code)]
    pub(crate) fn contract_err() -> *mut Self {
        Box::into_raw(Box::new(Self {
            status: -2,
            bytes: Vec::new(),
            scalar_i64: 0,
            handle: core::ptr::null_mut(),
        }))
    }
}

"#,
        );
    }

    for op in &contract.operations {
        emit_core_fn(&mut s, op);
    }
    s
}

fn emit_core_fn(out: &mut String, op: &VerifiedOperation) {
    let mut sig_params = Vec::new();
    let mut call_args = Vec::new();
    let mut handle_wrappers: Vec<(usize, String, String, HandleAccess)> = Vec::new();

    for p in &op.params {
        let pname = format!("p{}", p.index());
        match p {
            ParamContract::Scalar { ty, .. } => {
                sig_params.push(format!("{pname}: {}", ty.rust_name()));
                call_args.push(pname);
            }
            ParamContract::SharedByteSlice { .. } => {
                sig_params.push(format!("{pname}: &[u8]"));
                call_args.push(pname);
            }
            ParamContract::SharedStr { .. } => {
                sig_params.push(format!("{pname}: &str"));
                call_args.push(pname);
            }
            ParamContract::OwnedCopyMutSlice { .. } => {
                sig_params.push(format!("{pname}: &[u8]"));
                call_args.push(format!("&mut {pname}_copy"));
            }
            ParamContract::OpaqueHandle {
                index,
                def_path_hash,
                access,
                ..
            } => {
                let raw_ty = match access {
                    HandleAccess::BorrowShared => "*const core::ffi::c_void",
                    HandleAccess::ConsumeOwned => "*mut core::ffi::c_void",
                };
                sig_params.push(format!("{pname}: {raw_ty}"));
                let h_var = format!("h_{index}");
                call_args.push(h_var.clone());
                handle_wrappers.push((*index, h_var, def_path_hash.clone(), *access));
            }
        }
    }

    let ret_rust = core_return_rust_ty(&op.returns);
    let _ = writeln!(
        out,
        "#[inline]\npub(crate) fn core_{}({}) -> {ret_rust} {{",
        op.as_name,
        sig_params.join(", ")
    );

    // Prepare owned-copy mutable buffer before call if requested.
    for p in &op.params {
        if let ParamContract::OwnedCopyMutSlice { index, .. } = p {
            let _ = writeln!(out, "    let mut p{index}_copy = p{index}.to_vec();");
        }
    }

    let callee = call_expr(op);
    let call_invocation = if let Some(hrtb_sig) = hrtb_signature_if_applicable(op) {
        let _ = writeln!(out, "    let r2i_fn: {hrtb_sig} = {callee};");
        format!("r2i_fn({})", call_args.join(", "))
    } else {
        format!("{callee}({})", call_args.join(", "))
    };

    let body_expr = emit_return_decode(&op.returns, &call_invocation);

    if handle_wrappers.is_empty() {
        let _ = writeln!(out, "    {body_expr}");
    } else if handle_wrappers.len() == 1 {
        let (idx, h_var, dph, access) = &handle_wrappers[0];
        let tag = handle_type_tag(dph);
        let fallback = fallback_on_bad_handle(&op.returns);
        match access {
            HandleAccess::BorrowShared => {
                let _ = writeln!(
                    out,
                    "    match unsafe {{ with_handle_ref(p{idx}, {tag:#x}u64, |{h_var}| {body_expr}) }} {{"
                );
                let _ = writeln!(out, "        Some(v) => v,");
                let _ = writeln!(out, "        None => {fallback},");
                let _ = writeln!(out, "    }}");
            }
            HandleAccess::ConsumeOwned => {
                let _ = writeln!(
                    out,
                    "    match unsafe {{ take_handle_owned(p{idx}, {tag:#x}u64) }} {{"
                );
                let _ = writeln!(out, "        Some({h_var}) => {body_expr},");
                let _ = writeln!(out, "        None => {fallback},");
                let _ = writeln!(out, "    }}");
            }
        }
    } else {
        let _ = writeln!(out, "    {body_expr}");
    }

    out.push_str("}\n\n");
}

fn hrtb_signature_if_applicable(op: &VerifiedOperation) -> Option<String> {
    let slice_count = op
        .params
        .iter()
        .filter(|p| matches!(p, ParamContract::SharedByteSlice { .. }))
        .count();
    let has_handle_or_str = op.params.iter().any(|p| {
        matches!(
            p,
            ParamContract::OpaqueHandle { .. }
                | ParamContract::SharedStr { .. }
                | ParamContract::OwnedCopyMutSlice { .. }
        )
    });
    if slice_count != 1 || has_handle_or_str {
        return None;
    }
    let arg_tys: Vec<&str> = op
        .params
        .iter()
        .map(|p| match p {
            ParamContract::Scalar { ty, .. } => ty.rust_name(),
            ParamContract::SharedByteSlice { .. } => "&'a [u8]",
            _ => unreachable!(),
        })
        .collect();
    let ret = match &op.returns {
        ReturnContract::Unit => "()".to_owned(),
        ReturnContract::Scalar(s) => s.rust_name().to_owned(),
        ReturnContract::OptionScalar(s) => format!("Option<{}>", s.rust_name()),
        ReturnContract::OptionIndex { .. } => "Option<usize>".to_owned(),
        ReturnContract::OptionPrefix { .. } => "Option<&'a [u8]>".to_owned(),
        _ => return None,
    };
    Some(format!("for<'a> fn({}) -> {ret}", arg_tys.join(", ")))
}

fn core_return_rust_ty(ret: &ReturnContract) -> &'static str {
    match ret {
        ReturnContract::Unit => "()",
        ReturnContract::Scalar(ScalarTy::Bool) => "u8",
        ReturnContract::Scalar(ScalarTy::Usize) => "i64",
        ReturnContract::Scalar(s) => s.c_abi_rust_type(),
        ReturnContract::OptionScalar(_)
        | ReturnContract::OptionIndex { .. }
        | ReturnContract::OptionPrefix { .. } => "i64",
        ReturnContract::OwnedCopyBytes { .. }
        | ReturnContract::OwnedBytes
        | ReturnContract::OwnedString
        | ReturnContract::ResultOwnedBytes { .. }
        | ReturnContract::ResultOwnedString { .. }
        | ReturnContract::ResultScalar { .. }
        | ReturnContract::OpaqueHandle { .. }
        | ReturnContract::ResultOpaqueHandle { .. } => "*mut R2iOwnedResult",
    }
}

fn fallback_on_bad_handle(ret: &ReturnContract) -> &'static str {
    match ret {
        ReturnContract::Unit => "()",
        ReturnContract::Scalar(ScalarTy::Bool) => "0u8",
        ReturnContract::Scalar(ScalarTy::U8) => "0u8",
        ReturnContract::Scalar(ScalarTy::U16) => "0u16",
        ReturnContract::Scalar(ScalarTy::U32) => "0u32",
        ReturnContract::Scalar(ScalarTy::U64) => "0u64",
        ReturnContract::Scalar(ScalarTy::I8) => "0i8",
        ReturnContract::Scalar(ScalarTy::I16) => "0i16",
        ReturnContract::Scalar(ScalarTy::I32) => "0i32",
        ReturnContract::Scalar(ScalarTy::I64)
        | ReturnContract::Scalar(ScalarTy::Usize)
        | ReturnContract::Scalar(ScalarTy::Isize) => "-2i64",
        ReturnContract::Scalar(ScalarTy::F32) | ReturnContract::Scalar(ScalarTy::F64) => "0.0f64",
        ReturnContract::OptionScalar(_)
        | ReturnContract::OptionIndex { .. }
        | ReturnContract::OptionPrefix { .. } => "-2i64",
        _ => "R2iOwnedResult::contract_err()",
    }
}

fn emit_return_decode(ret: &ReturnContract, call: &str) -> String {
    match ret {
        ReturnContract::Unit => format!("{{ {call}; }}"),
        ReturnContract::Scalar(ScalarTy::Bool) => format!("u8::from({call})"),
        ReturnContract::Scalar(ScalarTy::Usize) => {
            format!("i64::try_from({call}).unwrap_or(-2)")
        }
        ReturnContract::Scalar(ScalarTy::Isize) => {
            format!("i64::try_from({call}).unwrap_or(-2)")
        }
        ReturnContract::Scalar(ScalarTy::F32) => format!("f64::from({call})"),
        ReturnContract::Scalar(_) => call.to_owned(),
        ReturnContract::OptionScalar(ScalarTy::Bool) => {
            format!("match {call} {{ None => -1, Some(b) => i64::from(u8::from(b)) }}")
        }
        ReturnContract::OptionScalar(_) => {
            format!("match {call} {{ None => -1, Some(v) => i64::try_from(v).unwrap_or(-2) }}")
        }
        ReturnContract::OptionIndex { haystack_param } => {
            format!(
                "match {call} {{ None => -1, Some(i) if i < p{haystack_param}.len() => i64::try_from(i).unwrap_or(-2), Some(_) => -2 }}"
            )
        }
        ReturnContract::OptionPrefix {
            input_param,
            count_param,
        } => {
            format!(
                "match {call} {{ \
                    None if p{count_param} > p{input_param}.len() => -1, \
                    None => -2, \
                    Some([]) if p{count_param} == 0 => 0, \
                    Some([]) => -2, \
                    Some(part) => match p{input_param}.subslice_range(part) {{ \
                        Some(r) if r.start == 0 && r.end == p{count_param} => i64::try_from(r.end).unwrap_or(-2), \
                        _ => -2 \
                    }} \
                }}"
            )
        }
        ReturnContract::OwnedCopyBytes { input_param } => {
            format!("{{ {call}; R2iOwnedResult::ok_bytes(p{input_param}_copy) }}")
        }
        ReturnContract::OwnedBytes => format!("R2iOwnedResult::ok_bytes({call})"),
        ReturnContract::OwnedString => format!("R2iOwnedResult::ok_bytes(({call}).into_bytes())"),
        ReturnContract::ResultOwnedBytes { .. } => {
            format!("match {call} {{ Ok(b) => R2iOwnedResult::ok_bytes(b), Err(e) => R2iOwnedResult::err_msg(format!(\"{{e}}\")) }}")
        }
        ReturnContract::ResultOwnedString { .. } => {
            format!("match {call} {{ Ok(s) => R2iOwnedResult::ok_bytes(s.into_bytes()), Err(e) => R2iOwnedResult::err_msg(format!(\"{{e}}\")) }}")
        }
        ReturnContract::ResultScalar { ok, .. } => {
            let conv = match ok {
                ScalarTy::Bool => "i64::from(u8::from(v))",
                _ => "match i64::try_from(v) { Ok(n) => n, Err(_) => return R2iOwnedResult::contract_err() }",
            };
            format!("match {call} {{ Ok(v) => R2iOwnedResult::ok_scalar({conv}), Err(e) => R2iOwnedResult::err_msg(format!(\"{{e}}\")) }}")
        }
        ReturnContract::OpaqueHandle { def_path_hash, .. } => {
            let tag = handle_type_tag(def_path_hash);
            format!("R2iOwnedResult::ok_handle(wrap_handle({call}, {tag:#x}u64))")
        }
        ReturnContract::ResultOpaqueHandle { def_path_hash, .. } => {
            let tag = handle_type_tag(def_path_hash);
            format!("match {call} {{ Ok(h) => R2iOwnedResult::ok_handle(wrap_handle(h, {tag:#x}u64)), Err(e) => R2iOwnedResult::err_msg(format!(\"{{e}}\")) }}")
        }
    }
}

fn emit_adapter(contract: &SealedContract, target: AdapterTarget) -> String {
    let mut out = String::new();
    let is_native = matches!(target, AdapterTarget::Native { .. });
    let no_std = matches!(target, AdapterTarget::Native { no_std: true });
    let prefix_u64 = contract_prefix_u64(contract);

    out.push_str("use crate::r2i_core;\n");
    if is_native {
        let _ = writeln!(
            &mut out,
            "const R2I_BUFFER_HEADER_BYTES: usize = {NATIVE_BUFFER_HEADER_BYTES};"
        );
    }
    let _ = writeln!(
        &mut out,
        "\n#[unsafe(no_mangle)]\npub extern \"C\" fn r2i_contract_digest_prefix() -> u64 {{\n    {prefix_u64:#018x}u64\n}}\n"
    );

    if contract_needs_owned_result_runtime(contract) && !no_std {
        out.push_str(
            r#"#[unsafe(no_mangle)]
pub unsafe extern "C" fn r2i_res_status(res: *const core::ffi::c_void) -> i64 {
    if res.is_null() {
        return -2;
    }
    unsafe { (&*(res as *const r2i_core::R2iOwnedResult)).status }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn r2i_res_len(res: *const core::ffi::c_void) -> i64 {
    if res.is_null() {
        return -2;
    }
    let r = unsafe { &*(res as *const r2i_core::R2iOwnedResult) };
    i64::try_from(r.bytes.len()).unwrap_or(-2)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn r2i_res_copy(
    res: *const core::ffi::c_void,
    dst: *mut u8,
    cap: i64,
) -> i64 {
    if res.is_null() || cap < 0 {
        return -2;
    }
    let r = unsafe { &*(res as *const r2i_core::R2iOwnedResult) };
    let Ok(cap_u) = usize::try_from(cap) else {
        return -2;
    };
    if r.bytes.is_empty() {
        return 0;
    }
    if dst.is_null() || cap_u < r.bytes.len() {
        return -2;
    }
    unsafe { core::ptr::copy_nonoverlapping(r.bytes.as_ptr(), dst, r.bytes.len()) };
    i64::try_from(r.bytes.len()).unwrap_or(-2)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn r2i_res_scalar_i64(res: *const core::ffi::c_void) -> i64 {
    if res.is_null() {
        return -2;
    }
    unsafe { (&*(res as *const r2i_core::R2iOwnedResult)).scalar_i64 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn r2i_res_take_handle(res: *mut core::ffi::c_void) -> *mut core::ffi::c_void {
    if res.is_null() {
        return core::ptr::null_mut();
    }
    let r = unsafe { &mut *(res as *mut r2i_core::R2iOwnedResult) };
    let h = r.handle;
    r.handle = core::ptr::null_mut();
    h
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn r2i_res_free(res: *mut core::ffi::c_void) {
    if !res.is_null() {
        unsafe { drop(Box::from_raw(res as *mut r2i_core::R2iOwnedResult)); }
    }
}

"#,
        );
    }

    for h in &contract.handles {
        emit_handle_drop(&mut out, h);
    }

    for op in &contract.operations {
        emit_adapter_fn(&mut out, op, target);
    }

    out
}

fn emit_handle_drop(out: &mut String, h: &HandleFamily) {
    let tag = handle_type_tag(&h.def_path_hash);
    let _ = writeln!(
        out,
        "#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {}(ptr: *mut core::ffi::c_void) -> i64 {{\n    unsafe {{ r2i_core::drop_handle(ptr, {tag:#x}u64) }}\n}}\n",
        h.drop_symbol
    );
}

fn emit_adapter_fn(out: &mut String, op: &VerifiedOperation, target: AdapterTarget) {
    let is_native = matches!(target, AdapterTarget::Native { .. });
    let ret_ty = match &op.returns {
        ReturnContract::Unit => "()".to_owned(),
        ReturnContract::Scalar(ScalarTy::Bool) => "u8".to_owned(),
        ReturnContract::Scalar(ScalarTy::Usize | ScalarTy::Isize) => "i64".to_owned(),
        ReturnContract::Scalar(s) => s.c_abi_rust_type().to_owned(),
        ReturnContract::OptionScalar(_)
        | ReturnContract::OptionIndex { .. }
        | ReturnContract::OptionPrefix { .. } => "i64".to_owned(),
        _ => "*mut core::ffi::c_void".to_owned(),
    };
    let err_ret = match &op.returns {
        ReturnContract::Unit => "()".to_owned(),
        ReturnContract::Scalar(ScalarTy::Bool | ScalarTy::U8) => "0u8".to_owned(),
        ReturnContract::Scalar(ScalarTy::U16) => "0u16".to_owned(),
        ReturnContract::Scalar(ScalarTy::U32) => "0u32".to_owned(),
        ReturnContract::Scalar(ScalarTy::U64) => "0u64".to_owned(),
        ReturnContract::Scalar(ScalarTy::I8) => "0i8".to_owned(),
        ReturnContract::Scalar(ScalarTy::I16) => "0i16".to_owned(),
        ReturnContract::Scalar(ScalarTy::I32) => "0i32".to_owned(),
        ReturnContract::Scalar(ScalarTy::I64 | ScalarTy::Usize | ScalarTy::Isize) => {
            "-2i64".to_owned()
        }
        ReturnContract::Scalar(ScalarTy::F32 | ScalarTy::F64) => "0.0f64".to_owned(),
        ReturnContract::OptionScalar(_)
        | ReturnContract::OptionIndex { .. }
        | ReturnContract::OptionPrefix { .. } => "-2i64".to_owned(),
        _ => "r2i_core::R2iOwnedResult::contract_err() as *mut core::ffi::c_void".to_owned(),
    };

    let mut ffi_params = Vec::new();
    let mut conversions = Vec::new();
    let mut core_args = Vec::new();
    let mut needs_unsafe = false;

    for p in &op.params {
        let i = p.index();
        match p {
            ParamContract::Scalar { ty, .. } => {
                ffi_params.push(format!("a{i}: {}", ty.c_abi_rust_type()));
                match ty {
                    ScalarTy::Bool => {
                        conversions.push(format!(
                            "    let v{i}: bool = match a{i} {{ 0 => false, 1 => true, _ => return {err_ret} }};"
                        ));
                    }
                    ScalarTy::Usize => {
                        conversions.push(format!(
                            "    let Ok(v{i}) = usize::try_from(a{i}) else {{ return {err_ret}; }};"
                        ));
                    }
                    ScalarTy::Isize => {
                        conversions.push(format!(
                            "    let Ok(v{i}) = isize::try_from(a{i}) else {{ return {err_ret}; }};"
                        ));
                    }
                    ScalarTy::F32 => {
                        conversions.push(format!("    let v{i}: f32 = a{i} as f32;"));
                    }
                    _ => {
                        conversions.push(format!("    let v{i} = a{i};"));
                    }
                }
                core_args.push(format!("v{i}"));
            }
            ParamContract::SharedByteSlice { .. } | ParamContract::OwnedCopyMutSlice { .. } => {
                needs_unsafe = true;
                ffi_params.push(format!("p{i}_ptr: *const u8"));
                ffi_params.push(format!("p{i}_len: i64"));
                if is_native {
                    conversions.push(format!(
                        "    if p{i}_len < 0 || p{i}_len > isize::MAX as i64 || p{i}_ptr.is_null() {{ return {err_ret}; }}"
                    ));
                    conversions.push(format!(
                        "    let v{i}: &[u8] = if p{i}_len == 0 {{ &[] }} else {{ unsafe {{ core::slice::from_raw_parts(p{i}_ptr.add(R2I_BUFFER_HEADER_BYTES), p{i}_len as usize) }} }};"
                    ));
                } else {
                    conversions.push(format!(
                        "    if p{i}_len < 0 || p{i}_len > isize::MAX as i64 {{ return {err_ret}; }}"
                    ));
                    conversions.push(format!(
                        "    let v{i}: &[u8] = if p{i}_len == 0 {{ &[] }} else if p{i}_ptr.is_null() {{ return {err_ret}; }} else {{ unsafe {{ core::slice::from_raw_parts(p{i}_ptr, p{i}_len as usize) }} }};"
                    ));
                }
                core_args.push(format!("v{i}"));
            }
            ParamContract::SharedStr { .. } => {
                needs_unsafe = true;
                ffi_params.push(format!("p{i}_ptr: *const u8"));
                ffi_params.push(format!("p{i}_len: i64"));
                if is_native {
                    conversions.push(format!(
                        "    if p{i}_len < 0 || p{i}_len > isize::MAX as i64 || p{i}_ptr.is_null() {{ return {err_ret}; }}"
                    ));
                    conversions.push(format!(
                        "    let v{i}_bytes: &[u8] = if p{i}_len == 0 {{ &[] }} else {{ unsafe {{ core::slice::from_raw_parts(p{i}_ptr.add(R2I_BUFFER_HEADER_BYTES), p{i}_len as usize) }} }};"
                    ));
                } else {
                    conversions.push(format!(
                        "    if p{i}_len < 0 || p{i}_len > isize::MAX as i64 {{ return {err_ret}; }}"
                    ));
                    conversions.push(format!(
                        "    let v{i}_bytes: &[u8] = if p{i}_len == 0 {{ &[] }} else if p{i}_ptr.is_null() {{ return {err_ret}; }} else {{ unsafe {{ core::slice::from_raw_parts(p{i}_ptr, p{i}_len as usize) }} }};"
                    ));
                }
                conversions.push(format!(
                    "    let Ok(v{i}) = core::str::from_utf8(v{i}_bytes) else {{ return {err_ret}; }};"
                ));
                core_args.push(format!("v{i}"));
            }
            ParamContract::OpaqueHandle { access, .. } => {
                needs_unsafe = true;
                let ptr_ty = match access {
                    HandleAccess::BorrowShared => "*const core::ffi::c_void",
                    HandleAccess::ConsumeOwned => "*mut core::ffi::c_void",
                };
                ffi_params.push(format!("h{i}: {ptr_ty}"));
                core_args.push(format!("h{i}"));
            }
        }
    }

    let unsafe_kw = if needs_unsafe { "unsafe " } else { "" };
    let _ = writeln!(
        out,
        "#[unsafe(no_mangle)]\npub {unsafe_kw}extern \"C\" fn {}({}) -> {ret_ty} {{",
        op.symbol_name,
        ffi_params.join(", ")
    );
    for line in conversions {
        out.push_str(&line);
        out.push('\n');
    }
    let call = format!("r2i_core::core_{}({})", op.as_name, core_args.join(", "));
    if ret_ty == "*mut core::ffi::c_void" {
        let _ = writeln!(out, "    {call} as *mut core::ffi::c_void");
    } else {
        let _ = writeln!(out, "    {call}");
    }
    out.push_str("}\n\n");
}
