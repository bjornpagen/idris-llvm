// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Idris 2 code generator for stock Chez and sealed native imports.
//!
//! Keep primitive transports beside their checked wrappers. Public imports
//! expose only the typed bindings, never a caller-selected pointer or extent.

use r2i_contract::native::{Call, Entry, Transport};
use r2i_contract::{
    HostKind, NATIVE_BUFFER_HEADER_BYTES, NativeDescriptor, ParamContract, Refusal, ReturnContract,
    ScalarTy, SealedContract, VerifiedOperation,
};
use std::fmt::Write as _;
mod owner;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub struct GeneratedIdrisPackage {
    pub ipkg: String,
    pub public_module_relpath: String,
    pub public_module_source: String,
    pub transport_module_relpath: String,
    pub transport_module_source: String,
    pub package_name: String,
}

impl GeneratedIdrisPackage {
    pub fn write_to(&self, root: &Path) -> std::io::Result<PathBuf> {
        let ipkg = root.join(format!("{}.ipkg", self.package_name));
        for (relative, text) in [
            (&self.public_module_relpath, &self.public_module_source),
            (
                &self.transport_module_relpath,
                &self.transport_module_source,
            ),
        ] {
            let path = root.join(relative);
            if let Some(dir) = path.parent() {
                std::fs::create_dir_all(dir)?;
            }
            std::fs::write(path, text)?;
        }
        std::fs::write(&ipkg, &self.ipkg)?;
        Ok(ipkg)
    }
}

pub fn generate_chez_package(
    contract: &SealedContract,
    dylib_stem: &str,
) -> Result<GeneratedIdrisPackage, Refusal> {
    Ok(package(contract, "Chez", |s| {
        emit_transport_module(s, contract, dylib_stem)
    }))
}

/// Both runtime hosts use the same measured leaf functions. The Chez
/// transport supplies the space occupied by the native buffer header.
pub fn generate_runtime_package(
    contract: &SealedContract,
    leaves: &[NativeDescriptor],
    host: HostKind,
) -> GeneratedIdrisPackage {
    let hosted = host == HostKind::StockChez;
    let offset = if hosted {
        NATIVE_BUFFER_HEADER_BYTES
    } else {
        0
    };
    package(contract, if hosted { "Chez" } else { "Native" }, |s| {
        if hosted && (needs_sized_buffers(contract) || needs_utf8_buf_helper(contract)) {
            let _ = writeln!(
                s,
                "%foreign \"scheme,chez:(lambda (src n) (let ((b (make-bytevector (+ {offset} n)))) (bytevector-copy! src 0 b {offset} n) b))\"\nwithHeader : Buffer -> Int64 -> Buffer\n"
            );
        }
        for leaf in leaves {
            let prim = leaf.primitive();
            let ret = leaf.output().idris();
            let args = leaf.args();
            let sig: String = args.iter().map(|t| format!("{} -> ", t.idris())).collect();
            if hosted {
                let symbol = &leaf.symbol_name;
                if leaf.entry == Entry::Wait {
                    // A moving collection may run on a different Scheme thread
                    // while the owner waits. Unpin on every dynamic exit.
                    let _ = writeln!(
                        s,
                        "%foreign \"scheme,chez:(lambda (key out n) (dynamic-wind (lambda () (lock-object out)) (lambda () ((foreign-procedure __collect_safe \\\"{symbol}\\\" (unsigned-64 u8* integer-64) unsigned-64) key out n)) (lambda () (unlock-object out))))\"\n{prim} : {sig}PrimIO {ret}\n"
                    );
                } else {
                    let wrap = !leaf.entry.writes_receipt()
                        && args.iter().any(|a| matches!(a, Transport::Buffer));
                    let name = if wrap {
                        format!("linked_{prim}")
                    } else {
                        prim.clone()
                    };
                    let _ = writeln!(
                        s,
                        "%foreign \"C:{symbol},libidris2_support\"\n{name} : {sig}PrimIO {ret}\n"
                    );
                    if wrap {
                        let pat: String = (0..args.len()).map(|i| format!(" a{i}")).collect();
                        let params: String = args
                            .iter()
                            .enumerate()
                            .map(|(i, t)| match t {
                                Transport::Buffer => format!(" (withHeader a{i} a{})", i + 1),
                                _ => format!(" a{i}"),
                            })
                            .collect();
                        let _ = writeln!(
                            s,
                            "{prim} : {sig}PrimIO {ret}\n{prim}{pat} = {name}{params}\n"
                        );
                    }
                }
            } else {
                let _ = writeln!(s, "%extern {prim} : {sig}PrimIO {ret}\n");
            }
        }
        owner::emit(s, contract, offset);
    })
}

fn package(
    contract: &SealedContract,
    host: &str,
    generate: impl FnOnce(&mut String),
) -> GeneratedIdrisPackage {
    let mod_path = contract.module.replace('.', "/");
    let public_module_relpath = format!("src/{mod_path}.idr");
    let transport_module_name = format!("{}.Internal.{host}", contract.module);
    let transport_module_relpath = format!("src/{mod_path}/Internal/{host}.idr");

    let transport_module_source = emit_bindings(contract, &transport_module_name, generate);
    let public_module_source = format!(
        "module {0}\n\nimport public {transport_module_name} as {0}\n",
        contract.module
    );

    let ipkg = format!(
        "package {}\nversion = 0.1.0\nopts = \"--total -Werror\"\ndepends = base\nsourcedir = \"src\"\nmodules = {}, {}\n",
        contract.package_name, contract.module, transport_module_name
    );

    GeneratedIdrisPackage {
        ipkg,
        public_module_relpath,
        public_module_source,
        transport_module_relpath,
        transport_module_source,
        package_name: contract.package_name.clone(),
    }
}

fn needs_utf8_buf_helper(contract: &SealedContract) -> bool {
    contract.operations.iter().any(|op| {
        op.params
            .iter()
            .any(|p| matches!(p, ParamContract::SharedStr { .. }))
    })
}

fn needs_sized_buffers(contract: &SealedContract) -> bool {
    contract.operations.iter().any(|op| {
        op.params.iter().any(|p| {
            matches!(
                p,
                ParamContract::SharedByteSlice { .. } | ParamContract::OwnedCopyMutSlice { .. }
            )
        }) || matches!(
            op.returns,
            ReturnContract::OwnedBytes | ReturnContract::ResultOwnedBytes { .. }
        )
    })
}

fn emit_utf8_helper(s: &mut String, contract: &SealedContract) {
    if needs_utf8_buf_helper(contract) {
        s.push_str(include_str!("utf8.idr"));
        s.push('\n');
    }
}

fn emit_transport_module(s: &mut String, contract: &SealedContract, dylib_stem: &str) {
    let lib = format!("lib{dylib_stem}");
    for call in contract.chez_calls() {
        emit_ffi(s, call, &lib);
    }
    if contract.needs_owned_result() {
        s.push_str(
            r#"||| Extract bytes from a Rust `R2iOwnedResult` into an Idris `Buffer` (does not free `p`).
extractResultBuffer : AnyPtr -> IO (Maybe (Buffer, Nat))
extractResultBuffer p = do
  n <- primIO (prim__resLen p)
  Just b <- newBuffer (cast n) | Nothing => pure Nothing
  copied <- primIO (prim__resCopy p b n)
  pure (if copied == n then Just (b, cast n) else Nothing)

||| Extract UTF-8 text from a Rust `R2iOwnedResult` (does not free `p`).
extractResultString : AnyPtr -> IO (Maybe String)
extractResultString p = do
  Just (b, len) <- extractResultBuffer p | Nothing => pure Nothing
  Just <$> getString b 0 (cast len)

"#,
        );
    }
}

fn emit_ffi(out: &mut String, call: Call, lib: &str) {
    let mut sig = String::new();
    for a in call.args {
        let _ = write!(sig, "{} -> ", a.idris());
        if matches!(a, Transport::Buffer | Transport::Receipt) {
            sig.push_str("Int64 -> ");
        }
    }
    let _ = writeln!(
        out,
        "%foreign \"C:{},{lib}\"\nprim__{} : {sig}PrimIO {}\n",
        call.symbol,
        call.name,
        call.result.idris()
    );
}

fn emit_bindings(
    contract: &SealedContract,
    transport_mod: &str,
    generate: impl FnOnce(&mut String),
) -> String {
    let mut s = String::new();
    let _ = writeln!(
        &mut s,
        "-- Generated Rust2Idris binding module\n-- Contract SHA-256: {}\n-- Pinned rustc: {}\nmodule {}\n",
        contract.contract_sha256, contract.rustc_version, transport_mod
    );
    let sized = needs_sized_buffers(contract);
    let checked_length = contract.operations.iter().any(|op| {
        !matches!(op.returns, ReturnContract::Owner(_))
            && op.params.iter().any(|p| {
                matches!(
                    p,
                    ParamContract::Scalar {
                        ty: ScalarTy::Usize,
                        ..
                    }
                )
            })
    });
    let boundary = sized
        || checked_length
        || needs_utf8_buf_helper(contract)
        || contract.needs_owned_result()
        || contract.operations.iter().any(|op| {
            matches!(
                op.returns,
                ReturnContract::OptionScalar(_) | ReturnContract::Scalar(ScalarTy::Usize)
            )
        });
    if sized
        || owner::present(contract)
        || contract.needs_owned_result()
        || needs_utf8_buf_helper(contract)
    {
        s.push_str("import Data.Buffer\n");
    }
    if needs_utf8_buf_helper(contract) {
        s.push_str("import Data.String\n");
    }
    if sized {
        s.push_str("import Data.Fin\nimport Data.Nat\nimport Data.So\n");
    }
    if boundary {
        s.push_str("import Data.Maybe\n");
    }
    if contract.needs_owned_result() {
        s.push_str("import System.FFI\n");
    }
    s.push_str("\n%default total\n\n");
    emit_utf8_helper(&mut s, contract);
    generate(&mut s);

    let expected_prefix = u64::from_str_radix(&contract.contract_sha256[..16], 16).unwrap_or(0);
    let _ = writeln!(
        &mut s,
        "public export\ncontractSha256 : String\ncontractSha256 = \"{}\"\n",
        contract.contract_sha256
    );
    let _ = writeln!(
        &mut s,
        "export\nverifyLoadedContract : IO Bool\nverifyLoadedContract = map (== {expected_prefix}) (primIO prim__contractDigestPrefix)\n"
    );

    if boundary {
        s.push_str(
            r#"public export
data BoundaryError
  = InvalidIndex
  | InvalidExtent
  | LengthOverflow
  | InvalidPrefix
  | NullOwner
  | ContractMismatch

public export
Eq BoundaryError where
  InvalidIndex     == InvalidIndex     = True
  InvalidExtent    == InvalidExtent    = True
  LengthOverflow   == LengthOverflow   = True
  InvalidPrefix    == InvalidPrefix    = True
  NullOwner        == NullOwner        = True
  ContractMismatch == ContractMismatch = True
  _                == _                = False

public export
Show BoundaryError where
  show InvalidIndex     = "InvalidIndex"
  show InvalidExtent    = "InvalidExtent"
  show LengthOverflow   = "LengthOverflow"
  show InvalidPrefix    = "InvalidPrefix"
  show NullOwner        = "NullOwner"
  show ContractMismatch = "ContractMismatch"

"#,
        );
    }
    if sized {
        s.push_str(
            r#"export
data SizedBuffer : (0 n : Nat) -> Type where
  MkSized : Buffer -> SizedBuffer n

export
measure : Buffer -> IO (n ** SizedBuffer n)
measure buf = do
  sz <- rawSize buf
  if sz <= 0
    then pure (0 ** MkSized buf)
    else pure (cast sz ** MkSized buf)

export
bufferLen : {n : Nat} -> SizedBuffer n -> Nat
bufferLen {n} _ = n

export
readAt : SizedBuffer n -> Fin n -> IO Bits8
readAt (MkSized buf) i = getBits8 buf (cast (finToNat i))

export
data Window : (0 n, k : Nat) -> Type where
  MkWindow : SizedBuffer n -> (0 within : LTE k n) -> Window n k

export
width : {k : Nat} -> Window n k -> Nat
width {k} _ = k

export
windowBytes : Window n k -> SizedBuffer k
windowBytes (MkWindow (MkSized buf) _) = MkSized buf

export
at : Window n k -> Fin k -> IO Bits8
at window = readAt (windowBytes window)

0 withinOwner : (i : Fin n) -> LTE (S (finToNat i)) n
withinOwner FZ     = LTESucc LTEZero
withinOwner (FS i) = LTESucc (withinOwner i)

export
before : SizedBuffer n -> (i : Fin n) -> Window n (finToNat i)
before bytes i = MkWindow bytes (lteSuccLeft (withinOwner i))

asBoundedIndex : (i, n : Nat) -> Either BoundaryError (Maybe (Fin n))
asBoundedIndex i n with (i < n) proof ok
  _ | True  = Right (Just (natToFinLt i {prf = eqToSo ok}))
  _ | False = Left InvalidIndex

checkBoundedPrefix : {n : Nat} -> SizedBuffer n -> (k : Nat) -> Int64 ->
                     Either BoundaryError (Maybe (Window n k))
checkBoundedPrefix {n} bytes k status with (k < S n) proof ok
  _ | True =
    if status >= 0 && the Nat (cast status) == k
      then Right (Just (MkWindow bytes (fromLteSucc (ltOpReflectsLT k (S n) (eqToSo ok)))))
      else Left InvalidPrefix
  _ | False = if status == -1 then Right Nothing else Left InvalidPrefix

"#,
        );
    }
    if checked_length {
        s.push_str("maxI64Nat : Nat\nmaxI64Nat = 9223372036854775807\n\n");
    }

    if contract.needs_owned_result() {
        s.push_str(
            r#"resultFailure : AnyPtr -> IO (Either BoundaryError (Either String a))
resultFailure res = do
  message <- extractResultString res
  primIO (prim__resFree res)
  pure (maybe (Left InvalidExtent) (Right . Left) message)

"#,
        );
    }
    if contract.handles.iter().any(|h| h.owner_type.is_none()) {
        s.push_str(
            r#"||| Sealed completion receipt for a rank-2 scoped Rust-owned resource.
export
data Closed : (0 r : Type) -> Type -> Type where
  MkClosed : Either BoundaryError a -> Closed r a

"#,
        );
        for h in contract.handles.iter().filter(|h| h.owner_type.is_none()) {
            let _ = writeln!(
                &mut s,
                "export\ndata {} : (0 r : Type) -> Type where\n  Mk{} : AnyPtr -> {} r\n",
                h.name, h.name, h.name
            );
            let _ = writeln!(
                &mut s,
                "export\nfinish{} : (1 h : {} r) -> a -> IO (Closed r a)\nfinish{} (Mk{} ptr) val = do\n  status <- primIO (prim__drop{} ptr)\n  pure (MkClosed (if status == 0 then Right val else Left NullOwner))\n",
                h.name, h.name, h.name, h.name, h.name
            );
        }
    }

    for op in &contract.operations {
        if !matches!(op.returns, ReturnContract::Owner(_)) {
            emit_public_op(&mut s, op);
        }
    }

    s
}

fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        None => String::new(),
        Some(c) => format!("{}{}", c.to_ascii_uppercase(), chars.as_str()),
    }
}

fn emit_public_op(out: &mut String, op: &VerifiedOperation) {
    let mut borrowed_handle = None;
    let constructor = match &op.returns {
        ReturnContract::OpaqueHandle { handle_name } => Some((handle_name, false)),
        ReturnContract::ResultOpaqueHandle { handle_name, .. } => Some((handle_name, true)),
        _ => None,
    };
    let mut implicits = Vec::new();
    let mut sig_args = Vec::new();
    let mut pat_args = Vec::new();
    let mut prep_lines = Vec::new();
    let mut raw_call_args = Vec::new();

    let prefix_count_idx = match op.returns {
        ReturnContract::OptionPrefix { count_param, .. } => Some(count_param),
        _ => None,
    };

    for p in &op.params {
        let i = p.index();
        match p {
            ParamContract::Scalar { ty, .. } => {
                if prefix_count_idx == Some(i) {
                    sig_args.push(format!("(a{i} : {})", ty.idris_public_type()));
                } else {
                    sig_args.push(ty.idris_public_type().to_owned());
                }
                pat_args.push(format!("a{i}"));
                match ty {
                    ScalarTy::Bool => {
                        raw_call_args.push(format!("(if a{i} then 1 else 0)"));
                    }
                    ScalarTy::Usize => {
                        raw_call_args.push(format!("(cast a{i})"));
                    }
                    _ => raw_call_args.push(format!("a{i}")),
                }
            }
            ParamContract::SharedByteSlice { .. } | ParamContract::OwnedCopyMutSlice { .. } => {
                let nvar = format!("n{i}");
                implicits.push(format!("{{{nvar} : Nat}}"));
                sig_args.push(format!("SizedBuffer {nvar}"));
                pat_args.push(format!("sbuf{i}@(MkSized buf{i})"));
                raw_call_args.push(format!("buf{i}"));
                raw_call_args.push(format!("(cast {nvar})"));
            }
            ParamContract::SharedStr { .. } => {
                sig_args.push("String".to_owned());
                pat_args.push(format!("str{i}"));
                prep_lines.push(format!(
                    "  Just (sbuf{i}, slen{i}) <- stringToUtf8Buf str{i} | Nothing => pure (Left NullOwner)"
                ));
                raw_call_args.push(format!("sbuf{i}"));
                raw_call_args.push(format!("slen{i}"));
            }
            ParamContract::OpaqueHandle { handle_name, .. } => {
                borrowed_handle = Some(handle_name);
                sig_args.push(format!("(1 h : {handle_name} r)"));
                pat_args.push(format!("(Mk{handle_name} hptr)"));
                raw_call_args.push("hptr".to_owned());
            }
        }
    }

    let wrap_input = matches!(op.returns, ReturnContract::Unit | ReturnContract::Scalar(_))
        && !matches!(op.returns, ReturnContract::Scalar(ScalarTy::Usize))
        && op.params.iter().any(|p| {
            matches!(
                p,
                ParamContract::Scalar {
                    ty: ScalarTy::Usize,
                    ..
                } | ParamContract::SharedStr { .. }
            )
        });
    let result_type = || {
        let value = public_result_type(&op.returns);
        if wrap_input {
            format!("(Either BoundaryError {value})")
        } else {
            value
        }
    };
    let (name, ret_sig) = if let Some((handle, fallible)) = constructor {
        // Acquisition can fail before body is called. Its owner argument is
        // linear, while the factory cannot capture an existing linear value.
        sig_args.push(format!(
            "(body : {{0 r : Type}} -> (1 h : {handle} r) -> IO (Closed r a))"
        ));
        pat_args.push("body".to_owned());
        let value = if fallible { "(Either String a)" } else { "a" };
        (
            format!("with{}", capitalize(&op.as_name)),
            format!("IO (Either BoundaryError {value})"),
        )
    } else if let Some(handle) = borrowed_handle {
        let result = result_type();
        sig_args.push(format!(
            "(1 next : {result} -> (1 h : {handle} r) -> IO (Closed r a))"
        ));
        pat_args.push("next".to_owned());
        (op.as_name.clone(), "IO (Closed r a)".to_owned())
    } else {
        (op.as_name.clone(), format!("IO {}", result_type()))
    };
    let prefix_implicits = if implicits.is_empty() {
        String::new()
    } else {
        format!("{} -> ", implicits.join(" -> "))
    };
    let arg_part = if sig_args.is_empty() {
        String::new()
    } else {
        format!("{} -> ", sig_args.join(" -> "))
    };

    let _ = writeln!(
        out,
        "export\n{name} : {prefix_implicits}{arg_part}{ret_sig}"
    );

    let imp_pats: Vec<String> = op
        .params
        .iter()
        .filter_map(|p| match p {
            ParamContract::SharedByteSlice { index, .. }
            | ParamContract::OwnedCopyMutSlice { index, .. } => Some(format!("{{n{index}}}")),
            _ => None,
        })
        .collect();
    let full_pat = [imp_pats, pat_args].concat().join(" ");

    let raw_call = format!("primIO (prim__{} {})", op.as_name, raw_call_args.join(" "));

    let mut indent = if let Some(handle) = borrowed_handle {
        let _ = writeln!(
            out,
            "{name} {full_pat} = io_bind run (\\ans => next ans (Mk{handle} hptr))\n  where\n    run : IO {}\n    run = do",
            result_type()
        );
        String::from("      ")
    } else {
        let _ = writeln!(out, "{name} {full_pat} = do");
        String::from("  ")
    };

    for p in &op.params {
        if let ParamContract::Scalar {
            index,
            ty: ScalarTy::Usize,
            ..
        } = p
        {
            let _ = writeln!(
                out,
                "{indent}if a{index} > maxI64Nat then pure (Left LengthOverflow) else do"
            );
            indent.push_str("  ");
        }
    }
    for line in &prep_lines {
        out.push_str(&indent);
        out.push_str(line.trim_start());
        out.push('\n');
    }

    let mut body_buf = String::new();
    if let Some((handle, fallible)) = constructor {
        emit_handle_result(&mut body_buf, &raw_call, handle, fallible);
    } else if wrap_input {
        let lift = if matches!(op.returns, ReturnContract::Scalar(ScalarTy::Bool)) {
            "(\\x => Right (x /= 0))"
        } else {
            "Right"
        };
        let _ = writeln!(body_buf, "  map {lift} ({raw_call})");
    } else {
        emit_public_return_body(&mut body_buf, &op.returns, &raw_call);
    }
    for line in body_buf.trim_end().lines() {
        let trimmed = line.strip_prefix("  ").unwrap_or(line);
        out.push_str(&indent);
        out.push_str(trimmed);
        out.push('\n');
    }
    out.push('\n');
}

fn public_result_type(ret: &ReturnContract) -> String {
    match ret {
        ReturnContract::Unit => "()".to_owned(),
        ReturnContract::Scalar(ScalarTy::Usize) => "(Either BoundaryError Nat)".to_owned(),
        ReturnContract::Scalar(s) => s.idris_public_type().to_string(),
        ReturnContract::OptionScalar(ScalarTy::Usize) => {
            "(Either BoundaryError (Maybe Nat))".to_owned()
        }
        ReturnContract::OptionScalar(s) => {
            format!("(Either BoundaryError (Maybe {}))", s.idris_public_type())
        }
        ReturnContract::OptionIndex { haystack_param } => {
            format!("(Either BoundaryError (Maybe (Fin n{haystack_param})))")
        }
        ReturnContract::OptionPrefix {
            input_param,
            count_param,
        } => {
            // Note: `a<count_param>` must be bound in the type! Handled via named binder below.
            format!("(Either BoundaryError (Maybe (Window n{input_param} a{count_param})))")
        }
        ReturnContract::OwnedCopyBytes { .. } | ReturnContract::OwnedBytes => {
            "(Either BoundaryError (m ** SizedBuffer m))".to_owned()
        }
        ReturnContract::OwnedString => "(Either BoundaryError String)".to_owned(),
        ReturnContract::ResultOwnedBytes { .. } => {
            "(Either BoundaryError (Either String (m ** SizedBuffer m)))".to_owned()
        }
        ReturnContract::ResultOwnedString { .. } => {
            "(Either BoundaryError (Either String String))".to_owned()
        }
        ReturnContract::ResultScalar { ok, .. } => {
            format!(
                "(Either BoundaryError (Either String {}))",
                ok.idris_public_type()
            )
        }
        ReturnContract::Owner(_)
        | ReturnContract::OpaqueHandle { .. }
        | ReturnContract::ResultOpaqueHandle { .. } => {
            unreachable!()
        }
    }
}

fn emit_public_return_body(out: &mut String, ret: &ReturnContract, raw_call: &str) {
    match ret {
        ReturnContract::Unit => {
            let _ = writeln!(out, "  {raw_call}");
        }
        ReturnContract::Scalar(ScalarTy::Bool) => {
            let _ = writeln!(out, "  r <- {raw_call}");
            out.push_str("  pure (r /= 0)\n");
        }
        ReturnContract::Scalar(ScalarTy::Usize) => {
            let _ = writeln!(out, "  r <- {raw_call}");
            out.push_str("  pure (if r < 0 then Left LengthOverflow else Right (cast r))\n");
        }
        ReturnContract::Scalar(_) => {
            let _ = writeln!(out, "  {raw_call}");
        }
        ReturnContract::OptionScalar(s) => {
            let _ = writeln!(out, "  r <- {raw_call}");
            let (decode, failure) = match s {
                ScalarTy::Bool => ("(r /= 0)", "InvalidExtent"),
                ScalarTy::Usize => ("(cast r)", "LengthOverflow"),
                _ => ("(cast r)", "InvalidExtent"),
            };
            let _ = writeln!(
                out,
                "  pure (if r == -1 then Right Nothing else if r < 0 then Left {failure} else Right (Just {decode}))"
            );
        }
        ReturnContract::OptionIndex { haystack_param } => {
            let _ = writeln!(out, "  r <- {raw_call}");
            let _ = writeln!(
                out,
                "  pure (if r == -1 then Right Nothing else if r < 0 then Left InvalidIndex else asBoundedIndex (cast r) n{haystack_param})"
            );
        }
        ReturnContract::OptionPrefix {
            input_param,
            count_param,
        } => {
            // Note: emit_public_op needs named binder `(a<count_param> : Nat)` in signature!
            let _ = writeln!(out, "  r <- {raw_call}");
            let _ = writeln!(
                out,
                "  pure (checkBoundedPrefix sbuf{input_param} a{count_param} r)"
            );
        }
        ReturnContract::OwnedCopyBytes { .. }
        | ReturnContract::OwnedBytes
        | ReturnContract::ResultOwnedBytes { .. } => emit_result(
            out,
            raw_call,
            "extractResultBuffer res",
            if matches!(ret, ReturnContract::ResultOwnedBytes { .. }) {
                "maybe (Left InvalidExtent) (\\(buf, len) => Right (Right (len ** MkSized buf))) value"
            } else {
                "maybe (Left InvalidExtent) (\\(buf, len) => Right (len ** MkSized buf)) value"
            },
            matches!(ret, ReturnContract::ResultOwnedBytes { .. }),
        ),
        ReturnContract::OwnedString | ReturnContract::ResultOwnedString { .. } => {
            let fallible = matches!(ret, ReturnContract::ResultOwnedString { .. });
            emit_result(
                out,
                raw_call,
                "extractResultString res",
                if fallible {
                    "maybe (Left InvalidExtent) (Right . Right) value"
                } else {
                    "maybe (Left InvalidExtent) Right value"
                },
                fallible,
            )
        }
        ReturnContract::ResultScalar { ok, .. } => {
            let (read, decode) = match ok {
                ScalarTy::Bool => (
                    "primIO (prim__resScalarBits res)",
                    "Right (Right (value /= 0))",
                ),
                ScalarTy::F32 | ScalarTy::F64 => {
                    ("primIO (prim__resScalarDouble res)", "Right (Right value)")
                }
                ScalarTy::U64 => ("primIO (prim__resScalarBits res)", "Right (Right value)"),
                _ => (
                    "primIO (prim__resScalarBits res)",
                    "Right (Right (cast value))",
                ),
            };
            emit_result(out, raw_call, read, decode, true)
        }
        ReturnContract::Owner(_)
        | ReturnContract::OpaqueHandle { .. }
        | ReturnContract::ResultOpaqueHandle { .. } => {}
    }
}

fn emit_result(out: &mut String, call: &str, read: &str, decode: &str, fallible: bool) {
    let on_error = if fallible {
        "if st == 1 then resultFailure res else "
    } else {
        ""
    };
    let _ = writeln!(
        out,
        r#"  res <- {call}
  st <- primIO (prim__resStatus res)
  if st == 0
    then do
      value <- {read}
      primIO (prim__resFree res)
      pure ({decode})
    else {on_error}do
      primIO (prim__resFree res)
      pure (Left InvalidExtent)"#
    );
}

fn emit_handle_result(out: &mut String, raw_call: &str, handle_name: &str, fallible: bool) {
    let _ = writeln!(out, "  res <- {raw_call}");
    out.push_str("  st <- primIO (prim__resStatus res)\n");
    out.push_str("  if st == 0\n    then do\n      ptr <- primIO (prim__resTakeHandle res)\n      primIO (prim__resFree res)\n      MkClosed out <- body {r = ()} (Mk");
    out.push_str(handle_name);
    out.push_str(" ptr)\n");
    if fallible {
        out.push_str(
            "      pure (map Right out)\n    else if st == 1\n      then resultFailure res\n      else do primIO (prim__resFree res); pure (Left NullOwner)\n\n",
        );
    } else {
        out.push_str(
            "      pure out\n    else do primIO (prim__resFree res); pure (Left NullOwner)\n\n",
        );
    }
}
