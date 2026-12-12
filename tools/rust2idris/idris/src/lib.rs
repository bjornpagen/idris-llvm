// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Idris 2 code generator for Stock Idris 2 on Chez (`--cg chez --total -Werror`).
//!
//! Emits two strictly separated modules per [`SealedContract`]:
//! - `<Module>.Internal.Chez` — private `%foreign "C:..."` transport using `Int64`/`Bits8`/`Buffer`/`AnyPtr`
//!   (never 32-bit `Int`).
//! - `<Module>` — `%default total`, zero `believe_me`, zero raw pointers/FFI, reflected `<` bounds proofs
//!   (`Fin n`, live `Window n k`, `before`), typed `BoundaryError` vs domain absence/errors, and sealed
//!   linear continuations for Rust-owned opaque handles.

use r2i_contract::{
    HandleAccess, HandleFamily, ParamContract, Refusal, ReturnContract, ScalarTy, SealedContract,
    VerifiedOperation,
};
use std::fmt::Write as _;

#[derive(Debug, Clone)]
pub struct GeneratedIdrisPackage {
    pub ipkg: String,
    pub public_module_relpath: String,
    pub public_module_source: String,
    pub transport_module_relpath: String,
    pub transport_module_source: String,
    pub package_name: String,
}

pub fn generate_chez_package(
    contract: &SealedContract,
    dylib_stem: &str,
) -> Result<GeneratedIdrisPackage, Refusal> {
    let mod_path = contract.module.replace('.', "/");
    let public_module_relpath = format!("src/{mod_path}.idr");
    let transport_module_name = format!("{}.Internal.Chez", contract.module);
    let transport_module_relpath = format!("src/{mod_path}/Internal/Chez.idr");

    let transport_module_source =
        emit_transport_module(contract, &transport_module_name, dylib_stem);
    let public_module_source = emit_public_module(contract, &transport_module_name);

    let ipkg = format!(
        "package {}\nversion = 0.1.0\nopts = \"--total -Werror\"\ndepends = base\nsourcedir = \"src\"\nmodules = {}, {}\n",
        contract.package_name, contract.module, transport_module_name
    );

    Ok(GeneratedIdrisPackage {
        ipkg,
        public_module_relpath,
        public_module_source,
        transport_module_relpath,
        transport_module_source,
        package_name: contract.package_name.clone(),
    })
}

fn needs_utf8_buf_helper(contract: &SealedContract) -> bool {
    contract.operations.iter().any(|op| {
        op.params
            .iter()
            .any(|p| matches!(p, ParamContract::SharedStr { .. }))
    })
}

fn needs_owned_result_ffi(contract: &SealedContract) -> bool {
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

fn emit_transport_module(
    contract: &SealedContract,
    transport_mod: &str,
    dylib_stem: &str,
) -> String {
    let lib = format!("lib{dylib_stem}");
    let mut s = String::new();
    let _ = writeln!(
        &mut s,
        "-- Generated private Chez transport by rust2idris (contract {})\nmodule {transport_mod}\n",
        contract.contract_sha256
    );
    s.push_str("import Data.Buffer\n");
    s.push_str("import Data.String\n");
    s.push_str("import System.FFI\n\n");
    s.push_str("%default total\n\n");

    let _ = writeln!(
        &mut s,
        "%foreign \"C:r2i_contract_digest_prefix,{lib}\"\nprim__contractDigestPrefix : PrimIO Bits64\n"
    );
    s.push_str("export\ncontractDigestPrefix : IO Bits64\ncontractDigestPrefix = primIO prim__contractDigestPrefix\n\n");

    if needs_utf8_buf_helper(contract) {
        s.push_str(
            r#"||| Copy a UTF-8 string into a freshly allocated Idris Buffer and return its exact UTF-8 byte length.
export
stringToUtf8Buf : String -> IO (Maybe (Buffer, Int64))
stringToUtf8Buf str = do
  let n = stringByteLength str
  if n == 0
    then do
      Just b <- newBuffer 0 | Nothing => pure Nothing
      pure (Just (b, 0))
    else do
      Just b <- newBuffer n | Nothing => pure Nothing
      setString b 0 str
      pure (Just (b, cast n))

"#,
        );
    }

    if needs_owned_result_ffi(contract) {
        let _ = writeln!(
            &mut s,
            "%foreign \"C:r2i_res_status,{lib}\"\nprim__resStatus : AnyPtr -> PrimIO Int64\n\n\
             %foreign \"C:r2i_res_len,{lib}\"\nprim__resLen : AnyPtr -> PrimIO Int64\n\n\
             %foreign \"C:r2i_res_copy,{lib}\"\nprim__resCopy : AnyPtr -> Buffer -> Int64 -> PrimIO Int64\n\n\
             %foreign \"C:r2i_res_scalar_i64,{lib}\"\nprim__resScalarI64 : AnyPtr -> PrimIO Int64\n\n\
             %foreign \"C:r2i_res_take_handle,{lib}\"\nprim__resTakeHandle : AnyPtr -> PrimIO AnyPtr\n\n\
             %foreign \"C:r2i_res_free,{lib}\"\nprim__resFree : AnyPtr -> PrimIO ()\n"
        );
        s.push_str(
            r#"export
resStatus : AnyPtr -> IO Int64
resStatus p = primIO (prim__resStatus p)

export
resLen : AnyPtr -> IO Int64
resLen p = primIO (prim__resLen p)

export
resCopy : AnyPtr -> Buffer -> Int64 -> IO Int64
resCopy p b n = primIO (prim__resCopy p b n)

export
resScalarI64 : AnyPtr -> IO Int64
resScalarI64 p = primIO (prim__resScalarI64 p)

export
resTakeHandle : AnyPtr -> IO AnyPtr
resTakeHandle p = primIO (prim__resTakeHandle p)

export
resFree : AnyPtr -> IO ()
resFree p = primIO (prim__resFree p)

||| Extract bytes from a Rust `R2iOwnedResult` into an Idris `Buffer` (does not free `p`).
export
extractResultBuffer : AnyPtr -> IO (Maybe (Buffer, Nat))
extractResultBuffer p = do
  n <- resLen p
  if n < 0 || n > 2147483647
    then pure Nothing
    else do
      let nInt : Int = cast n
      Just b <- newBuffer nInt | Nothing => pure Nothing
      if n == 0
        then pure (Just (b, 0))
        else do
          copied <- resCopy p b n
          if copied == n then pure (Just (b, cast n)) else pure Nothing

||| Extract UTF-8 text from a Rust `R2iOwnedResult` (does not free `p`).
export
extractResultString : AnyPtr -> IO (Maybe String)
extractResultString p = do
  Just (b, len) <- extractResultBuffer p | Nothing => pure Nothing
  if len == 0 then pure (Just "") else Just <$> getString b 0 (cast len)

"#,
        );
    }

    for h in &contract.handles {
        emit_handle_drop_ffi(&mut s, h, &lib);
    }

    for op in &contract.operations {
        emit_op_ffi(&mut s, op, &lib);
    }

    s
}

fn emit_handle_drop_ffi(out: &mut String, h: &HandleFamily, lib: &str) {
    let prim_nm = format!("prim__drop{}", h.name);
    let fn_nm = format!("drop{}", h.name);
    let _ = writeln!(
        out,
        "%foreign \"C:{},{lib}\"\n{prim_nm} : AnyPtr -> PrimIO Int64\n\nexport\n{fn_nm} : AnyPtr -> IO Int64\n{fn_nm} p = primIO ({prim_nm} p)\n",
        h.drop_symbol
    );
}

fn emit_op_ffi(out: &mut String, op: &VerifiedOperation, lib: &str) {
    let mut ffi_arg_tys = Vec::new();
    let mut arg_names = Vec::new();
    for p in &op.params {
        let i = p.index();
        match p {
            ParamContract::Scalar { ty, .. } => {
                ffi_arg_tys.push(ty.transport().idris_name());
                arg_names.push(format!("a{i}"));
            }
            ParamContract::SharedByteSlice { .. }
            | ParamContract::SharedStr { .. }
            | ParamContract::OwnedCopyMutSlice { .. } => {
                ffi_arg_tys.push("Buffer");
                ffi_arg_tys.push("Int64");
                arg_names.push(format!("b{i}"));
                arg_names.push(format!("n{i}"));
            }
            ParamContract::OpaqueHandle { .. } => {
                ffi_arg_tys.push("AnyPtr");
                arg_names.push(format!("h{i}"));
            }
        }
    }
    let ret_ty = match &op.returns {
        ReturnContract::Unit => "()",
        ReturnContract::Scalar(ScalarTy::Bool) => "Bits8",
        ReturnContract::Scalar(ScalarTy::Usize | ScalarTy::Isize) => "Int64",
        ReturnContract::Scalar(s) => s.transport().idris_name(),
        ReturnContract::OptionScalar(_)
        | ReturnContract::OptionIndex { .. }
        | ReturnContract::OptionPrefix { .. } => "Int64",
        _ => "AnyPtr",
    };

    let sig = if ffi_arg_tys.is_empty() {
        format!("PrimIO {ret_ty}")
    } else {
        format!("{} -> PrimIO {ret_ty}", ffi_arg_tys.join(" -> "))
    };
    let io_sig = if ffi_arg_tys.is_empty() {
        format!("IO {ret_ty}")
    } else {
        format!("{} -> IO {ret_ty}", ffi_arg_tys.join(" -> "))
    };
    let prim_nm = format!("prim__{}", op.as_name);
    let raw_nm = format!("raw_{}", op.as_name);
    let args_pat = arg_names.join(" ");
    let call_rhs = if arg_names.is_empty() {
        format!("primIO {prim_nm}")
    } else {
        format!("primIO ({prim_nm} {args_pat})")
    };

    let _ = writeln!(
        out,
        "%foreign \"C:{},{lib}\"\n{prim_nm} : {sig}\n\nexport\n{raw_nm} : {io_sig}\n{raw_nm} {args_pat} = {call_rhs}\n",
        op.symbol_name
    );
}

fn emit_public_module(contract: &SealedContract, transport_mod: &str) -> String {
    let mut s = String::new();
    let _ = writeln!(
        &mut s,
        "-- Generated public Rust2Idris binding module\n-- Contract SHA-256: {}\n-- Pinned rustc: {}\nmodule {}\n",
        contract.contract_sha256, contract.rustc_version, contract.module
    );
    s.push_str("import Data.Buffer\n");
    s.push_str("import Data.Fin\n");
    s.push_str("import Data.Maybe\n");
    s.push_str("import Data.Nat\n");
    s.push_str("import Data.So\n");
    s.push_str("import System.FFI\n");
    let _ = writeln!(&mut s, "import {transport_mod} as Transport\n");
    s.push_str("%default total\n\n");

    let expected_prefix = u64::from_str_radix(&contract.contract_sha256[..16], 16).unwrap_or(0);
    let _ = writeln!(
        &mut s,
        "public export\ncontractSha256 : String\ncontractSha256 = \"{}\"\n",
        contract.contract_sha256
    );
    let _ = writeln!(
        &mut s,
        "export\nverifyLoadedContract : IO Bool\nverifyLoadedContract = map (== {expected_prefix}) Transport.contractDigestPrefix\n"
    );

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

export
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

maxI64Nat : Nat
maxI64Nat = 9223372036854775807

"#,
    );

    if !contract.handles.is_empty() {
        s.push_str(
            r#"||| Sealed completion receipt for a rank-2 scoped Rust-owned resource.
export
data Closed : (0 r : Type) -> Type -> Type where
  MkClosed : a -> Closed r a

"#,
        );
        for h in &contract.handles {
            let _ = writeln!(
                &mut s,
                "export\ndata {} : (0 r : Type) -> Type where\n  Mk{} : AnyPtr -> {} r\n",
                h.name, h.name, h.name
            );
            let _ = writeln!(
                &mut s,
                "export\nfinish{} : (1 h : {} r) -> a -> IO (Closed r a)\nfinish{} (Mk{} ptr) val = do\n  _ <- Transport.drop{} ptr\n  pure (MkClosed val)\n",
                h.name, h.name, h.name, h.name, h.name
            );
        }
    }

    for op in &contract.operations {
        emit_public_op(&mut s, op);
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
    // Check if this operation borrows a handle via linear continuation.
    let borrowed_handle = op.params.iter().find_map(|p| match p {
        ParamContract::OpaqueHandle {
            index,
            handle_name,
            access: HandleAccess::BorrowShared,
            ..
        } => Some((*index, handle_name.clone())),
        _ => None,
    });

    if let Some((h_idx, h_name)) = borrowed_handle {
        emit_handle_borrow_method(out, op, h_idx, &h_name);
        return;
    }

    // Handle constructors use rank-2 linear continuation `with<AsName>`.
    match &op.returns {
        ReturnContract::OpaqueHandle { handle_name, .. } => {
            emit_handle_constructor(out, op, handle_name, false);
            return;
        }
        ReturnContract::ResultOpaqueHandle { handle_name, .. } => {
            emit_handle_constructor(out, op, handle_name, true);
            return;
        }
        _ => {}
    }

    // Standard value / slice / owned-buffer / error operations.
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
                    "  Just (sbuf{i}, slen{i}) <- Transport.stringToUtf8Buf str{i} | Nothing => pure (Left NullOwner)"
                ));
                raw_call_args.push(format!("sbuf{i}"));
                raw_call_args.push(format!("slen{i}"));
            }
            ParamContract::OpaqueHandle { .. } => {}
        }
    }

    let ret_sig = public_return_sig(&op.returns);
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
        "export\n{} : {prefix_implicits}{arg_part}{ret_sig}",
        op.as_name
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

    let raw_call = if raw_call_args.is_empty() {
        format!("Transport.raw_{}", op.as_name)
    } else {
        format!("Transport.raw_{} {}", op.as_name, raw_call_args.join(" "))
    };

    let _ = writeln!(out, "{} {full_pat} = do", op.as_name);

    // Check `Usize` inputs fit in signed 64-bit transport when returning Either BoundaryError.
    let returns_boundary = returns_boundary_error(&op.returns);
    let mut indent = String::from("  ");
    if returns_boundary {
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
    }
    for line in &prep_lines {
        out.push_str(&indent);
        out.push_str(line.trim_start());
        out.push('\n');
    }

    let mut body_buf = String::new();
    emit_public_return_body(&mut body_buf, &op.returns, &raw_call);
    for line in body_buf.lines() {
        let trimmed = line.strip_prefix("  ").unwrap_or(line);
        out.push_str(&indent);
        out.push_str(trimmed);
        out.push('\n');
    }
    out.push('\n');
}

fn returns_boundary_error(ret: &ReturnContract) -> bool {
    !matches!(ret, ReturnContract::Unit)
        && !matches!(ret, ReturnContract::Scalar(s) if *s != ScalarTy::Usize)
}

fn public_return_sig(ret: &ReturnContract) -> String {
    match ret {
        ReturnContract::Unit => "IO ()".to_owned(),
        ReturnContract::Scalar(ScalarTy::Usize) => "IO (Either BoundaryError Nat)".to_owned(),
        ReturnContract::Scalar(s) => format!("IO {}", s.idris_public_type()),
        ReturnContract::OptionScalar(ScalarTy::Usize) => {
            "IO (Either BoundaryError (Maybe Nat))".to_owned()
        }
        ReturnContract::OptionScalar(s) => {
            format!(
                "IO (Either BoundaryError (Maybe {}))",
                s.idris_public_type()
            )
        }
        ReturnContract::OptionIndex { haystack_param } => {
            format!("IO (Either BoundaryError (Maybe (Fin n{haystack_param})))")
        }
        ReturnContract::OptionPrefix {
            input_param,
            count_param,
        } => {
            // Note: `a<count_param>` must be bound in the type! Handled via named binder below.
            format!("IO (Either BoundaryError (Maybe (Window n{input_param} a{count_param})))")
        }
        ReturnContract::OwnedCopyBytes { .. } | ReturnContract::OwnedBytes => {
            "IO (Either BoundaryError (m ** SizedBuffer m))".to_owned()
        }
        ReturnContract::OwnedString => "IO (Either BoundaryError String)".to_owned(),
        ReturnContract::ResultOwnedBytes { .. } => {
            "IO (Either BoundaryError (Either String (m ** SizedBuffer m)))".to_owned()
        }
        ReturnContract::ResultOwnedString { .. } => {
            "IO (Either BoundaryError (Either String String))".to_owned()
        }
        ReturnContract::ResultScalar { ok, .. } => {
            format!(
                "IO (Either BoundaryError (Either String {}))",
                ok.idris_public_type()
            )
        }
        ReturnContract::OpaqueHandle { .. } | ReturnContract::ResultOpaqueHandle { .. } => {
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
            let decode = match s {
                ScalarTy::Bool => "(r /= 0)",
                _ => "(cast r)",
            };
            let _ = writeln!(
                out,
                "  pure (if r == -1 then Right Nothing else if r < 0 then Left InvalidExtent else Right (Just {decode}))"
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
        ReturnContract::OwnedCopyBytes { .. } | ReturnContract::OwnedBytes => {
            let _ = writeln!(out, "  res <- {raw_call}");
            out.push_str(
                "  st <- Transport.resStatus res\n\
                 \x20 if st /= 0\n\
                 \x20   then do Transport.resFree res; pure (Left InvalidExtent)\n\
                 \x20   else do\n\
                 \x20     mBuf <- Transport.extractResultBuffer res\n\
                 \x20     Transport.resFree res\n\
                 \x20     pure $ case mBuf of\n\
                 \x20       Just (b, len) => Right (len ** MkSized b)\n\
                 \x20       Nothing => Left InvalidExtent\n",
            );
        }
        ReturnContract::OwnedString => {
            let _ = writeln!(out, "  res <- {raw_call}");
            out.push_str(
                "  st <- Transport.resStatus res\n\
                 \x20 if st /= 0\n\
                 \x20   then do Transport.resFree res; pure (Left InvalidExtent)\n\
                 \x20   else do\n\
                 \x20     mStr <- Transport.extractResultString res\n\
                 \x20     Transport.resFree res\n\
                 \x20     pure $ maybe (Left InvalidExtent) Right mStr\n",
            );
        }
        ReturnContract::ResultOwnedBytes { .. } => {
            let _ = writeln!(out, "  res <- {raw_call}");
            out.push_str(
                "  st <- Transport.resStatus res\n\
                 \x20 if st == 0\n\
                 \x20   then do\n\
                 \x20     mBuf <- Transport.extractResultBuffer res\n\
                 \x20     Transport.resFree res\n\
                 \x20     pure $ case mBuf of\n\
                 \x20       Just (b, len) => Right (Right (len ** MkSized b))\n\
                 \x20       Nothing => Left InvalidExtent\n\
                 \x20   else if st == 1\n\
                 \x20     then do\n\
                 \x20       mErr <- Transport.extractResultString res\n\
                 \x20       Transport.resFree res\n\
                 \x20       pure (Right (Left (fromMaybe \"rust error\" mErr)))\n\
                 \x20     else do Transport.resFree res; pure (Left InvalidExtent)\n",
            );
        }
        ReturnContract::ResultOwnedString { .. } => {
            let _ = writeln!(out, "  res <- {raw_call}");
            out.push_str(
                "  st <- Transport.resStatus res\n\
                 \x20 if st == 0\n\
                 \x20   then do\n\
                 \x20     mStr <- Transport.extractResultString res\n\
                 \x20     Transport.resFree res\n\
                 \x20     pure $ maybe (Left InvalidExtent) (Right . Right) mStr\n\
                 \x20   else if st == 1\n\
                 \x20     then do\n\
                 \x20       mErr <- Transport.extractResultString res\n\
                 \x20       Transport.resFree res\n\
                 \x20       pure (Right (Left (fromMaybe \"rust error\" mErr)))\n\
                 \x20     else do Transport.resFree res; pure (Left InvalidExtent)\n",
            );
        }
        ReturnContract::ResultScalar { ok, .. } => {
            let _ = writeln!(out, "  res <- {raw_call}");
            let conv = match ok {
                ScalarTy::Bool => "(v /= 0)",
                _ => "(cast v)",
            };
            let _ = writeln!(
                out,
                "  st <- Transport.resStatus res\n\
                 \x20 if st == 0\n\
                 \x20   then do\n\
                 \x20     v <- Transport.resScalarI64 res\n\
                 \x20     Transport.resFree res\n\
                 \x20     pure (Right (Right {conv}))\n\
                 \x20   else if st == 1\n\
                 \x20     then do\n\
                 \x20       mErr <- Transport.extractResultString res\n\
                 \x20       Transport.resFree res\n\
                 \x20       pure (Right (Left (fromMaybe \"rust error\" mErr)))\n\
                 \x20     else do Transport.resFree res; pure (Left InvalidExtent)"
            );
        }
        ReturnContract::OpaqueHandle { .. } | ReturnContract::ResultOpaqueHandle { .. } => {}
    }
}

fn emit_handle_constructor(
    out: &mut String,
    op: &VerifiedOperation,
    handle_name: &str,
    fallible: bool,
) {
    let fn_name = format!("with{}", capitalize(&op.as_name));
    let mut implicits = Vec::new();
    let mut sig_args = Vec::new();
    let mut pat_args = Vec::new();
    let mut prep_lines = Vec::new();
    let mut raw_args = Vec::new();

    for p in &op.params {
        let i = p.index();
        match p {
            ParamContract::Scalar { ty, .. } => {
                sig_args.push(ty.idris_public_type().to_owned());
                pat_args.push(format!("a{i}"));
                raw_args.push(match ty {
                    ScalarTy::Bool => format!("(if a{i} then 1 else 0)"),
                    ScalarTy::Usize => format!("(cast a{i})"),
                    _ => format!("a{i}"),
                });
            }
            ParamContract::SharedByteSlice { .. } | ParamContract::OwnedCopyMutSlice { .. } => {
                let nv = format!("n{i}");
                implicits.push(format!("{{{nv} : Nat}}"));
                sig_args.push(format!("SizedBuffer {nv}"));
                pat_args.push(format!("(MkSized buf{i})"));
                raw_args.push(format!("buf{i}"));
                raw_args.push(format!("(cast {nv})"));
            }
            ParamContract::SharedStr { .. } => {
                sig_args.push("String".to_owned());
                pat_args.push(format!("str{i}"));
                prep_lines.push(format!(
                    "  Just (sbuf{i}, slen{i}) <- Transport.stringToUtf8Buf str{i} | Nothing => pure (Left NullOwner)"
                ));
                raw_args.push(format!("sbuf{i}"));
                raw_args.push(format!("slen{i}"));
            }
            ParamContract::OpaqueHandle { .. } => {}
        }
    }

    let imp_str = if implicits.is_empty() {
        String::new()
    } else {
        format!("{} -> ", implicits.join(" -> "))
    };
    let arg_str = if sig_args.is_empty() {
        String::new()
    } else {
        format!("{} -> ", sig_args.join(" -> "))
    };
    let ret_ty = if fallible {
        "IO (Either BoundaryError (Either String a))"
    } else {
        "IO (Either BoundaryError a)"
    };
    let _ = writeln!(
        out,
        "export\n{fn_name} : {imp_str}{arg_str}(1 body : {{0 r : Type}} -> (1 h : {handle_name} r) -> IO (Closed r a)) -> {ret_ty}"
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
    let full_pat = [imp_pats, pat_args, vec!["body".to_owned()]]
        .concat()
        .join(" ");
    let raw_call = if raw_args.is_empty() {
        format!("Transport.raw_{}", op.as_name)
    } else {
        format!("Transport.raw_{} {}", op.as_name, raw_args.join(" "))
    };
    let _ = writeln!(out, "{fn_name} {full_pat} = do");
    for line in &prep_lines {
        out.push_str(line);
        out.push('\n');
    }
    let _ = writeln!(out, "  res <- {raw_call}");
    out.push_str("  st <- Transport.resStatus res\n");
    out.push_str("  if st == 0\n    then do\n      ptr <- Transport.resTakeHandle res\n      Transport.resFree res\n      MkClosed out <- body {r = ()} (Mk");
    out.push_str(handle_name);
    out.push_str(" ptr)\n");
    if fallible {
        out.push_str(
            "      pure (Right (Right out))\n    else if st == 1\n      then do\n        mErr <- Transport.extractResultString res\n        Transport.resFree res\n        pure (Right (Left (fromMaybe \"rust error\" mErr)))\n      else do Transport.resFree res; pure (Left NullOwner)\n\n",
        );
    } else {
        out.push_str(
            "      pure (Right out)\n    else do Transport.resFree res; pure (Left NullOwner)\n\n",
        );
    }
}

fn emit_handle_borrow_method(out: &mut String, op: &VerifiedOperation, h_idx: usize, h_name: &str) {
    let mut implicits = Vec::new();
    let mut sig_args = Vec::new();
    let mut pat_args = Vec::new();
    let mut raw_args = Vec::new();

    for p in &op.params {
        let i = p.index();
        if i == h_idx {
            sig_args.push(format!("(1 h : {h_name} r)"));
            pat_args.push(format!("(Mk{h_name} hptr)"));
            raw_args.push("hptr".to_owned());
            continue;
        }
        match p {
            ParamContract::Scalar { ty, .. } => {
                sig_args.push(ty.idris_public_type().to_owned());
                pat_args.push(format!("a{i}"));
                raw_args.push(match ty {
                    ScalarTy::Bool => format!("(if a{i} then 1 else 0)"),
                    ScalarTy::Usize => format!("(cast a{i})"),
                    _ => format!("a{i}"),
                });
            }
            ParamContract::SharedByteSlice { .. } | ParamContract::OwnedCopyMutSlice { .. } => {
                let nv = format!("n{i}");
                implicits.push(format!("{{{nv} : Nat}}"));
                sig_args.push(format!("SizedBuffer {nv}"));
                pat_args.push(format!("(MkSized buf{i})"));
                raw_args.push(format!("buf{i}"));
                raw_args.push(format!("(cast {nv})"));
            }
            ParamContract::SharedStr { .. } => {
                sig_args.push("String".to_owned());
                pat_args.push(format!("str{i}"));
                raw_args.push(format!("sbuf{i}"));
                raw_args.push(format!("slen{i}"));
            }
            ParamContract::OpaqueHandle { .. } => {}
        }
    }

    let ans_ty = match &op.returns {
        ReturnContract::Scalar(ScalarTy::Usize) => "Either BoundaryError Nat".to_owned(),
        ReturnContract::Scalar(s) => s.idris_public_type().to_owned(),
        ReturnContract::OptionIndex { haystack_param } => {
            format!("Either BoundaryError (Maybe (Fin n{haystack_param}))")
        }
        ReturnContract::OwnedBytes => "Either BoundaryError (m ** SizedBuffer m)".to_owned(),
        ReturnContract::OwnedString => "Either BoundaryError String".to_owned(),
        _ => "Either BoundaryError Int64".to_owned(),
    };
    let imp_str = if implicits.is_empty() {
        String::new()
    } else {
        format!("{} -> ", implicits.join(" -> "))
    };
    let _ = writeln!(
        out,
        "export\n{} : {imp_str}{} -> (1 next : {ans_ty} -> (1 h : {h_name} r) -> IO (Closed r a)) -> IO (Closed r a)",
        op.as_name,
        sig_args.join(" -> ")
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
    let full_pat = [imp_pats, pat_args, vec!["next".to_owned()]]
        .concat()
        .join(" ");
    let raw_call = format!("Transport.raw_{} {}", op.as_name, raw_args.join(" "));
    let _ = writeln!(out, "{} {full_pat} = do", op.as_name);

    match &op.returns {
        ReturnContract::OptionIndex { haystack_param } => {
            let _ = writeln!(out, "  r <- {raw_call}");
            let _ = writeln!(
                out,
                "  let ans = if r == -1 then Right Nothing else if r < 0 then Left InvalidIndex else asBoundedIndex (cast r) n{haystack_param}"
            );
            let _ = writeln!(out, "  next ans (Mk{h_name} hptr)\n");
        }
        ReturnContract::Scalar(ScalarTy::Usize) => {
            let _ = writeln!(out, "  r <- {raw_call}");
            let _ = writeln!(
                out,
                "  let ans = if r < 0 then Left LengthOverflow else Right (cast r)"
            );
            let _ = writeln!(out, "  next ans (Mk{h_name} hptr)\n");
        }
        ReturnContract::Scalar(ScalarTy::Bool) => {
            let _ = writeln!(out, "  r <- {raw_call}");
            let _ = writeln!(out, "  next (r /= 0) (Mk{h_name} hptr)\n");
        }
        ReturnContract::Scalar(_) => {
            let _ = writeln!(out, "  r <- {raw_call}");
            let _ = writeln!(out, "  next r (Mk{h_name} hptr)\n");
        }
        ReturnContract::OwnedBytes => {
            let _ = writeln!(out, "  res <- {raw_call}");
            let _ = writeln!(
                out,
                "  st <- Transport.resStatus res\n\
                 \x20 ans <- if st /= 0\n\
                 \x20   then do Transport.resFree res; pure (Left InvalidExtent)\n\
                 \x20   else do\n\
                 \x20     mBuf <- Transport.extractResultBuffer res\n\
                 \x20     Transport.resFree res\n\
                 \x20     pure $ case mBuf of\n\
                 \x20       Just (b, len) => Right (len ** MkSized b)\n\
                 \x20       Nothing => Left InvalidExtent\n\
                 \x20 next ans (Mk{h_name} hptr)\n"
            );
        }
        ReturnContract::OwnedString => {
            let _ = writeln!(out, "  res <- {raw_call}");
            let _ = writeln!(
                out,
                "  st <- Transport.resStatus res\n\
                 \x20 ans <- if st /= 0\n\
                 \x20   then do Transport.resFree res; pure (Left InvalidExtent)\n\
                 \x20   else do\n\
                 \x20     mStr <- Transport.extractResultString res\n\
                 \x20     Transport.resFree res\n\
                 \x20     pure $ maybe (Left InvalidExtent) Right mStr\n\
                 \x20 next ans (Mk{h_name} hptr)\n"
            );
        }
        _ => {
            let _ = writeln!(out, "  r <- {raw_call}");
            let _ = writeln!(out, "  next (Right r) (Mk{h_name} hptr)\n");
        }
    }
}
