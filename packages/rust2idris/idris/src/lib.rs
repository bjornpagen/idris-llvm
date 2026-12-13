// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Idris 2 code generator for stock Chez and sealed native imports.
//!
//! Emits two strictly separated modules per [`SealedContract`]:
//! - `<Module>.Internal.Chez` — private `%foreign "C:..."` transport using `Int64`/`Bits8`/`Buffer`/`AnyPtr`
//!   (never 32-bit `Int`).
//! - `<Module>` — `%default total`, zero `believe_me`, zero raw pointers/FFI, reflected `<` bounds proofs
//!   (`Fin n`, live `Window n k`, `before`), typed `BoundaryError` vs domain absence/errors, and sealed
//!   linear continuations for Rust-owned opaque handles.

use r2i_contract::native::{Entry, Transport};
use r2i_contract::{
    HandleFamily, HostKind, NATIVE_BUFFER_HEADER_BYTES, NativeDescriptor, ParamContract, Refusal,
    ReturnContract, ScalarTy, SealedContract, VerifiedOperation,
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
    Ok(package(contract, "Chez", |name| {
        emit_transport_module(contract, name, dylib_stem)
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
    package(contract, if hosted { "Chez" } else { "Native" }, |name| {
        let mut s = format!("module {name}\n\n");
        if needs_utf8_buf_helper(contract) {
            s.push_str("import Data.Buffer\nimport Data.String\n");
        } else if needs_sized_buffers(contract) || owner::present(contract) {
            s.push_str("import Data.Buffer\n");
        }
        s.push_str("\n%default total\n\n");
        emit_utf8_helper(&mut s, contract);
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
            let pat: String = (0..args.len()).map(|i| format!(" a{i}")).collect();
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
            let raw = match leaf.entry {
                Entry::Digest => leaf.idris_name.clone(),
                Entry::Direct => format!("raw_{}", leaf.idris_name),
                _ => continue,
            };
            let _ = writeln!(
                s,
                "export\n{raw} : {sig}IO {ret}\n{raw}{pat} = primIO ({prim}{pat})\n"
            );
        }
        owner::emit(&mut s, contract, offset);
        s
    })
}

fn package(
    contract: &SealedContract,
    host: &str,
    generate: impl FnOnce(&str) -> String,
) -> GeneratedIdrisPackage {
    let mod_path = contract.module.replace('.', "/");
    let public_module_relpath = format!("src/{mod_path}.idr");
    let transport_module_name = format!("{}.Internal.{host}", contract.module);
    let transport_module_relpath = format!("src/{mod_path}/Internal/{host}.idr");

    let transport_module_source = generate(&transport_module_name);
    let public_module_source = emit_public_module(contract, &transport_module_name);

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

fn emit_utf8_helper(s: &mut String, contract: &SealedContract) {
    if needs_utf8_buf_helper(contract) {
        s.push_str(include_str!("utf8.idr"));
        s.push('\n');
    }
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

    emit_utf8_helper(&mut s, contract);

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
        || needs_owned_result_ffi(contract)
        || contract.operations.iter().any(|op| {
            matches!(
                op.returns,
                ReturnContract::OptionScalar(_) | ReturnContract::Scalar(ScalarTy::Usize)
            )
        });
    if sized {
        s.push_str("import Data.Buffer\nimport Data.Fin\nimport Data.Nat\nimport Data.So\n");
    }
    if boundary {
        s.push_str("import Data.Maybe\n");
    }
    if needs_owned_result_ffi(contract) {
        s.push_str("import System.FFI\n");
    }
    let visibility = if owner::present(contract) {
        "public "
    } else {
        ""
    };
    let _ = writeln!(&mut s, "import {visibility}{transport_mod} as Transport\n");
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

    if contract.handles.iter().any(|h| h.owner_type.is_none()) {
        s.push_str(
            r#"||| Sealed completion receipt for a rank-2 scoped Rust-owned resource.
export
data Closed : (0 r : Type) -> Type -> Type where
  MkClosed : a -> Closed r a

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
                "export\nfinish{} : (1 h : {} r) -> a -> IO (Closed r a)\nfinish{} (Mk{} ptr) val = do\n  _ <- Transport.drop{} ptr\n  pure (MkClosed val)\n",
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
                    "  Just (sbuf{i}, slen{i}) <- Transport.stringToUtf8Buf str{i} | Nothing => pure (Left NullOwner)"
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

    let raw_call = if raw_call_args.is_empty() {
        format!("Transport.raw_{}", op.as_name)
    } else {
        format!("Transport.raw_{} {}", op.as_name, raw_call_args.join(" "))
    };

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
        ReturnContract::Owner(_)
        | ReturnContract::OpaqueHandle { .. }
        | ReturnContract::ResultOpaqueHandle { .. } => {}
    }
}

fn emit_handle_result(out: &mut String, raw_call: &str, handle_name: &str, fallible: bool) {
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
