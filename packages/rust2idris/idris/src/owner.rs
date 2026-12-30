// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{capitalize, scalar_arg_expr};
use r2i_contract::native::Entry;
use r2i_contract::{
    FutureOutput, ParamContract, ReturnContract, ScalarTy, SealedContract, VerifiedOperation,
};
use std::fmt::Write;

pub fn emit(dst: &mut String, contract: &SealedContract) {
    let futures: Vec<_> = contract
        .operations
        .iter()
        .filter_map(|op| match &op.returns {
            ReturnContract::Owner(result) => Some((op, result)),
            _ => None,
        })
        .collect();
    if futures.is_empty() {
        return;
    }
    let tags: Vec<_> = futures.iter().map(|(op, _)| format!("Op_{}", op.as_name)).collect();
    let _ = writeln!(dst, "data Operation = {}\n", tags.join(" | "));
    for (entry, method) in [
        (Entry::Poll, "Poll"),
        (Entry::Wait, "Wait"),
        (Entry::Request, "Request"),
        (Entry::Cancel, "Cancel"),
    ] {
        let _ = writeln!(dst, "step{method} : Operation -> Bits64 -> Buffer -> IO Bits64");
        for ((op, _), tag) in futures.iter().zip(&tags) {
            let _ = writeln!(
                dst,
                "step{method} {tag} key output = primIO (prim__{} key output {})",
                entry.idris(op),
                op.receipt_bytes()
            );
        }
        dst.push('\n');
    }
    dst.push_str(include_str!("owner.idr"));
    dst.push('\n');
    if !contract.handles.is_empty() {
        dst.push_str(include_str!("retained.idr"));
        for h in &contract.handles {
            let name = &h.name;
            let constructor = futures
                .iter()
                .find(|(_, output)| matches!(output, FutureOutput::Open { handle, .. } if handle == name))
                .unwrap()
                .0;
            let close = Entry::Close.idris(constructor);
            let _ = writeln!(
                dst,
                "\nexport\ndata {name} : (0 s : Type) -> Type where\n  Mk{name} : Bits64 -> Buffer -> {name} s\n\n\
                 retire{name} : Bits64 -> IO Bits64\nretire{name} key = primIO (prim__{close} key)\n\n\
                 export\nclose{name} : (1 h : {name} s) -> a -> LinearAction (Closed s a)\n\
                 close{name} (Mk{name} key _) value = Action $ do\n  code <- retire{name} key\n  pure (Finished (if code == 0 then Completed value else DriverError (cast code)))\n"
            );
        }
    }
    for ((op, result), tag) in futures.iter().zip(tags) {
        emit_operation(dst, op, result, &tag);
    }
}

fn emit_operation(dst: &mut String, op: &VerifiedOperation, result: &FutureOutput, tag: &str) {
    let name = &op.as_name;
    let title = capitalize(name);
    let mut sig = String::new();
    let mut args = String::new();
    let mut params = String::new();
    let mut start = String::new();
    let (held, key, result_ty, failed, wrap) = if op.receiver().is_some() {
        ("Bits64 -> ", " key", "(Maybe Bits64)", "Nothing", "map Just $ ")
    } else {
        ("", "", "Bits64", "0", "")
    };
    for p in &op.params {
        let i = p.index();
        match p {
            ParamContract::OpaqueHandle { .. } => params.push_str(" key"),
            ParamContract::SharedByteSlice { .. } => {
                let _ = write!(args, " a{i}");
                sig.push_str("Buffer -> ");
                let _ = writeln!(start, "  n{i} <- rawSize a{i}");
                let _ = write!(params, " a{i} (cast n{i})");
            }
            ParamContract::SharedStr { .. } => {
                let _ = write!(args, " a{i}");
                sig.push_str("String -> ");
                let _ = writeln!(start, "  Just (b{i}, n{i}) <- stringToUtf8Buf a{i} | Nothing => pure {failed}");
                let _ = write!(params, " b{i} n{i}");
            }
            ParamContract::Scalar { ty, .. } => {
                let var = format!("a{i}");
                let _ = write!(args, " {var}");
                let _ = write!(sig, "{} -> ", ty.idris_public_type());
                if *ty == ScalarTy::Usize {
                    let _ = writeln!(start, "  True <- pure ({var} <= 9223372036854775807) | False => pure {failed}");
                }
                let _ = write!(params, " {}", scalar_arg_expr(*ty, &var));
            }
            ParamContract::OwnedCopyMutSlice { .. } => unreachable!(),
        }
    }
    let _ = writeln!(
        dst,
        "start{title} : {held}{sig}IO {result_ty}\nstart{title}{key}{args} = do\n{start}  {wrap}primIO (prim__{}{params})\n",
        Entry::Start.idris(op)
    );

    let public = |ty: &ScalarTy| if *ty == ScalarTy::Usize { "Bits64" } else { ty.idris_public_type() };
    let value = |ty: &ScalarTy| match ty {
        ScalarTy::Bool => "map (/= 0) (getBits8 output 0)".to_owned(),
        ScalarTy::Usize => "getBits64 output 0".to_owned(),
        _ => format!("get{} output 0", ty.transport().idris_name()),
    };

    let (decoder, decoder_sig, decoder_pat, ty, ok, fallible) = match result {
        FutureOutput::Open { handle, fallible } => {
            let (ret, success) = if *fallible {
                ("(Either Int32 a)", "mapOutcome Right result")
            } else {
                ("a", "result")
            };
            let body = format!("({{0 r : Type}} -> (1 h : {handle} r) -> LinearAction (Closed r a))");
            let ok = format!(
                "do\n      key <- getBits64 output 8\n      Finished result <- execute (use {{r = ()}} (Mk{handle} key output))\n      pure ({success})"
            );
            (
                format!("opened{title}"),
                format!("{body} -> "),
                " use",
                ret.to_owned(),
                ok,
                *fallible,
            )
        }
        FutureOutput::Unit => (format!("decode{title}"), String::new(), "", "()".into(), "pure (Completed ())".into(), false),
        FutureOutput::Value(s) | FutureOutput::Item(s) => (
            format!("decode{title}"),
            String::new(),
            "",
            public(s).into(),
            format!("map Completed ({})", value(s)),
            false,
        ),
        FutureOutput::Fallible(s) => (
            format!("decode{title}"),
            String::new(),
            "",
            format!("(Either Int32 {})", s.as_ref().map_or("()", public)),
            format!("map (Completed . Right) ({})", s.as_ref().map_or_else(|| "pure ()".to_owned(), value)),
            true,
        ),
    };
    let error = if fallible { "    4 => map (Completed . Left) (getInt32 output 0)\n" } else { "" };
    let _ = writeln!(
        dst,
        "{decoder} : {decoder_sig}Bits64 -> Buffer -> IO (Outcome {ty})\n\
         {decoder}{decoder_pat} status output =\n  case status of\n    1 => {ok}\n    2 => pure Cancelled\n    3 => map DriverError (getInt32 output 0)\n{error}    _ => pure (DriverError (-2))\n"
    );

    if let Some(handle) = op.receiver() {
        let _ = writeln!(
            dst,
            "export\nwith{title} : (1 h : {handle} s) -> {sig}({{0 r, k : Type}} -> (1 t : Task r k Running {ty}) ->\n                    LinearAction (Receipt r k {ty})) -> LinearAction (Advance s ({handle} s) {ty})\n\
             with{title} (Mk{handle} key output){args} body =\n  advance {tag} output (start{title} key{args}) (retire{handle} key) Mk{handle} {decoder} body\n\n\
             export\n{name} : (1 h : {handle} s) -> {sig}LinearAction (Advance s ({handle} s) {ty})\n\
             {name} h{args} = with{title} h{args} (\\t => await t)\n"
        );
    } else if let FutureOutput::Open { handle, .. } = result {
        let bytes = op.receipt_bytes();
        let body = format!("({{0 r : Type}} -> (1 h : {handle} r) -> LinearAction (Closed r a))");
        let _ = writeln!(
            dst,
            "export\nwith{title} : {sig}({{0 s, k : Type}} -> (1 t : Task s k Running ()) -> LinearAction (Receipt s k ())) ->\n              {body} -> IO (Outcome {ty})\n\
             with{title}{args} drive use = scoped {tag} {bytes} (start{title}{args}) ({decoder} use) drive\n\n\
             export\n{name} : {sig}{body} -> IO (Outcome {ty})\n\
             {name}{args} use = with{title}{args} (\\t => await t) use\n"
        );
    } else {
        let bytes = op.receipt_bytes();
        let _ = writeln!(
            dst,
            "export\nwith{title} : {sig}({{0 s, k : Type}} -> (1 t : Task s k Running {ty}) ->\n                    LinearAction (Receipt s k {ty})) -> IO (Outcome {ty})\n\
             with{title}{args} body = scoped {tag} {bytes} (start{title}{args}) {decoder} body\n\n\
             export\n{name} : {sig}IO (Outcome {ty})\n\
             {name}{args} = with{title}{args} (\\t => await t)\n"
        );
    }
}
