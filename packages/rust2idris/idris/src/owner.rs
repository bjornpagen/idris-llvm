// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::capitalize;
use r2i_contract::native::Entry;
use r2i_contract::{
    FutureOutput, ParamContract, ReturnContract, ScalarTy, SealedContract, VerifiedOperation,
};
use std::fmt::Write;

pub fn present(contract: &SealedContract) -> bool {
    contract
        .operations
        .iter()
        .any(|op| matches!(op.returns, ReturnContract::Owner(_)))
}

pub fn emit(dst: &mut String, contract: &SealedContract, offset: u64) {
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
    let tags = futures
        .iter()
        .map(|(op, _)| format!("Op_{}", op.as_name))
        .collect::<Vec<_>>();
    let _ = writeln!(dst, "data Operation = {}\n", tags.join(" | "));
    let _ = writeln!(dst, "receiptOffset : Int\nreceiptOffset = {offset}\n");
    for (entry, method) in [
        (Entry::Poll, "Poll"),
        (Entry::Wait, "Wait"),
        (Entry::Request, "Request"),
        (Entry::Cancel, "Cancel"),
    ] {
        let _ = writeln!(
            dst,
            "step{method} : Operation -> Bits64 -> Buffer -> IO Bits64"
        );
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
            let constructor = futures.iter().find(|(_, output)| matches!(output, FutureOutput::Open{handle, ..} if handle == name)).unwrap().0;
            let close = Entry::Close.idris(constructor);
            let _ = writeln!(
                dst,
                r#"
export
data {name} : (0 s : Type) -> Type where
  Mk{name} : Bits64 -> Buffer -> {name} s

retire{name} : Bits64 -> IO Bits64
retire{name} key = primIO (prim__{close} key)

export
close{name} : (1 h : {name} s) -> a -> LinearAction (Closed s a)
close{name} (Mk{name} key _) value = Action $ do
  code <- retire{name} key
  pure (Finished (if code == 0 then Completed value else DriverError (cast code)))
"#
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
        (
            "Bits64 -> ",
            " key",
            "(Maybe Bits64)",
            "Nothing",
            "map Just $ ",
        )
    } else {
        ("", "", "Bits64", "0", "")
    };
    for p in &op.params {
        let i = p.index();
        if matches!(p, ParamContract::OpaqueHandle { .. }) {
            params.push_str(" key");
            continue;
        }
        let _ = write!(args, " a{i}");
        let ty = match p {
            ParamContract::Scalar { ty, .. } => ty,
            ParamContract::SharedByteSlice { .. } => {
                sig.push_str("Buffer -> ");
                let _ = writeln!(start, "  n{i} <- rawSize a{i}");
                let _ = write!(params, " a{i} (cast n{i})");
                continue;
            }
            ParamContract::SharedStr { .. } => {
                sig.push_str("String -> ");
                let _ = writeln!(
                    start,
                    "  Just (b{i}, n{i}) <- stringToUtf8Buf a{i} | Nothing => pure {failed}"
                );
                let _ = write!(params, " b{i} n{i}");
                continue;
            }
            _ => unreachable!(),
        };
        let _ = write!(sig, "{} -> ", ty.idris_public_type());
        match ty {
            ScalarTy::Bool => {
                let _ = write!(params, " (if a{i} then 1 else 0)");
            }
            ScalarTy::Usize => {
                let _ = write!(params, " (cast a{i})");
                let _ = writeln!(
                    start,
                    "  True <- pure (a{i} <= 9223372036854775807) | False => pure {failed}"
                );
            }
            _ => {
                let _ = write!(params, " a{i}");
            }
        }
    }
    let _ = write!(
        start,
        "  {wrap}primIO (prim__{}{params})",
        Entry::Start.idris(op)
    );
    let _ = writeln!(
        dst,
        "start{title} : {held}{sig}IO {result_ty}\nstart{title}{key}{args} = do\n{start}\n"
    );
    let bytes = op.receipt_bytes();
    if let FutureOutput::Open { handle, fallible } = result {
        let (ret, success, failure) = if *fallible {
            (
                "(Either Int32 a)",
                "mapOutcome Right result",
                "    4 => map (Completed . Left) (getInt32 output receiptOffset)\n",
            )
        } else {
            ("a", "result", "")
        };
        let body = format!("({{0 r : Type}} -> (1 h : {handle} r) -> LinearAction (Closed r a))");
        let _ = writeln!(
            dst,
            r#"opened{title} : {body} -> Bits64 -> Buffer -> IO (Outcome {ret})
opened{title} use status output =
  case status of
    1 => do
      key <- getBits64 output (receiptOffset + 8)
      Finished result <- execute (use {{r = ()}} (Mk{handle} key output))
      pure ({success})
    2 => pure Cancelled
    3 => map DriverError (getInt32 output receiptOffset)
{failure}    _ => pure (DriverError (-2))

export
with{title} : {sig}({{0 s, k : Type}} -> (1 t : Task s k Running ()) -> LinearAction (Receipt s k ())) ->
              {body} -> IO (Outcome {ret})
with{title}{args} drive use = scoped {tag} {bytes} (start{title}{args}) (opened{title} use) drive

export
{name} : {sig}{body} -> IO (Outcome {ret})
{name}{args} use = with{title}{args} (\t => await t) use
"#
        );
        return;
    }
    let public = |ty: &ScalarTy| {
        if *ty == ScalarTy::Usize {
            "Bits64"
        } else {
            ty.idris_public_type()
        }
    };
    let value = |ty: &ScalarTy| match ty {
        ScalarTy::Bool => "map (/= 0) (getBits8 output receiptOffset)".to_owned(),
        ScalarTy::Usize => "getBits64 output receiptOffset".to_owned(),
        _ => format!("get{} output receiptOffset", ty.transport().idris_name()),
    };
    let (ty, ok, error) = match result {
        FutureOutput::Unit => ("()".to_string(), "pure (Completed ())".to_string(), ""),
        FutureOutput::Value(s) | FutureOutput::Item(s) => (
            public(s).to_string(),
            format!("map Completed ({})", value(s)),
            "",
        ),
        FutureOutput::Fallible(s) => (
            format!("(Either Int32 {})", s.as_ref().map_or("()", public)),
            format!(
                "map (Completed . Right) ({})",
                s.as_ref().map_or_else(|| "pure ()".to_owned(), value)
            ),
            "    4 => map (Completed . Left) (getInt32 output receiptOffset)\n",
        ),
        FutureOutput::Open { .. } => unreachable!(),
    };
    let _ = writeln!(
        dst,
        r#"
decode{title} : Bits64 -> Buffer -> IO (Outcome {ty})
decode{title} status output =
  case status of
    1 => {ok}
    2 => pure Cancelled
    3 => map DriverError (getInt32 output receiptOffset)
{error}    _ => pure (DriverError (-2))
"#
    );
    if let Some(handle) = op.receiver() {
        let _ = writeln!(
            dst,
            r#"
export
with{title} : (1 h : {handle} s) -> {sig}({{0 r, k : Type}} -> (1 t : Task r k Running {ty}) ->
                    LinearAction (Receipt r k {ty})) -> LinearAction (Advance s ({handle} s) {ty})
with{title} (Mk{handle} key output){args} body =
  advance {tag} output (start{title} key{args}) (retire{handle} key) Mk{handle} decode{title} body

export
{name} : (1 h : {handle} s) -> {sig}LinearAction (Advance s ({handle} s) {ty})
{name} h{args} = with{title} h{args} (\t => await t)
"#
        );
        return;
    }
    let _ = writeln!(
        dst,
        r#"

export
with{title} : {sig}({{0 s, k : Type}} -> (1 t : Task s k Running {ty}) ->
                    LinearAction (Receipt s k {ty})) -> IO (Outcome {ty})
with{title}{args} body = scoped {tag} {bytes} (start{title}{args}) decode{title} body

export
{name} : {sig}IO (Outcome {ty})
{name}{args} = with{title}{args} (\t => await t)
"#
    );
}
