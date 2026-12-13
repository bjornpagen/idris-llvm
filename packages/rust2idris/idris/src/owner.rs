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
    let tags = futures
        .iter()
        .map(|(op, _)| format!("Op_{}", op.as_name))
        .collect::<Vec<_>>();
    let _ = writeln!(dst, "data Operation = {}\n", tags.join(" | "));
    for (entry, method) in [
        (Entry::Poll, "Poll"),
        (Entry::Wait, "Wait"),
        (Entry::Request, "Request"),
        (Entry::Cancel, "Cancel"),
    ] {
        let _ = writeln!(dst, "step{method} : Operation -> Bits64 -> IO Bits64");
        for ((op, _), tag) in futures.iter().zip(&tags) {
            let _ = writeln!(
                dst,
                "step{method} {tag} key = primIO (prim__{} key)",
                entry.idris(op)
            );
        }
        dst.push('\n');
    }
    dst.push_str(include_str!("owner.idr"));
    dst.push('\n');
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
    for p in &op.params {
        let ParamContract::Scalar { index: i, ty, .. } = p else {
            unreachable!()
        };
        let _ = write!(sig, "{} -> ", ty.idris_public_type());
        let _ = write!(args, " a{i}");
        match ty {
            ScalarTy::Bool => {
                let _ = write!(params, " (if a{i} then 1 else 0)");
            }
            ScalarTy::Usize => {
                let _ = write!(params, " (cast a{i})");
                let _ = write!(start, "if a{i} > 9223372036854775807 then pure 0 else ");
            }
            _ => {
                let _ = write!(params, " a{i}");
            }
        }
    }
    let _ = write!(start, "primIO (prim__{}{params})", Entry::Start.idris(op));
    let value = |ty: &ScalarTy| match ty {
        ScalarTy::Bool => "(the Bits32 (cast word) /= 0)",
        _ => "(cast word)",
    };
    let (ty, ok, error) = match result {
        FutureOutput::Unit => ("()".to_string(), "()".to_string(), ""),
        FutureOutput::Value(s) => (s.idris_public_type().to_string(), value(s).to_owned(), ""),
        FutureOutput::Fallible(s) => (
            format!("(Either Int32 {})", s.idris_public_type()),
            format!("(Right {})", value(s)),
            "    4 => Completed (Left (cast word))\n",
        ),
    };
    let _ = writeln!(
        dst,
        r#"
decode{title} : Bits64 -> Outcome {ty}
decode{title} word =
  case word `div` 4294967296 of
    1 => Completed {ok}
    2 => Cancelled
{error}    _ => DriverError (cast word)

export
with{title} : {sig}({{0 s, k : Type}} -> (1 t : Task s k Running {ty}) ->
                    LinearAction (Receipt s k {ty})) -> IO (Outcome {ty})
with{title}{args} body = scoped {tag} ({start}) decode{title} body

export
{name} : {sig}IO (Outcome {ty})
{name}{args} = with{title}{args} (\t => await t)
"#
    );
}
