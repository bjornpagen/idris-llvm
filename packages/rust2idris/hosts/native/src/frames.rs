// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Account for all functions in the composed Rust import, including callbacks
//! whose addresses are stored in the reactor method tables.

use r2i_cargo::run_checked;
use r2i_contract::native::{Entry, Leaf};
use r2i_contract::{FrameObservation, Refusal, RefusalReason, TargetProfile};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

type Frames = BTreeMap<String, FrameObservation>;
type Exports<'a> = BTreeMap<&'a str, Entry>;

const GUIDANCE: &str = "use a freestanding Rust import with direct, acyclic calls and fixed stack frames";

fn reject<T>(what: &str, at: &str) -> Result<T, Refusal> {
    RefusalReason::AbiMismatch.err(what, at, GUIDANCE)
}

// Platform memory calls are charged to the outside stack reserve. Inspect
// machine symbols too, since LLVM can introduce libcalls during lowering.
fn external(name: &str) -> bool {
    matches!(
        name,
        "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "bcmp"
            | "idris_rt_panic"
            | "idris_rt_allocate"
            | "idris_rt_release"
            | "idris_rt_reactor_start"
            | "idris_rt_reactor_attach"
            | "idris_rt_reactor_collect"
            | "idris_rt_reactor_wake"
            | "idris_rt_reactor_adopt"
            | "idris_rt_reactor_connect"
            | "idris_rt_reactor_close"
            | "idris_rt_reactor_disarm"
            | "idris_rt_reactor_timer"
            | "idris_rt_reactor_io"
    )
}

fn run(cmd: &mut Command) -> Result<std::process::Output, Refusal> {
    let at = cmd.get_program().to_string_lossy().into_owned();
    run_checked(cmd, RefusalReason::AbiMismatch, "native inspection failed", &at, GUIDANCE)
}

fn symbols(llvm: &Path, unit: &Path, prefix: &str, defined: &BTreeSet<&str>) -> Result<bool, Refusal> {
    let out = run(Command::new(llvm.join("llvm-nm"))
        .args(["--extern-only", "-f", "posix"])
        .arg(unit))?;
    let mut expected = defined.clone();
    let mut reactor = false;
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let mut fields = line.split_ascii_whitespace();
        match (
            fields.next().and_then(|s| s.strip_prefix(prefix)),
            fields.next(),
        ) {
            (Some(s), Some("T")) if expected.remove(s) => (),
            (Some(s), Some("U")) if external(s) => reactor |= s.starts_with("idris_rt_reactor_"),
            _ => return reject("unregistered native symbol", line),
        }
    }
    if let Some(name) = expected.first() {
        return reject("missing native entry", name);
    }
    Ok(reactor)
}

// LLVM's graph includes an external caller node for exports and functions
// with escaping addresses. A declaration has a synthetic external callee.
// An actual instruction reaching that node is an unresolved call.
fn graph(text: &str, frames: &Frames, exports: &Exports) -> Result<(), Refusal> {
    let invalid = || Refusal::new("incomplete native call graph", "composed Rust bitcode", RefusalReason::AbiMismatch, GUIDANCE);
    let (graph, sccs) = text
        .split_once("SCCs for the program in PostOrder:\n")
        .ok_or_else(invalid)?;
    let mut nodes = BTreeSet::new();
    for block in graph.trim().split("\n\n") {
        let mut lines = block.lines();
        let head = lines.next().ok_or_else(invalid)?;
        if head.starts_with("Call graph node <<null function>>") {
            continue;
        }
        let caller = head
            .strip_prefix("Call graph node for function: '")
            .and_then(|s| s.split_once("'<<"))
            .ok_or_else(invalid)?
            .0;
        if !nodes.insert(caller)
            || !(frames.contains_key(caller) || external(caller) || caller.starts_with("llvm."))
        {
            return reject("no machine frame for native call graph vertex", caller);
        }
        for call in lines {
            if call.trim() == "CS<None> calls external node" && external(caller) {
                continue;
            }
            let Some(callee) = call
                .split_once("> calls function '")
                .and_then(|(_, s)| s.strip_suffix('\''))
            else {
                return reject("indirect call or inline assembly in native import", caller);
            };
            // Only adapter entries can enter the owner. Callbacks cannot
            // start another task or reenter dispatch through another export.
            let allowed = match callee {
                "idris_rt_allocate" => matches!(exports.get(caller), Some(Entry::Start)),
                "idris_rt_reactor_start"
                | "idris_rt_reactor_attach"
                | "idris_rt_reactor_collect" => matches!(
                    exports.get(caller),
                    Some(
                        Entry::Start
                            | Entry::Poll
                            | Entry::Wait
                            | Entry::Request
                            | Entry::Cancel
                            | Entry::Close
                    )
                ),
                _ => {
                    !exports.contains_key(callee)
                        && (frames.contains_key(callee)
                            || external(callee)
                            || callee.starts_with("llvm."))
                }
            };
            if !allowed {
                return reject("unbound call or reentry into a native import", &format!("{caller} -> {callee}"));
            }
        }
    }
    if !frames.keys().all(|name| nodes.contains(name.as_str())) {
        return Err(invalid());
    }
    // Each strongly connected component must be one known function without
    // a self-edge. Every distinct frame can then be charged at most once.
    for row in sccs.lines() {
        let (_, member) = row
            .strip_prefix("SCC #")
            .and_then(|s| s.split_once(": "))
            .ok_or_else(invalid)?;
        if member != "external node" && !nodes.remove(member) {
            return reject("recursive or unresolved native component", member);
        }
    }
    if !nodes.is_empty() {
        return Err(invalid());
    }
    Ok(())
}

fn frame(document: &str, stack_align: u64) -> Option<FrameObservation> {
    let (_, frame) = document.split_once("\nframeInfo:\n")?;
    let (info, _) = frame.split_once("\nbody:")?;
    let fields = info.lines().map_while(|line| line.strip_prefix("  "));
    let field = |key: &str| {
        fields
            .clone()
            .find_map(|l| l.strip_prefix(key).map(str::trim))
    };
    if field("hasOpaqueSPAdjustment:")? != "false"
        || info.contains("type: variable-sized")
        || field("maxAlignment:")?.parse::<u64>().ok()? > stack_align
        || info.lines().any(|line| {
            let s = line.trim();
            (s.starts_with("stackSizeZPR:") || s.starts_with("stackSizePPR:")) && !s.ends_with(" 0")
        })
    {
        return None;
    }
    Some(FrameObservation {
        fixed_bytes: field("stackSize:")?.parse().ok()?,
        has_calls: field("hasCalls:")?.parse().ok()?,
        has_tail_call: field("hasTailCall:")?.parse().ok()?,
        has_opaque_sp_adjustment: false,
    })
}

pub(super) fn inspect(
    llvm: &Path,
    bc: &Path,
    temp: &Path,
    target: &TargetProfile,
    leaves: &[Leaf],
    helpers: &[String],
) -> Result<(Frames, bool), Refusal> {
    let exports: Exports = leaves
        .iter()
        .map(|leaf| (leaf.symbol.as_str(), leaf.entry))
        .collect();
    let defined = exports.keys().copied().chain(helpers.iter().map(String::as_str)).collect();
    let layout = || target.data_layout.split('-');
    let prefix = if layout().any(|part| part == "m:o") {
        "_"
    } else {
        ""
    };
    let stack_align = layout()
        .find_map(|s| s.strip_prefix('S')?.parse::<u64>().ok())
        .ok_or_else(|| Refusal::new("unknown native stack alignment", &target.data_layout, RefusalReason::AbiMismatch, GUIDANCE))?
        / 8;
    let reactor = symbols(llvm, bc, prefix, &defined)?;
    let cpu = if target.is_wasm64() {
        target.runtime.as_ref().map_or("generic", |r| r.cpu.as_str())
    } else {
        target
            .runtime
            .as_ref()
            .ok_or_else(|| {
                Refusal::new("missing runtime profile", &target.llvm_target, RefusalReason::AbiMismatch, GUIDANCE)
            })?
            .cpu
            .as_str()
    };
    let llc = |mode: &str, output: &Path| {
        run(Command::new(llvm.join("llc"))
            .args([
                "-O3",
                &format!("-mtriple={}", target.llvm_target),
                &format!("-mcpu={cpu}"),
                mode,
            ])
            .arg(bc)
            .arg("-o")
            .arg(output))
    };
    let mir = llc("-stop-after=prolog-epilog", Path::new("-"))?;
    let mir = String::from_utf8_lossy(&mir.stdout);
    let mut docs = mir.split("\n---\n");
    let ir = docs.next().unwrap_or_default();
    if ir.contains("@llvm.global_ctors")
        || ir.contains("@llvm.global_dtors")
        || ir.contains("module asm ")
        || ir.contains(" thread_local")
        || ir.contains(" personality ")
        || ir.contains(" invoke ")
    {
        return reject("native import requires startup, TLS, assembly or unwinding", &target.llvm_target);
    }
    let mut frames = Frames::new();
    for doc in docs {
        let name = doc
            .lines()
            .next()
            .and_then(|s| s.strip_prefix("name:"))
            .unwrap_or("")
            .trim()
            .trim_matches('\'');
        let Some(obs) = frame(doc, stack_align) else {
            return reject("opaque, variable or incomplete native frame", name);
        };
        if name.is_empty()
            || !name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"_.$".contains(&b))
            || frames.insert(name.to_owned(), obs).is_some()
        {
            return reject("ambiguous native machine function", name);
        }
    }
    let dag = run(Command::new(llvm.join("opt"))
        .args(["-passes=print-callgraph,print-callgraph-sccs", "-disable-output"])
        .arg(bc))?;
    graph(&String::from_utf8_lossy(&dag.stderr), &frames, &exports)?;
    let object = temp.join("import.o");
    llc("-filetype=obj", &object)?;
    if reactor != symbols(llvm, &object, prefix, &defined)? {
        return reject("reactor references changed during code generation", &target.llvm_target);
    }
    Ok((frames, reactor))
}
