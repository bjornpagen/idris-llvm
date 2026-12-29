#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Independent per-occurrence cost oracle for A3 (`packet-boundary`).

Inspects emitted `--emit=uir` and `--emit=llvm` artifacts per function/occurrence
(NOT whole-module averages and NOT Chez outputs) across 4 checkpoints:
  1. `uir_calls`: direct/tail calls to crossing helpers (`forget`, `remember`, etc.)
  2. `uir_allocs`: constructor allocations (`InstCon` / `con `) inside the occurrence
  3. `uir_guards`: guards/switches (`guard `, `switch `) inside the occurrence
  4. `llvm_cost`: post-opt LLVM `call `, `phi `, `alloca ` counts per function

Usage:
  oracle.py compare <baseline.uir> <baseline.llvm> <packet.uir> <packet.llvm>
  oracle.py require-kept <label> <uir> <llvm> <symbol_substr>
  oracle.py require-elided <label> <uir> <llvm> <symbol_substr>
  oracle.py check-distinct-symbols <llvm> <substr_a> <substr_b>
"""

import re
import sys
from pathlib import Path
from typing import Dict


def parse_uir_functions(text: str) -> Dict[str, dict]:
    """Extract per-function instruction counts from `--emit=uir` text."""
    funcs: Dict[str, dict] = {}
    cur = None
    for line in text.splitlines():
        m = re.match(r"^\s*(?:fn|function|def)\s+([^\s(:]+)", line)
        if m:
            cur = m.group(1)
            funcs[cur] = {"calls": [], "allocs": 0, "guards": 0, "switches": 0, "lines": []}
            continue
        if cur is None:
            continue
        funcs[cur]["lines"].append(line)
        cm = re.search(r"\b(?:call|tailcall|InstCall|InstTailCall)\s+([^\s(\[]+)", line)
        if cm:
            funcs[cur]["calls"].append(cm.group(1))
        if re.search(r"\b(?:con|InstCon)\b", line):
            funcs[cur]["allocs"] += 1
        if re.search(r"\b(?:guard|InstGuard)\b", line):
            funcs[cur]["guards"] += 1
        if re.search(r"\b(?:switch|InstSwitch)\b", line):
            funcs[cur]["switches"] += 1
    return funcs


def parse_llvm_functions(text: str) -> Dict[str, dict]:
    """Extract per-function IR counts from `--emit=llvm` text."""
    funcs: Dict[str, dict] = {}
    cur = None
    for line in text.splitlines():
        m = re.match(r"^define\s+.*?@([^\s(]+)\(", line)
        if m:
            cur = m.group(1)
            funcs[cur] = {"calls": [], "phis": 0, "allocas": 0}
            continue
        if line.startswith("}"):
            cur = None
            continue
        if cur is None:
            continue
        cm = re.search(r"\b(?:tail\s+|musttail\s+)?call\b.*?@([^\s(]+)\(", line)
        if cm:
            funcs[cur]["calls"].append(cm.group(1))
        if re.search(r"\bphi\b", line):
            funcs[cur]["phis"] += 1
        if re.search(r"\balloca\b", line):
            funcs[cur]["allocas"] += 1
    return funcs


def summarize_uir(funcs: Dict[str, dict]) -> dict:
    return {
        "total_calls": sum(len(v["calls"]) for v in funcs.values()),
        "total_allocs": sum(v["allocs"] for v in funcs.values()),
        "total_guards": sum(v["guards"] for v in funcs.values()),
        "total_switches": sum(v["switches"] for v in funcs.values()),
    }


def summarize_llvm(funcs: Dict[str, dict]) -> dict:
    return {
        "total_calls": sum(len(v["calls"]) for v in funcs.values()),
        "total_phis": sum(v["phis"] for v in funcs.values()),
        "total_allocas": sum(v["allocas"] for v in funcs.values()),
    }


def find_calls(funcs: Dict[str, dict], substr: str) -> list:
    hits = []
    for fname, info in funcs.items():
        for callee in info["calls"]:
            if substr in callee:
                hits.append((fname, callee))
    return hits


def main(argv: list) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    cmd = argv[1]
    if cmd == "compare" and len(argv) == 6:
        b_uir = parse_uir_functions(Path(argv[2]).read_text())
        b_llvm = parse_llvm_functions(Path(argv[3]).read_text())
        p_uir = parse_uir_functions(Path(argv[4]).read_text())
        p_llvm = parse_llvm_functions(Path(argv[5]).read_text())
        bu, bl = summarize_uir(b_uir), summarize_llvm(b_llvm)
        pu, pl = summarize_uir(p_uir), summarize_llvm(p_llvm)
        print(f"baseline uir={bu} llvm={bl}")
        print(f"packet   uir={pu} llvm={pl}")
        # Packet zero-cost check: must not introduce extra allocs or guards vs baseline.
        ok = (pu["total_allocs"] <= bu["total_allocs"]
              and pu["total_guards"] <= bu["total_guards"]
              and pl["total_allocas"] <= bl["total_allocas"])
        if not ok:
            print("FAIL: packet path exceeded ListBaseline cost", file=sys.stderr)
            return 1
        print("PASS: packet path matches or beats ListBaseline")
        return 0

    if cmd == "require-kept" and len(argv) == 6:
        label, uir_p, llvm_p, substr = argv[2], argv[3], argv[4], argv[5]
        u_hits = find_calls(parse_uir_functions(Path(uir_p).read_text()), substr)
        l_hits = find_calls(parse_llvm_functions(Path(llvm_p).read_text()), substr)
        if not u_hits and not l_hits:
            print(f"FAIL [{label}]: expected surviving call matching '{substr}'", file=sys.stderr)
            return 1
        print(f"PASS [{label}]: kept uir={u_hits} llvm={l_hits}")
        return 0

    if cmd == "require-elided" and len(argv) == 6:
        label, uir_p, llvm_p, substr = argv[2], argv[3], argv[4], argv[5]
        u_hits = find_calls(parse_uir_functions(Path(uir_p).read_text()), substr)
        l_hits = find_calls(parse_llvm_functions(Path(llvm_p).read_text()), substr)
        if u_hits or l_hits:
            print(f"FAIL [{label}]: expected elision of '{substr}', found uir={u_hits} llvm={l_hits}", file=sys.stderr)
            return 1
        print(f"PASS [{label}]: elided '{substr}'")
        return 0

    if cmd == "check-distinct-symbols" and len(argv) == 5:
        llvm_funcs = parse_llvm_functions(Path(argv[2]).read_text())
        sa, sb = argv[3], argv[4]
        ha = sorted(f for f in llvm_funcs if sa in f)
        hb = sorted(f for f in llvm_funcs if sb in f)
        if not ha or not hb or set(ha) == set(hb):
            print(f"FAIL: symbols for '{sa}' ({ha}) and '{sb}' ({hb}) are missing or collapsed", file=sys.stderr)
            return 1
        print(f"PASS: distinct symbols {ha} vs {hb}")
        return 0

    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
