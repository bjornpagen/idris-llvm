#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Physical LOC ratchet & compiler hygiene gate (modeled on hadal/cmake/loc_gate.cmake).

Walks the repository's source zones (skipping build/, .toolchain/, third_party/,
.git/), checks each zone and TOTAL against tight (~5% headroom) physical LOC
ratchet caps, prints the Top 10 largest source files, and audits compiler/ for
forbidden C/C++ files or stray `believe_me` escape hatches.

Usage:
  python3 tools/loc_gate.py [--report-only] [--strict] [--top N]
                            [--budget zone:cap ...] [--root DIR]
"""

from __future__ import annotations

import argparse
import os
import re
import sys
from dataclasses import dataclass
from pathlib import Path

SKIP_DIRS: frozenset[str] = frozenset(
    {
        "build",
        "build-emit",
        ".toolchain",
        "third_party",
        ".git",
        "__pycache__",
        ".claude",
    }
)

SOURCE_EXTS: frozenset[str] = frozenset(
    {
        ".idr",
        ".ipkg",
        ".c",
        ".cc",
        ".cpp",
        ".cxx",
        ".h",
        ".hpp",
        ".mm",
        ".m",
        ".py",
        ".sh",
        ".cmake",
        ".rs",
        ".metal",
        ".ptx",
    }
)

SOURCE_NAMES: frozenset[str] = frozenset({"Makefile", "CMakeLists.txt"})
FORBIDDEN_COMPILER_EXTS: frozenset[str] = frozenset(
    {".cpp", ".cc", ".cxx", ".c", ".mm", ".m", ".h", ".hpp"}
)

BELIEVE_ME_RE = re.compile(r"\b(?:prim__)?believe_me\b")


@dataclass(frozen=True)
class ZoneSpec:
    name: str
    prefix: str
    cap: int


# Ordered most-specific prefix first so compiler/* matches before any parent.
# Caps sit ~5% above measured physical LOC to ratchet bloat without churn.
ZONES: tuple[ZoneSpec, ...] = (
    ZoneSpec("compiler/uop", "compiler/uop/", 67500),
    ZoneSpec("compiler/front", "compiler/front/", 7150),
    ZoneSpec("compiler/checker", "compiler/checker/", 86800),
    ZoneSpec("runtime", "runtime/", 12900),
    ZoneSpec("libs", "libs/", 9450),
    ZoneSpec("tools", "tools/", 7000),
    ZoneSpec("bench", "bench/", 14800),
)

TOTAL_CAP: int = 204700


def count_physical_loc(path: Path) -> int:
    data = path.read_bytes()
    if not data:
        return 0
    lines = data.count(b"\n")
    return lines if data.endswith(b"\n") else lines + 1


def strip_idris_comments_and_strings(source: str) -> list[tuple[int, str]]:
    """Strip Idris 2 line/block comments and string/char literals, keeping line numbers."""
    out_chars: list[str] = []
    n = len(source)
    i = 0
    block_depth = 0
    in_string = False
    in_char = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "{" and nxt == "-":
                block_depth += 1
                out_chars.append("  ")
                i += 2
            elif ch == "-" and nxt == "}":
                block_depth -= 1
                out_chars.append("  ")
                i += 2
            elif ch == "\n":
                out_chars.append("\n")
                i += 1
            else:
                out_chars.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out_chars.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out_chars.append(" ")
                i += 1
            elif ch == "\n":
                out_chars.append("\n")
                i += 1
            else:
                out_chars.append(" ")
                i += 1
            continue

        if in_char:
            if ch == "\\" and i + 1 < n:
                out_chars.append("  ")
                i += 2
            elif ch == "'":
                in_char = False
                out_chars.append(" ")
                i += 1
            elif ch == "\n":
                in_char = False
                out_chars.append("\n")
                i += 1
            else:
                out_chars.append(" ")
                i += 1
            continue

        # Line comment (`--`) or doc comment (`|||`).
        if (ch == "-" and nxt == "-") or (ch == "|" and source[i : i + 3] == "|||"):
            while i < n and source[i] != "\n":
                out_chars.append(" ")
                i += 1
            continue

        if ch == "{" and nxt == "-":
            block_depth = 1
            out_chars.append("  ")
            i += 2
            continue

        if ch == '"':
            in_string = True
            out_chars.append(" ")
            i += 1
            continue

        if ch == "'" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] == "_")):
            in_char = True
            out_chars.append(" ")
            i += 1
            continue

        out_chars.append(ch)
        i += 1

    cleaned = "".join(out_chars)
    return list(enumerate(cleaned.splitlines(), start=1))


def zone_for_rel(rel: str) -> str | None:
    for z in ZONES:
        if rel.startswith(z.prefix):
            return z.name
    return None


def parse_budget_overrides(items: list[str]) -> dict[str, int]:
    caps: dict[str, int] = {z.name: z.cap for z in ZONES}
    caps["TOTAL"] = TOTAL_CAP
    for item in items:
        if ":" not in item:
            raise ValueError(f"invalid --budget '{item}' (expected zone:cap)")
        zone, raw = item.rsplit(":", 1)
        if zone not in caps:
            raise ValueError(f"unknown budget zone '{zone}'")
        val = int(raw)
        if val < 0:
            raise ValueError(f"negative budget cap for '{zone}'")
        caps[zone] = val
    return caps


def scan_repo(
    root: Path,
) -> tuple[dict[str, int], dict[str, int], list[tuple[int, str]], list[str], list[str]]:
    zone_loc: dict[str, int] = {z.name: 0 for z in ZONES}
    zone_files: dict[str, int] = {z.name: 0 for z in ZONES}
    ranked: list[tuple[int, str]] = []
    compiler_cpp: list[str] = []
    believe_me_hits: list[str] = []

    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(
            d for d in dirnames if d not in SKIP_DIRS and not d.startswith("build")
        )
        for fn in sorted(filenames):
            path = Path(dirpath) / fn
            rel = path.relative_to(root).as_posix()

            # Compiler hygiene checks cover every file under compiler/.
            if rel.startswith("compiler/"):
                if path.suffix in FORBIDDEN_COMPILER_EXTS:
                    compiler_cpp.append(rel)
                elif path.suffix == ".idr":
                    text = path.read_text(encoding="utf-8", errors="replace")
                    orig_lines = text.splitlines()
                    for lineno, code_line in strip_idris_comments_and_strings(text):
                        if BELIEVE_ME_RE.search(code_line):
                            snippet = orig_lines[lineno - 1].strip()
                            believe_me_hits.append(f"{rel}:{lineno}: {snippet}")

            # Skip recorded benchmark snapshots; keep source files inside zones.
            if rel.startswith("bench/records/"):
                continue

            zone = zone_for_rel(rel)
            if zone is None:
                continue
            if path.suffix not in SOURCE_EXTS and fn not in SOURCE_NAMES:
                continue

            loc = count_physical_loc(path)
            zone_loc[zone] += loc
            zone_files[zone] += 1
            ranked.append((loc, rel))

    ranked.sort(key=lambda item: (-item[0], item[1]))
    return zone_loc, zone_files, ranked, compiler_cpp, believe_me_hits


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="idris-llvm physical LOC ratchet and compiler hygiene gate."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (default: parent of tools/).",
    )
    parser.add_argument(
        "--report-only",
        action="store_true",
        help="Print LOC table, Top 10 files, and hygiene audit without failing.",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit 1 if any zone exceeds its cap or compiler/ hygiene fails.",
    )
    parser.add_argument(
        "--top",
        type=int,
        default=10,
        help="Number of largest files to display (default: 10).",
    )
    parser.add_argument(
        "--budget",
        action="append",
        default=[],
        metavar="ZONE:CAP",
        help="Override a zone budget cap (e.g. --budget tools:7000).",
    )
    args = parser.parse_args(argv)

    try:
        caps = parse_budget_overrides(args.budget)
    except ValueError as exc:
        print(f"loc_gate: {exc}", file=sys.stderr)
        return 2

    root = args.root.resolve()
    zone_loc, zone_files, ranked, compiler_cpp, believe_me_hits = scan_repo(root)
    total_loc = sum(zone_loc.values())
    total_files = sum(zone_files.values())

    over_budget: list[str] = []
    print("LOC summary (physical lines):")
    print(f"  {'zone':<18} {'current':>8} {'cap':>8} {'headroom':>9} {'files':>6}  status")
    print(f"  {'-' * 18} {'-' * 8} {'-' * 8} {'-' * 9} {'-' * 6}  {'-' * 8}")

    rows: list[tuple[str, int, int, int]] = [
        (z.name, zone_loc[z.name], caps[z.name], zone_files[z.name]) for z in ZONES
    ]
    rows.append(("TOTAL", total_loc, caps["TOTAL"], total_files))

    for name, cur, cap, nfiles in rows:
        pct = ((cap - cur) / cur * 100.0) if cur > 0 else 100.0
        if cur > cap:
            status = "[OVER]"
            over_budget.append(f"{name}: {cur} > {cap}")
        else:
            status = "[OK]"
        print(f"  {name:<18} {cur:>8} {cap:>8} {pct:>+8.1f}% {nfiles:>6}  {status}")

    n_top = min(max(args.top, 0), len(ranked))
    print(f"\nTop {n_top} largest files:")
    for loc, rel in ranked[:n_top]:
        print(f"  {loc:>6}  {rel}")

    print("\nCompiler hygiene audit (compiler/):")
    print(f"  C/C++ source files : {len(compiler_cpp)}")
    for rel in compiler_cpp:
        print(f"    [FORBIDDEN C/C++] {rel}")
    print(f"  believe_me calls   : {len(believe_me_hits)}")
    for hit in believe_me_hits:
        print(f"    [BELIEVE_ME] {hit}")

    findings: list[str] = []
    if over_budget:
        findings.append("LOC budget exceeded (" + "; ".join(over_budget) + ")")
    if compiler_cpp:
        findings.append(f"{len(compiler_cpp)} C/C++ file(s) found under compiler/")
    if believe_me_hits:
        findings.append(f"{len(believe_me_hits)} stray believe_me call(s) in compiler/")

    if findings:
        print("\nloc_gate findings:", file=sys.stderr)
        for f in findings:
            print(f"  - {f}", file=sys.stderr)
        if args.strict or not args.report_only:
            return 1
    else:
        print("\nloc_gate: PASS (all zones within ratchet cap; compiler/ 100% pure Idris, 0 believe_me)")

    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
