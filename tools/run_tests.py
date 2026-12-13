#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Lean zero-dependency contract test runner for idris-llvm.

Verifies observable contracts only (exit status, stdout/stderr, refusal
diagnostics, checked-runtime safety, and pass-skipping differential parity).
Never runs Chez as an oracle and never matches SSA names or IR op order.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import fnmatch
import os
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Optional

DEFAULT_TIMEOUT = 30.0


class Outcome(Enum):
    PASSED, FAILED, UNSUPPORTED, TIMED_OUT = "passed", "failed", "unsupported", "timed_out"


class EndingKind(Enum):
    RETURNED, EXITED, CRASHED, OUT_OF_MEMORY = "returned", "exited", "crashed", "out_of_memory"


@dataclass(frozen=True)
class Ending:
    kind: EndingKind
    exit_code: int
    cause: Optional[str] = None


@dataclass(frozen=True)
class RefusalSpec:
    kind: str
    line: Optional[int]
    message: Optional[str]


@dataclass(frozen=True)
class RunCase:
    name: str
    stdin_bytes: bytes
    expected_stdout: Optional[bytes]
    expected_stderr: Optional[bytes]
    ending: Ending
    libm_lines: frozenset[int] = frozenset()


@dataclass(frozen=True)
class Budget:
    step: float
    deadline: float = float("inf")


@dataclass(frozen=True)
class TestSpec:
    name: str
    test_dir: Path
    main_idr: Path
    packages: tuple[str, ...]
    refusal: Optional[RefusalSpec]
    cases: tuple[RunCase, ...]


@dataclass
class TestResult:
    name: str
    outcome: Outcome
    detail: str = ""
    elapsed_s: float = 0.0


EXPECT_RE = re.compile(r"^--\s*expect:\s*([^,\n]+?)(?:,\s*line\s+(\d+))?\s*$")
MESSAGE_RE = re.compile(r"^--\s*message:\s*(.+?)\s*$")


def parse_ending(path: Path) -> Ending:
    if not path.is_file():
        return Ending(EndingKind.RETURNED, 0)
    text = path.read_text(encoding="utf-8", errors="replace").strip()
    if not text or text == "returned":
        return Ending(EndingKind.RETURNED, 0)
    if text == "out_of_memory":
        return Ending(EndingKind.OUT_OF_MEMORY, 111)
    if text.startswith("exited "):
        return Ending(EndingKind.EXITED, int(text.split()[1]))
    if text.startswith("crashed"):
        parts = text.split(maxsplit=1)
        return Ending(EndingKind.CRASHED, 1, parts[1] if len(parts) > 1 else None)
    raise ValueError(f"unrecognized expected-ending in {path}: {text!r}")


def parse_refusal(main_idr: Path) -> Optional[RefusalSpec]:
    kind: Optional[str] = None
    line: Optional[int] = None
    message: Optional[str] = None
    for raw in main_idr.read_text(encoding="utf-8", errors="replace").splitlines()[:16]:
        s = raw.strip()
        if not s:
            continue
        if m := EXPECT_RE.match(s):
            kind, line = m.group(1).strip(), (int(m.group(2)) if m.group(2) else None)
        elif m := MESSAGE_RE.match(s):
            message = m.group(1).strip()
        elif not s.startswith("--"):
            break
    return RefusalSpec(kind, line, message) if kind is not None else None


def load_case(case_dir: Path, name: str) -> RunCase:
    opt = lambda p: p.read_bytes() if p.is_file() else None
    libm_path = case_dir / "libm-lines"
    libm_lines = (
        frozenset(int(tok) for tok in libm_path.read_text(encoding="utf-8").split())
        if libm_path.is_file() else frozenset()
    )
    return RunCase(
        name, opt(case_dir / "stdin") or b"", opt(case_dir / "expected-stdout"),
        opt(case_dir / "expected-stderr"), parse_ending(case_dir / "expected-ending"),
        libm_lines,
    )


def discover_test(test_dir: Path, main_idr: Path) -> TestSpec:
    pkg_file = test_dir / "packages"
    pkgs = tuple(pkg_file.read_text(encoding="utf-8").split()) if pkg_file.is_file() else ()
    refusal = parse_refusal(main_idr)
    cases: list[RunCase] = []
    if refusal is None:
        cases_dir = test_dir / "cases"
        exp_file = test_dir / "expected"
        compile_only = (test_dir / "run").is_file() or (
            exp_file.is_file() and "cases:" not in exp_file.read_text(encoding="utf-8", errors="replace")
        )
        if cases_dir.is_dir():
            cases = [load_case(c, c.name) for c in sorted(cases_dir.iterdir()) if c.is_dir()]
        elif (test_dir / "expected-stdout").is_file() or (test_dir / "expected-ending").is_file():
            cases = [load_case(test_dir, "default")]
        elif not compile_only:
            cases = [RunCase("default", b"", None, None, Ending(EndingKind.RETURNED, 0))]
    return TestSpec(test_dir.name, test_dir, main_idr, pkgs, refusal, tuple(cases))


def run_cmd(cmd: list[str], budget: Budget, stdin_bytes: bytes = b"", cwd: Optional[Path] = None) -> tuple[Optional[int], bytes, bytes]:
    timeout = min(budget.step, budget.deadline - time.monotonic())
    if timeout <= 0:
        return None, b"", b""
    try:
        p = subprocess.run(cmd, input=stdin_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, check=False, cwd=cwd)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return None, b"", b""


def check_refusal(spec: TestSpec, code: int, diag: str, dt: float) -> TestResult:
    assert spec.refusal is not None
    low = diag.lower()
    if code != 3:
        return TestResult(spec.name, Outcome.FAILED, f"expected exit 3, got {code}: {diag[:200]}", dt)
    if "unsupported" not in low:
        return TestResult(spec.name, Outcome.FAILED, f"missing 'unsupported' in diagnostic: {diag[:200]}", dt)
    if spec.refusal.kind.lower() not in low:
        return TestResult(spec.name, Outcome.FAILED, f"expected refusal kind {spec.refusal.kind!r}: {diag[:200]}", dt)
    if spec.refusal.message and spec.refusal.message not in diag:
        return TestResult(spec.name, Outcome.FAILED, f"missing message {spec.refusal.message!r}: {diag[:200]}", dt)
    return TestResult(spec.name, Outcome.PASSED, elapsed_s=dt)


def _libm_close(got_line: bytes, want_line: bytes) -> bool:
    if got_line == want_line:
        return True
    try:
        g = float(got_line.decode("ascii"))
        w = float(want_line.decode("ascii"))
    except ValueError:
        return False
    import math
    if math.isnan(g) and math.isnan(w):
        return True
    if g == w:
        return True
    return math.isclose(g, w, rel_tol=4e-15, abs_tol=1e-300)


def check_case(case: RunCase, code: int, out: bytes, err: bytes) -> Optional[str]:
    if code != case.ending.exit_code:
        return f"case {case.name}: expected exit {case.ending.exit_code}, got {code} (stderr={err[:160]!r})"
    if case.expected_stdout is not None and out != case.expected_stdout:
        if case.libm_lines:
            got_ls = out.splitlines(keepends=True)
            want_ls = case.expected_stdout.splitlines(keepends=True)
            if len(got_ls) == len(want_ls) and all(
                (_libm_close(g.strip(), w.strip()) if (i + 1) in case.libm_lines else g == w)
                for i, (g, w) in enumerate(zip(got_ls, want_ls))
            ):
                pass
            else:
                return f"case {case.name}: stdout mismatch (got {out[:120]!r}, want {case.expected_stdout[:120]!r})"
        else:
            return f"case {case.name}: stdout mismatch (got {out[:120]!r}, want {case.expected_stdout[:120]!r})"
    if case.expected_stderr is not None and err != case.expected_stderr:
        return f"case {case.name}: stderr mismatch (got {err[:120]!r}, want {case.expected_stderr[:120]!r})"
    if case.ending.kind == EndingKind.CRASHED and case.expected_stderr is None and b"fatal:" not in err:
        return f"case {case.name}: crashed without fatal stderr ({err[:120]!r})"
    return None


def execute_test(
    spec: TestSpec, frontend: Path, compiler: Path, prefix: Optional[Path],
    no_prelude: bool, checked: bool, differential: bool, timeout: Budget,
) -> TestResult:
    t0 = time.monotonic()
    dt = lambda: time.monotonic() - t0
    front_base = [str(frontend), str(spec.main_idr), "-o"]
    front_tail = (["--prefix", str(prefix)] if prefix else []) + (["--no-prelude"] if no_prelude else [])
    for pkg in spec.packages:
        front_tail += ["-p", pkg]
    comp_flags = (["--checked"] if checked else [])

    with tempfile.TemporaryDirectory(prefix="idris_llvm_test_") as tmp:
        tmp_dir = Path(tmp)
        lib_dir = spec.test_dir / "library"
        if lib_dir.is_dir():
            lib_pfx = tmp_dir / "lib_pfx"
            for ipkg in sorted(lib_dir.glob("*.ipkg")):
                lrc, _, lerr = run_cmd(
                    [str(frontend.resolve()), "--install-pkg", ipkg.name, "--prefix", str(lib_pfx)]
                    + (["--package-path", str(prefix.resolve() / "idris2-0.8.0")] if prefix else []),
                    timeout, cwd=lib_dir,
                )
                if lrc != 0:
                    return TestResult(spec.name, Outcome.FAILED, f"library install {ipkg.name} failed: {lerr.decode('utf-8', 'replace')[:180]}", dt())
                front_tail += ["--package-path", str(lib_pfx / "idris2-0.8.0"), "-p", ipkg.stem]
                for line in ipkg.read_text(encoding="utf-8", errors="replace").splitlines():
                    if line.strip().startswith("depends"):
                        for dep in line.split("=", 1)[1].replace(",", " ").split():
                            if dep not in ("base", "prelude", ipkg.stem):
                                front_tail += ["-p", dep]
        uir_path, exe_path = tmp_dir / "prog.uir", tmp_dir / "prog"
        rc, out, err = run_cmd([*front_base, str(uir_path), *front_tail], timeout)
        if rc is None:
            return TestResult(spec.name, Outcome.TIMED_OUT, "frontend timed out", dt())
        diag = (err + out).decode("utf-8", errors="replace")

        if spec.refusal is not None:
            if rc != 0:
                return check_refusal(spec, rc, diag, dt())
            c_rc, c_out, c_err = run_cmd([str(compiler), str(uir_path), "-o", str(exe_path), *comp_flags], timeout)
            if c_rc is None:
                return TestResult(spec.name, Outcome.TIMED_OUT, "compiler timed out", dt())
            return check_refusal(spec, c_rc, (c_err + c_out).decode("utf-8", errors="replace"), dt())

        if rc == 3:
            return TestResult(spec.name, Outcome.UNSUPPORTED, diag.splitlines()[0] if diag else "unsupported", dt())
        if rc != 0:
            return TestResult(spec.name, Outcome.FAILED, f"frontend exit {rc}: {diag[:200]}", dt())

        c_rc, c_out, c_err = run_cmd([str(compiler), str(uir_path), "-o", str(exe_path), *comp_flags], timeout)
        if c_rc is None:
            return TestResult(spec.name, Outcome.TIMED_OUT, "compiler timed out", dt())
        c_diag = (c_err + c_out).decode("utf-8", errors="replace")
        if c_rc == 3:
            return TestResult(spec.name, Outcome.UNSUPPORTED, c_diag.splitlines()[0] if c_diag else "unsupported", dt())
        if c_rc != 0:
            return TestResult(spec.name, Outcome.FAILED, f"compiler exit {c_rc}: {c_diag[:200]}", dt())

        baseline: dict[str, tuple[int, bytes, bytes]] = {}
        for case in spec.cases:
            r_rc, r_out, r_err = run_cmd([str(exe_path)], timeout, case.stdin_bytes)
            if r_rc is None:
                return TestResult(spec.name, Outcome.TIMED_OUT, f"case {case.name} timed out", dt())
            if err_msg := check_case(case, r_rc, r_out, r_err):
                return TestResult(spec.name, Outcome.FAILED, err_msg, dt())
            baseline[case.name] = (r_rc, r_out, r_err)

        if differential:
            diff_uir = tmp_dir / "prog_norewrite.uir"
            diff_exe = tmp_dir / "prog_norewrite"
            df_rc, df_out, df_err = run_cmd([*front_base, str(diff_uir), *front_tail, "--skip-rewrite"], timeout)
            if df_rc is None:
                return TestResult(spec.name, Outcome.TIMED_OUT, "differential frontend timed out", dt())
            if df_rc != 0:
                df_diag = (df_err + df_out).decode("utf-8", "replace")
                return TestResult(spec.name, Outcome.FAILED, f"differential frontend exit {df_rc}: {df_diag[:200]}", dt())
            d_rc, d_out, d_err = run_cmd(
                [str(compiler), str(diff_uir), "-o", str(diff_exe), *comp_flags], timeout,
            )
            if d_rc is None:
                return TestResult(spec.name, Outcome.TIMED_OUT, "differential compile timed out", dt())
            if d_rc != 0:
                d_diag = (d_err + d_out).decode("utf-8", errors="replace")
                return TestResult(spec.name, Outcome.FAILED, f"differential compile exit {d_rc}: {d_diag[:200]}", dt())
            for case in spec.cases:
                r_rc, r_out, r_err = run_cmd([str(diff_exe)], timeout, case.stdin_bytes)
                if r_rc is None:
                    return TestResult(spec.name, Outcome.TIMED_OUT, f"differential case {case.name} timed out", dt())
                if (r_rc, r_out, r_err) != baseline[case.name]:
                    return TestResult(
                        spec.name, Outcome.FAILED,
                        f"differential mismatch in {case.name}: normal={baseline[case.name][0]} vs norewrite={r_rc}", dt(),
                    )

    return TestResult(spec.name, Outcome.PASSED, elapsed_s=dt())


def run_fixture(
    entry: Path, frontend: Path, compiler: Path, prefix: Optional[Path],
    no_prelude: bool, checked: bool, differential: bool, timeout: Optional[float],
) -> TestResult:
    started = time.monotonic()
    # Preparation and every variant spend the same fixture budget.
    limits = entry / "limits"
    step, total = map(int, limits.read_text().split()) if limits.is_file() else (DEFAULT_TIMEOUT, float("inf"))
    budget = Budget(step if timeout is None else timeout, started + total)

    def run(main: Path) -> TestResult:
        return execute_test(discover_test(entry, main), frontend, compiler, prefix,
                            no_prelude, checked, differential, budget)

    manifest = entry / "variants"
    if not (entry / "Main.idr.in").is_file() and not manifest.is_file():
        return run(entry / "Main.idr")

    def result(outcome: Outcome, detail: str) -> TestResult:
        return TestResult(entry.name, outcome, detail, time.monotonic() - started)

    if not manifest.is_file():
        return result(Outcome.FAILED, "missing variants manifest")
    variants = manifest.read_text().split()
    if not variants or len(set(variants)) != len(variants):
        return result(Outcome.FAILED, "expected distinct variants")

    with tempfile.TemporaryDirectory(prefix="idris_variants_") as tmp:
        main = Path(tmp) / "Main.idr"
        for variant in variants:
            rc, source, err = run_cmd(["sh", "prepare", variant], budget, cwd=entry)
            if rc is None:
                return result(Outcome.TIMED_OUT, f"{variant}: preparation timed out")
            if rc != 0 or not source.strip():
                reason = err.decode("utf-8", "replace")[:200] if rc else "empty source"
                return result(Outcome.FAILED, f"{variant}: preparation failed: {reason}")
            main.write_bytes(source)
            case = run(main)
            if case.outcome != Outcome.PASSED:
                outcome = Outcome.FAILED if case.outcome == Outcome.UNSUPPORTED else case.outcome
                return result(outcome, f"{variant}: {case.detail}")
        return result(Outcome.PASSED, "variants: " + ", ".join(variants))


def run_uop_binary(uop_bin: Path, timeout: float) -> bool:
    t0 = time.monotonic()
    rc, out, err = run_cmd([str(uop_bin)], Budget(timeout))
    dt = time.monotonic() - t0
    if rc is None:
        print(f"[TIMEOUT] {uop_bin} after {timeout:.1f}s", file=sys.stderr)
        return False
    if out:
        sys.stdout.write(out.decode("utf-8", errors="replace"))
    if err:
        sys.stderr.write(err.decode("utf-8", errors="replace"))
    if rc != 0:
        print(f"[FAIL] {uop_bin} exited with {rc} ({dt:.2f}s)", file=sys.stderr)
        return False
    print(f"[PASS] {uop_bin} ({dt:.2f}s)")
    return True


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="idris-llvm lean contract test runner")
    ap.add_argument("--uop-tests", type=Path, help="Path to pure-Idris uop-check oracle binary")
    ap.add_argument("--suite", type=Path, help="Directory of contract test subdirectories")
    ap.add_argument("--compiler", type=Path, help="Path to idris-llvm compiler binary")
    ap.add_argument("--frontend", type=Path, help="Path to idris-llvm-front binary")
    ap.add_argument("--prefix", type=Path, help="Idris package prefix for frontend")
    ap.add_argument("--no-prelude", action="store_true", help="Pass --no-prelude to frontend")
    ap.add_argument("--filter", default="*", help="Glob filter on test directory names")
    ap.add_argument("--checked", action="store_true", help="Link checked runtime (libidris_rt_checked.a)")
    ap.add_argument("--differential", action="store_true", help="Cross-check against --skip-pass=rewrite")
    ap.add_argument("--timeout", type=float, help="Override the per-command timeout in seconds")
    ap.add_argument("-j", "--jobs", type=int, default=max(1, min(10, os.cpu_count() or 4)), help="Parallel worker threads")
    ap.add_argument("-v", "--verbose", action="store_true", help="Print every test outcome")
    args = ap.parse_args(argv)
    if not args.uop_tests and not args.suite:
        ap.error("provide --uop-tests and/or --suite")

    wall_start = time.monotonic()
    ok_all = True
    if args.uop_tests:
        if not args.uop_tests.is_file():
            print(f"error: uop test binary not found: {args.uop_tests}", file=sys.stderr)
            return 2
        ok_all = run_uop_binary(args.uop_tests, DEFAULT_TIMEOUT if args.timeout is None else args.timeout) and ok_all

    if args.suite:
        if not args.compiler or not args.frontend:
            ap.error("--suite requires --compiler and --frontend")
        if not args.suite.is_dir():
            print(f"error: suite directory not found: {args.suite}", file=sys.stderr)
            return 2
        prefix = args.prefix or (Path("build/idris2").resolve() if Path("build/idris2").is_dir() else None)
        entries = [
            entry for entry in sorted(args.suite.iterdir())
            if entry.is_dir() and fnmatch.fnmatch(entry.name, args.filter)
            and any((entry / name).is_file() for name in ("Main.idr", "Main.idr.in", "variants"))
        ]
        counts = {o: 0 for o in Outcome}
        front_bin, comp_bin = args.frontend.resolve(), args.compiler.resolve()
        def run_one(entry: Path) -> TestResult:
            return run_fixture(entry, front_bin, comp_bin, prefix, args.no_prelude, args.checked, args.differential, args.timeout)
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for res in pool.map(run_one, entries):
                counts[res.outcome] += 1
                if args.verbose or res.outcome in (Outcome.FAILED, Outcome.TIMED_OUT):
                    detail = f" -- {res.detail}" if res.detail else ""
                    print(f"[{res.outcome.value.upper()}] {res.name} ({res.elapsed_s:.2f}s){detail}", flush=True)
        dt = time.monotonic() - wall_start
        print(
            f"suite summary: passed={counts[Outcome.PASSED]} failed={counts[Outcome.FAILED]} "
            f"unsupported={counts[Outcome.UNSUPPORTED]} timed_out={counts[Outcome.TIMED_OUT]} ({dt:.2f}s)"
        )
        if counts[Outcome.FAILED] > 0 or counts[Outcome.TIMED_OUT] > 0:
            ok_all = False

    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
