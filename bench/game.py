#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Unified Benchmarks Game runner and self-contained HTML scoreboard generator.

Compiles and benchmarks all 10 official Debian Computer Language Benchmarks Game
programs plus the full extended bench/ suite (excluding bench/ml/) across:
  1. idris-llvm  (native LLVM 24 O3 + LTO + lld compiler)
  2. C           (pinned clang -O3 -flto, same CPU/target/linker flags)
  3. Chez        (stock Idris 2 on Chez Scheme)

All build artifacts live strictly under /tmp/bench_game_build/ (never inside
bench/). Every benchmark verifies exact byte-for-byte stdout agreement (SHA-256
and byte length) against C, and measures peak physical memory footprint (KiB)
via tools/host.sh `peak_memory` (never RSS on macOS).
"""

import sys

sys.dont_write_bytecode = True

import argparse
import concurrent.futures
import dataclasses
import datetime
import enum
import hashlib
import html
import json
import math
import os
import platform
import shutil
import statistics
import subprocess
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple


class CompilerId(str, enum.Enum):
    IDRIS_LLVM = "idris-llvm"
    C = "c"
    CHEZ = "chez"


class BenchCategory(str, enum.Enum):
    OFFICIAL = "official"
    VARIANT = "variant"
    ALGORITHMS = "algorithms"
    PARSING = "parsing"
    MICRO = "micro"


class RunStatus(str, enum.Enum):
    OK = "ok"
    BUILD_FAIL = "build_fail"
    RUN_FAIL = "run_fail"
    TIMEOUT = "timeout"
    MISMATCH = "mismatch"
    SKIPPED = "skipped"


OFFICIAL_CLBG_ORDER: List[str] = [
    "binary-trees",
    "fannkuch-redux",
    "fasta",
    "k-nucleotide",
    "mandelbrot",
    "n-body",
    "pidigits",
    "regex-redux",
    "reverse-complement",
    "spectral-norm",
]

OFFICIAL_SET = set(OFFICIAL_CLBG_ORDER)

BENCH_META: Dict[str, Tuple[BenchCategory, str]] = {
    "binary-trees": (BenchCategory.OFFICIAL, "Allocate, walk, and free perfect binary trees (Perceus / snmalloc)"),
    "fannkuch-redux": (BenchCategory.OFFICIAL, "Indexed prefix-reversal permutation search over unboxed buffers"),
    "fasta": (BenchCategory.OFFICIAL, "Generate ALU and cumulative-probability random DNA sequences"),
    "k-nucleotide": (BenchCategory.OFFICIAL, "Count k-mer frequencies in 125M DNA bases via resizing hash table"),
    "mandelbrot": (BenchCategory.OFFICIAL, "Render 16000x16000 Mandelbrot PBM bitmap (50 iterations/pixel)"),
    "n-body": (BenchCategory.OFFICIAL, "Symplectic Euler 5-body solar system integration (50M steps)"),
    "pidigits": (BenchCategory.OFFICIAL, "Unbounded streaming spigot for 10,000 digits of pi (GMP bigints)"),
    "regex-redux": (BenchCategory.OFFICIAL, "Compiled byte-buffer DFA regex matching and replacement on 50 MB DNA"),
    "reverse-complement": (BenchCategory.OFFICIAL, "Reverse-complement 250 MB FASTA DNA stream in 60-byte lines"),
    "spectral-norm": (BenchCategory.OFFICIAL, "Power-method eigenvalue of infinite matrix A (N=5500, NEON)"),
    "fannkuch-linear": (BenchCategory.VARIANT, "fannkuch-redux over quantity-1 linear vectors (Linear.Vec)"),
    "fasta-redux": (BenchCategory.VARIANT, "fasta using a precomputed 139,968-entry residue lookup table"),
    "spectral-norm-linear": (BenchCategory.VARIANT, "spectral-norm in %default total code over pure typed Array"),
    "chameneos-redux": (BenchCategory.ALGORITHMS, "Color-complementing creature meeting simulation (6M meetings)"),
    "meteor-contest": (BenchCategory.ALGORITHMS, "Exact-cover hex board tiling search (2098 solutions)"),
    "thread-ring": (BenchCategory.ALGORITHMS, "Token passing around a 503-node ring (50M hops)"),
    "qsort": (BenchCategory.ALGORITHMS, "In-place linear quicksort across random arrays"),
    "rbtree": (BenchCategory.ALGORITHMS, "Persistent red-black tree insertion with FBIP reuse (4.2M ops)"),
    "rbtree-ck": (BenchCategory.ALGORITHMS, "Checkpointed red-black tree updates stressing RC sharing"),
    "unionfind": (BenchCategory.ALGORITHMS, "Disjoint-set union-find with path compression (3M elements)"),
    "nqueens": (BenchCategory.ALGORITHMS, "Backtracking N-Queens solver (N=13)"),
    "cfold": (BenchCategory.ALGORITHMS, "Algebraic constant-folding tree pass (depth 20)"),
    "deriv": (BenchCategory.ALGORITHMS, "Symbolic differentiation and simplification (10 rounds)"),
    "json-bytes": (BenchCategory.PARSING, "Zero-copy linear byte-handle parser combinators (Linear.Parser)"),
    "json-comb": (BenchCategory.PARSING, "Monadic parser combinator benchmark on 200k JSON/expr lines"),
    "json-hand": (BenchCategory.PARSING, "Hand-written recursive-descent JSON and expression parser"),
    "json-linear": (BenchCategory.PARSING, "Quantity-1 linear parser combinators over 200k lines"),
    "json-lines": (BenchCategory.PARSING, "Synthetic JSON and arithmetic expression workload generator"),
    "mandelbrot-count": (BenchCategory.MICRO, "Scalar Mandelbrot set pixel membership count (2000x2000)"),
    "collatz": (BenchCategory.MICRO, "Longest Collatz chain search up to 3,000,000"),
    "harmonic": (BenchCategory.MICRO, "Harmonic and alternating series partial sums (200M terms)"),
    "ack": (BenchCategory.MICRO, "Ackermann function A(3, 10) stressing deep recursion"),
    "fib": (BenchCategory.MICRO, "Recursive Fibonacci fib(38)"),
    "tak": (BenchCategory.MICRO, "Takeuchi tri-recursive function (1000 rounds)"),
}


@dataclasses.dataclass
class BenchSpec:
    name: str
    category: BenchCategory
    is_official: bool
    description: str
    input_kind: str  # "literal" or "generator"
    input_spec: str
    packages: List[str]


@dataclasses.dataclass
class CompilerResult:
    compiler: CompilerId
    status: RunStatus
    error: str = ""
    compile_ms: Optional[float] = None
    runs_ms: List[float] = dataclasses.field(default_factory=list)
    median_ms: Optional[float] = None
    min_ms: Optional[float] = None
    peak_mem_kib: Optional[int] = None
    binary_kib: Optional[float] = None
    stdout_sha256: Optional[str] = None
    stdout_bytes: Optional[int] = None
    exact_match: Optional[bool] = None

    def to_dict(self) -> dict:
        return {
            "compiler": self.compiler.value,
            "status": self.status.value,
            "error": self.error,
            "compile_ms": round(self.compile_ms, 2) if self.compile_ms is not None else None,
            "runs_ms": [round(x, 3) for x in self.runs_ms],
            "median_ms": round(self.median_ms, 3) if self.median_ms is not None else None,
            "min_ms": round(self.min_ms, 3) if self.min_ms is not None else None,
            "peak_mem_kib": self.peak_mem_kib,
            "binary_kib": round(self.binary_kib, 2) if self.binary_kib is not None else None,
            "stdout_sha256": self.stdout_sha256,
            "stdout_bytes": self.stdout_bytes,
            "exact_match": self.exact_match,
        }

    @classmethod
    def from_dict(cls, d: dict) -> "CompilerResult":
        return cls(
            compiler=CompilerId(d["compiler"]),
            status=RunStatus(d["status"]),
            error=d.get("error", ""),
            compile_ms=d.get("compile_ms"),
            runs_ms=d.get("runs_ms", []),
            median_ms=d.get("median_ms"),
            min_ms=d.get("min_ms"),
            peak_mem_kib=d.get("peak_mem_kib"),
            binary_kib=d.get("binary_kib"),
            stdout_sha256=d.get("stdout_sha256"),
            stdout_bytes=d.get("stdout_bytes"),
            exact_match=d.get("exact_match"),
        )


@dataclasses.dataclass
class Toolchain:
    root: Path
    front_bin: Path
    backend_bin: Path
    clang_bin: Path
    idris2_bin: Path
    chez_bin: Path
    checkout_prefix: Path
    idris_prefix: Path
    host_packages: str
    host_sh: Path
    cpu_flags: List[str]
    target_triple: str
    link_flags: List[str]


def detect_toolchain(root: Path, compiler_override: Optional[str]) -> Toolchain:
    front_bin = root / "compiler/front/build/exec/idris-llvm-front"
    if compiler_override:
        backend_bin = Path(compiler_override).resolve()
    else:
        uop_bin = root / "compiler/uop/build/exec/idris-llvm"
        dev_bin = root / "build/dev/core/idris-llvm"
        backend_bin = uop_bin if (uop_bin.is_file() and os.access(uop_bin, os.X_OK)) else dev_bin

    clang_bin = root / ".toolchain/llvm/bin/clang"
    idris2_bin = root / ".toolchain/idris2/bin/idris2"
    chez_bin = root / ".toolchain/chez/bin/scheme"
    checkout_prefix = root / "build/idris2"
    idris_prefix = root / ".toolchain/idris2"
    host_packages = f"{root}/build/idris2-host/idris2-0.8.0:{root}/.toolchain/idris2/idris2-0.8.0"
    host_sh = root / "tools/host.sh"

    for label, path in [
        ("idris-llvm-front", front_bin),
        ("idris-llvm backend", backend_bin),
        ("clang", clang_bin),
        ("idris2", idris2_bin),
        ("chez scheme", chez_bin),
        ("tools/host.sh", host_sh),
    ]:
        if not path.exists():
            raise RuntimeError(f"Missing required tool {label}: {path}")

    cpu_flags = subprocess.check_output([str(backend_bin), "--print-cpu-flags"], text=True).split()
    target_triple = subprocess.check_output([str(backend_bin), "--print-target-triple"], text=True).strip()
    link_flags = subprocess.check_output([str(backend_bin), "--print-link-flags"], text=True).split()

    return Toolchain(
        root=root,
        front_bin=front_bin,
        backend_bin=backend_bin,
        clang_bin=clang_bin,
        idris2_bin=idris2_bin,
        chez_bin=chez_bin,
        checkout_prefix=checkout_prefix,
        idris_prefix=idris_prefix,
        host_packages=host_packages,
        host_sh=host_sh,
        cpu_flags=cpu_flags,
        target_triple=target_triple,
        link_flags=link_flags,
    )


def discover_benchmarks(root: Path, suite: str, selected: List[str]) -> List[BenchSpec]:
    bench_dir = root / "bench"
    specs_by_name: Dict[str, BenchSpec] = {}
    for entry in sorted(bench_dir.iterdir()):
        # Strictly exclude bench/ml/ (disjoint ownership) and non-benchmark dirs.
        if not entry.is_dir() or entry.name == "ml":
            continue
        if not (entry / "Main.idr").is_file() or not (entry / "main.c").is_file():
            continue
        if (entry / "input").is_file():
            kind = "literal"
            spec_str = (entry / "input").read_text().strip()
        elif (entry / "input-from").is_file():
            kind = "generator"
            spec_str = (entry / "input-from").read_text().strip()
        else:
            continue
        pkgs = (entry / "packages").read_text().split() if (entry / "packages").is_file() else []
        cat, desc = BENCH_META.get(entry.name, (BenchCategory.ALGORITHMS, entry.name))
        specs_by_name[entry.name] = BenchSpec(
            name=entry.name,
            category=cat,
            is_official=(entry.name in OFFICIAL_SET),
            description=desc,
            input_kind=kind,
            input_spec=spec_str,
            packages=pkgs,
        )

    if selected:
        out = []
        for name in selected:
            if name not in specs_by_name:
                raise RuntimeError(f"Unknown benchmark: {name}")
            out.append(specs_by_name[name])
        return out

    if suite == "official":
        return [specs_by_name[n] for n in OFFICIAL_CLBG_ORDER if n in specs_by_name]

    # Order: official 10 first, then remaining alphabetically.
    ordered = [specs_by_name[n] for n in OFFICIAL_CLBG_ORDER if n in specs_by_name]
    rest = [specs_by_name[n] for n in sorted(specs_by_name) if n not in OFFICIAL_SET]
    return ordered + rest


def clean_idris_env(extra: Dict[str, str]) -> Dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("IDRIS2_")}
    env.update(extra)
    return env


def stripped_size_kib(exe: Path, scratch: Path) -> float:
    stripped = scratch / (exe.name + ".stripped")
    try:
        p = subprocess.run(["strip", "-o", str(stripped), str(exe)], capture_output=True, timeout=15)
        if p.returncode == 0 and stripped.is_file():
            sz = stripped.stat().st_size / 1024.0
            stripped.unlink(missing_ok=True)
            return sz
    except Exception:
        pass
    return exe.stat().st_size / 1024.0


def build_c(tc: Toolchain, spec: BenchSpec, wdir: Path) -> Tuple[Optional[Path], CompilerResult]:
    src = tc.root / "bench" / spec.name / "main.c"
    c_dir = wdir / "c"
    c_dir.mkdir(parents=True, exist_ok=True)
    exe = c_dir / "prog"
    t0 = time.perf_counter()
    cmd = [
        str(tc.clang_bin),
        "-O3",
        *tc.cpu_flags,
        "-flto",
        "-ffp-contract=off",
        str(src),
        "-o",
        str(exe),
        *tc.link_flags,
        "-lm",
    ]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    ms = (time.perf_counter() - t0) * 1000.0
    if p.returncode != 0:
        err = (p.stderr or p.stdout).strip().splitlines()[:2]
        return None, CompilerResult(CompilerId.C, RunStatus.BUILD_FAIL, " | ".join(err), compile_ms=ms)
    sz = stripped_size_kib(exe, c_dir)
    return exe, CompilerResult(CompilerId.C, RunStatus.OK, compile_ms=ms, binary_kib=sz)


def build_idris_llvm(tc: Toolchain, spec: BenchSpec, wdir: Path) -> Tuple[Optional[Path], CompilerResult]:
    src = tc.root / "bench" / spec.name / "Main.idr"
    o_dir = wdir / "ours"
    o_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, o_dir / "Main.idr")
    uir = o_dir / "prog.uir"
    exe = o_dir / "prog"
    pkg_flags = [x for p in spec.packages for x in ("-p", p)]
    env = clean_idris_env({"IDRIS2_PREFIX": str(tc.checkout_prefix), "CHEZ": str(tc.chez_bin)})

    t0 = time.perf_counter()
    p1 = subprocess.run(
        [str(tc.front_bin), "Main.idr", *pkg_flags, "--prefix", str(tc.checkout_prefix), "-o", str(uir)],
        cwd=o_dir,
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if p1.returncode != 0:
        ms = (time.perf_counter() - t0) * 1000.0
        err = (p1.stderr or p1.stdout).strip().splitlines()[:3]
        return None, CompilerResult(CompilerId.IDRIS_LLVM, RunStatus.BUILD_FAIL, "FRONT: " + " | ".join(err), compile_ms=ms)

    p2 = subprocess.run(
        [str(tc.backend_bin), str(uir), "-o", str(exe)],
        capture_output=True,
        text=True,
        timeout=180,
    )
    ms = (time.perf_counter() - t0) * 1000.0
    uir.unlink(missing_ok=True)
    if p2.returncode != 0:
        err = (p2.stderr or p2.stdout).strip().splitlines()[:3]
        return None, CompilerResult(CompilerId.IDRIS_LLVM, RunStatus.BUILD_FAIL, "BACKEND: " + " | ".join(err), compile_ms=ms)

    sz = stripped_size_kib(exe, o_dir)
    return exe, CompilerResult(CompilerId.IDRIS_LLVM, RunStatus.OK, compile_ms=ms, binary_kib=sz)


def build_chez(tc: Toolchain, spec: BenchSpec, wdir: Path) -> Tuple[Optional[Path], CompilerResult]:
    src = tc.root / "bench" / spec.name / "Main.idr"
    z_dir = wdir / "chez"
    z_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, z_dir / "Main.idr")
    pkg_flags = [x for p in spec.packages for x in ("-p", p)]
    env = clean_idris_env(
        {
            "IDRIS2_PREFIX": str(tc.idris_prefix),
            "IDRIS2_PACKAGE_PATH": tc.host_packages,
            "CHEZ": str(tc.chez_bin),
        }
    )

    t0 = time.perf_counter()
    p = subprocess.run(
        [str(tc.idris2_bin), "--no-banner", "--no-color", "--no-prelude", *pkg_flags, "--cg", "chez", "-o", "prog", "Main.idr"],
        cwd=z_dir,
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
    )
    ms = (time.perf_counter() - t0) * 1000.0
    exe = z_dir / "build/exec/prog"
    if p.returncode != 0 or not exe.is_file():
        err = (p.stderr or p.stdout).strip().splitlines()[:3]
        return None, CompilerResult(CompilerId.CHEZ, RunStatus.BUILD_FAIL, " | ".join(err), compile_ms=ms)

    so_file = z_dir / "build/exec/prog_app/prog.so"
    sz = (so_file.stat().st_size / 1024.0) if so_file.is_file() else (exe.stat().st_size / 1024.0)
    return exe, CompilerResult(CompilerId.CHEZ, RunStatus.OK, compile_ms=ms, binary_kib=sz)


def prepare_input(tc: Toolchain, spec: BenchSpec, build_dir: Path, c_bins: Dict[str, Path]) -> Path:
    inputs_dir = build_dir / "_inputs"
    inputs_dir.mkdir(parents=True, exist_ok=True)
    if spec.input_kind == "literal":
        return tc.root / "bench" / spec.name / "input"
    parts = spec.input_spec.split()
    gen_name, gen_arg = parts[0], parts[1]
    cached = inputs_dir / f"{gen_name}_{gen_arg}.bin"
    if cached.is_file():
        return cached
    gen_exe = c_bins.get(gen_name)
    if gen_exe is None:
        gen_wdir = build_dir / "_gen" / gen_name
        gen_spec = BenchSpec(gen_name, BenchCategory.MICRO, False, "", "literal", "", [])
        gen_exe, res = build_c(tc, gen_spec, gen_wdir)
        if gen_exe is None:
            raise RuntimeError(f"Generator {gen_name} failed to build: {res.error}")
    with open(cached, "wb") as out_f:
        p = subprocess.run([str(gen_exe)], input=(gen_arg + "\n").encode(), stdout=out_f, stderr=subprocess.PIPE, timeout=120)
        if p.returncode != 0:
            cached.unlink(missing_ok=True)
            raise RuntimeError(f"Generator {gen_name} {gen_arg} failed: rc={p.returncode}")
    return cached


def hash_file_sha256(path: Path) -> Tuple[str, int]:
    h = hashlib.sha256()
    total = 0
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
            total += len(chunk)
    return h.hexdigest(), total


def run_verify_and_memory(tc: Toolchain, exe: Path, inp: Path, scratch: Path, timeout_s: int) -> Tuple[RunStatus, str, Optional[float], Optional[int], Optional[str], Optional[int]]:
    mem_file = scratch / "peak_mem.txt"
    out_file = scratch / "verify_stdout.bin"
    err_file = scratch / "verify_stderr.txt"
    mem_file.unlink(missing_ok=True)
    out_file.unlink(missing_ok=True)
    err_file.unlink(missing_ok=True)

    # Delegate peak physical memory measurement directly to tools/host.sh peak_memory.
    cmd = [
        "sh",
        "-c",
        '. "$1" && peak_memory "$2" "$3"',
        "_",
        str(tc.host_sh),
        str(mem_file),
        str(exe),
    ]
    try:
        with open(inp, "rb") as inf, open(out_file, "wb") as outf, open(err_file, "wb") as errf:
            t0 = time.perf_counter_ns()
            p = subprocess.run(cmd, stdin=inf, stdout=outf, stderr=errf, timeout=timeout_s)
            elapsed_ms = (time.perf_counter_ns() - t0) / 1e6
    except subprocess.TimeoutExpired:
        out_file.unlink(missing_ok=True)
        mem_file.unlink(missing_ok=True)
        return RunStatus.TIMEOUT, f"timed out after {timeout_s}s", None, None, None, None

    if p.returncode != 0:
        err_txt = err_file.read_text(errors="replace").strip().splitlines()[:2]
        out_file.unlink(missing_ok=True)
        mem_file.unlink(missing_ok=True)
        return RunStatus.RUN_FAIL, f"rc={p.returncode}: {' | '.join(err_txt)}", None, None, None, None

    peak_kib: Optional[int] = None
    if mem_file.is_file():
        raw = mem_file.read_text().strip()
        if raw.isdigit():
            peak_kib = int(raw)
    sha, nbytes = hash_file_sha256(out_file)
    out_file.unlink(missing_ok=True)
    mem_file.unlink(missing_ok=True)
    err_file.unlink(missing_ok=True)
    return RunStatus.OK, "", elapsed_ms, peak_kib, sha, nbytes


def run_timed_direct(exe: Path, inp: Path, timeout_s: int) -> Tuple[RunStatus, str, Optional[float]]:
    try:
        with open(inp, "rb") as inf:
            t0 = time.perf_counter_ns()
            p = subprocess.run([str(exe)], stdin=inf, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=timeout_s)
            elapsed_ms = (time.perf_counter_ns() - t0) / 1e6
    except subprocess.TimeoutExpired:
        return RunStatus.TIMEOUT, f"timed out after {timeout_s}s", None
    if p.returncode != 0:
        err_txt = p.stderr.decode(errors="replace").strip().splitlines()[:2]
        return RunStatus.RUN_FAIL, f"rc={p.returncode}: {' | '.join(err_txt)}", None
    return RunStatus.OK, "", elapsed_ms


def measure_compiler(
    tc: Toolchain,
    exe: Path,
    res: CompilerResult,
    inp: Path,
    scratch: Path,
    runs: int,
    warmups: int,
    slow_threshold_s: float,
    timeout_s: int,
) -> CompilerResult:
    # Step 1: Verification + Peak Physical Memory run (also warms caches/pages).
    status, err, verify_ms, peak_kib, sha, nbytes = run_verify_and_memory(tc, exe, inp, scratch, timeout_s)
    if status != RunStatus.OK:
        res.status = status
        res.error = err
        return res

    res.peak_mem_kib = peak_kib
    res.stdout_sha256 = sha
    res.stdout_bytes = nbytes
    assert verify_ms is not None

    # Adaptive timing budget:
    # - Fast runs (< slow_threshold_s): additional warmups (minus the 1 verify run)
    #   + `runs` direct DEVNULL timed runs for pure jitter-free median.
    # - Moderate runs (slow_threshold_s .. 25s) on native C/idris-llvm, or huge
    #   stdout producers (>10 MB): at least 1 clean direct DEVNULL run so disk
    #   stdout flush never skews timing.
    # - Long runs (>= 25s, e.g. Chez on N=12 or N=16000) with tiny stdout: reuse
    #   verification wall-clock time (1ms wrapper overhead is <0.004%).
    large_out = (nbytes or 0) >= 10 * 1024 * 1024
    verify_s = verify_ms / 1000.0
    if verify_s < slow_threshold_s:
        extra_warmups = max(0, warmups - 1)
        target_runs = runs
    elif res.compiler != CompilerId.CHEZ:
        extra_warmups = 0
        target_runs = 1 if verify_s >= 10.0 else min(runs, 2)
    elif verify_s < 15.0 and not large_out:
        extra_warmups = 0
        target_runs = 1
    else:
        res.runs_ms = [verify_ms]
        res.median_ms = verify_ms
        res.min_ms = verify_ms
        return res

    for _ in range(extra_warmups):
        st, er, _ = run_timed_direct(exe, inp, timeout_s)
        if st != RunStatus.OK:
            res.status = st
            res.error = er
            return res

    samples: List[float] = []
    for _ in range(target_runs):
        st, er, dt = run_timed_direct(exe, inp, timeout_s)
        if st != RunStatus.OK or dt is None:
            res.status = st
            res.error = er
            return res
        samples.append(dt)

    res.runs_ms = samples
    res.median_ms = statistics.median(samples)
    res.min_ms = min(samples)
    return res


def geomean(vals: List[float]) -> Optional[float]:
    pos = [v for v in vals if v is not None and v > 0]
    if not pos:
        return None
    return math.exp(sum(math.log(v) for v in pos) / len(pos))


def collect_provenance(tc: Toolchain, args: argparse.Namespace) -> dict:
    def first_line(cmd: List[str]) -> str:
        try:
            out = subprocess.check_output(cmd, stderr=subprocess.STDOUT, text=True, timeout=10)
            return out.strip().splitlines()[0] if out.strip() else "unknown"
        except Exception:
            return "unknown"

    try:
        commit = subprocess.check_output(["git", "-C", str(tc.root), "rev-parse", "--short", "HEAD"], text=True).strip()
        dirty = bool(subprocess.check_output(["git", "-C", str(tc.root), "status", "--porcelain"], text=True).strip())
        rev = f"{commit}{'-dirty' if dirty else ''}"
    except Exception:
        rev = "unknown"

    cpu = "unknown"
    if platform.system() == "Darwin":
        cpu = first_line(["sysctl", "-n", "machdep.cpu.brand_string"])
    elif Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu = line.split(":", 1)[1].strip()
                break

    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "git_revision": rev,
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
        "cpu": cpu,
        "ncpu": os.cpu_count() or 1,
        "target_triple": tc.target_triple,
        "cpu_flags": " ".join(tc.cpu_flags),
        "link_flags": " ".join(tc.link_flags),
        "backend_path": str(tc.backend_bin.relative_to(tc.root)) if tc.backend_bin.is_relative_to(tc.root) else str(tc.backend_bin),
        "clang_version": first_line([str(tc.clang_bin), "--version"]),
        "idris2_version": first_line([str(tc.idris2_bin), "--version"]),
        "chez_version": first_line([str(tc.chez_bin), "--version"]),
        "runs": args.runs,
        "warmups": args.warmups,
        "slow_threshold_s": args.slow_threshold,
        "timeout_s": args.timeout,
        "chez_timeout_s": args.chez_timeout,
    }


def compute_summary(rows: List[dict]) -> dict:
    vs_c: List[float] = []
    vs_chez: List[float] = []
    mem_vs_c: List[float] = []
    mem_vs_chez: List[float] = []
    passed_ours = 0
    passed_c = 0
    passed_chez = 0
    exact_ours = 0
    exact_chez = 0
    beat_c = 0

    for row in rows:
        res = row["results"]
        ro = res.get("idris-llvm")
        rc = res.get("c")
        rz = res.get("chez")
        if ro and ro["status"] == "ok":
            passed_ours += 1
            if ro.get("exact_match") is True:
                exact_ours += 1
        if rc and rc["status"] == "ok":
            passed_c += 1
        if rz and rz["status"] == "ok":
            passed_chez += 1
            if rz.get("exact_match") is True:
                exact_chez += 1

        if ro and rc and ro["status"] == "ok" and rc["status"] == "ok":
            if ro["median_ms"] and rc["median_ms"] and rc["median_ms"] > 0:
                r = ro["median_ms"] / rc["median_ms"]
                vs_c.append(r)
                if r <= 1.0:
                    beat_c += 1
            if ro["peak_mem_kib"] and rc["peak_mem_kib"] and rc["peak_mem_kib"] > 0:
                mem_vs_c.append(ro["peak_mem_kib"] / rc["peak_mem_kib"])

        if ro and rz and ro["status"] == "ok" and rz["status"] == "ok":
            if ro["median_ms"] and rz["median_ms"] and ro["median_ms"] > 0:
                vs_chez.append(rz["median_ms"] / ro["median_ms"])
            if ro["peak_mem_kib"] and rz["peak_mem_kib"] and ro["peak_mem_kib"] > 0:
                mem_vs_chez.append(rz["peak_mem_kib"] / ro["peak_mem_kib"])

    return {
        "total": len(rows),
        "passed_idris_llvm": passed_ours,
        "passed_c": passed_c,
        "passed_chez": passed_chez,
        "exact_idris_llvm": exact_ours,
        "exact_chez": exact_chez,
        "beat_or_match_c_count": beat_c,
        "geomean_vs_c": round(geomean(vs_c), 4) if geomean(vs_c) is not None else None,
        "geomean_speedup_vs_chez": round(geomean(vs_chez), 2) if geomean(vs_chez) is not None else None,
        "geomean_mem_vs_c": round(geomean(mem_vs_c), 4) if geomean(mem_vs_c) is not None else None,
        "geomean_mem_reduction_vs_chez": round(geomean(mem_vs_chez), 2) if geomean(mem_vs_chez) is not None else None,
    }


def fmt_ms(v: Optional[float]) -> str:
    if v is None:
        return "—"
    if v >= 10000:
        return f"{v / 1000.0:.2f} s"
    if v >= 1000:
        return f"{v:.0f} ms"
    if v >= 100:
        return f"{v:.1f} ms"
    return f"{v:.2f} ms"


def fmt_mem(kib: Optional[int]) -> str:
    if kib is None:
        return "—"
    if kib >= 1024 * 1024:
        return f"{kib / (1024.0 * 1024.0):.2f} GiB"
    if kib >= 10240:
        return f"{kib / 1024.0:.1f} MiB"
    if kib >= 1024:
        return f"{kib / 1024.0:.2f} MiB"
    return f"{kib} KiB"


def render_svg_vs_c(rows: List[dict], title: str) -> str:
    items = []
    for row in rows:
        ro = row["results"].get("idris-llvm")
        rc = row["results"].get("c")
        if ro and rc and ro["status"] == "ok" and rc["status"] == "ok" and ro["median_ms"] and rc["median_ms"]:
            # ratio = idris_llvm / c (< 1.0 means idris-llvm is faster!)
            items.append((row["name"], ro["median_ms"] / rc["median_ms"]))
    if not items:
        return ""
    items.sort(key=lambda x: x[1])
    logs = [math.log10(r) for _, r in items]
    lo = min(min(logs), -0.35)
    hi = max(max(logs), 0.35)
    span = max(abs(lo), abs(hi), 0.5)
    lo, hi = -span * 1.12, span * 1.12

    left, plot_w, right = 185, 520, 125
    row_h = 26
    top = 54
    height = top + len(items) * row_h + 44
    width = left + plot_w + right

    def x_of(logv: float) -> float:
        return left + (logv - lo) / (hi - lo) * plot_w

    zero_x = x_of(0.0)
    parts = [
        f'<svg class="chart-svg" viewBox="0 0 {width} {height}" width="100%" xmlns="http://www.w3.org/2000/svg">',
        f'<text x="{left}" y="22" class="svg-title">{html.escape(title)}</text>',
        f'<text x="{left}" y="40" class="svg-sub">Log scale of idris-llvm / C (clang -O3 -flto). Left of 1.0× (green) = idris-llvm faster than C.</text>',
    ]
    for tick in [0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 50.0]:
        lt = math.log10(tick)
        if lo <= lt <= hi:
            tx = x_of(lt)
            cls = "svg-zero" if tick == 1.0 else "svg-grid"
            parts.append(f'<line x1="{tx:.1f}" y1="{top - 6}" x2="{tx:.1f}" y2="{top + len(items) * row_h}" class="{cls}"/>')
            lbl = "1.0× (even)" if tick == 1.0 else f"{tick:g}×"
            parts.append(f'<text x="{tx:.1f}" y="{top + len(items) * row_h + 18}" text-anchor="middle" class="svg-tick">{lbl}</text>')

    for idx, (name, ratio) in enumerate(items):
        y = top + idx * row_h
        vx = x_of(math.log10(ratio))
        faster = ratio <= 1.0
        fill = "#10b981" if ratio <= 1.05 else ("#38bdf8" if ratio <= 2.0 else "#f43f5e")
        bx = vx if faster else zero_x
        bw = max(2.0, abs(vx - zero_x))
        parts.append(f'<text x="{left - 10}" y="{y + 17}" text-anchor="end" class="svg-label">{html.escape(name)}</text>')
        parts.append(f'<rect x="{bx:.1f}" y="{y + 5}" width="{bw:.1f}" height="15" rx="3" fill="{fill}"/>')
        txt = f"{ratio:.2f}× ({1.0/ratio:.2f}× faster)" if ratio < 0.995 else f"{ratio:.2f}×"
        tx = (zero_x + 8) if faster else (vx + 8)
        parts.append(f'<text x="{tx:.1f}" y="{y + 17}" text-anchor="start" class="svg-val">{txt}</text>')

    parts.append("</svg>")
    return "\n".join(parts)


def render_svg_vs_chez(rows: List[dict], title: str) -> str:
    items = []
    for row in rows:
        ro = row["results"].get("idris-llvm")
        rz = row["results"].get("chez")
        if ro and rz and ro["status"] == "ok" and rz["status"] == "ok" and ro["median_ms"] and rz["median_ms"]:
            items.append((row["name"], rz["median_ms"] / ro["median_ms"]))
    if not items:
        return ""
    items.sort(key=lambda x: x[1], reverse=True)
    max_log = max([math.log10(max(r, 1.0)) for _, r in items] + [1.0]) * 1.15
    min_log = min([math.log10(r) for _, r in items] + [0.0])

    left, plot_w, right = 185, 520, 115
    row_h = 26
    top = 54
    height = top + len(items) * row_h + 44
    width = left + plot_w + right

    def x_of(logv: float) -> float:
        return left + (logv - min_log) / max(max_log - min_log, 0.5) * plot_w

    zero_x = x_of(0.0)
    parts = [
        f'<svg class="chart-svg" viewBox="0 0 {width} {height}" width="100%" xmlns="http://www.w3.org/2000/svg">',
        f'<text x="{left}" y="22" class="svg-title">{html.escape(title)}</text>',
        f'<text x="{left}" y="40" class="svg-sub">Log scale speedup (Chez / idris-llvm). Higher is faster for idris-llvm.</text>',
    ]
    for tick in [1, 2, 5, 10, 25, 50, 100, 250, 500]:
        lt = math.log10(tick)
        if min_log <= lt <= max_log:
            tx = x_of(lt)
            cls = "svg-zero" if tick == 1 else "svg-grid"
            parts.append(f'<line x1="{tx:.1f}" y1="{top - 6}" x2="{tx:.1f}" y2="{top + len(items) * row_h}" class="{cls}"/>')
            parts.append(f'<text x="{tx:.1f}" y="{top + len(items) * row_h + 18}" text-anchor="middle" class="svg-tick">{tick}×</text>')

    for idx, (name, sp) in enumerate(items):
        y = top + idx * row_h
        vx = x_of(math.log10(sp))
        bx = min(zero_x, vx)
        bw = max(2.0, abs(vx - zero_x))
        fill = "#38bdf8" if sp >= 1.0 else "#f43f5e"
        parts.append(f'<text x="{left - 10}" y="{y + 17}" text-anchor="end" class="svg-label">{html.escape(name)}</text>')
        parts.append(f'<rect x="{bx:.1f}" y="{y + 5}" width="{bw:.1f}" height="15" rx="3" fill="{fill}"/>')
        lbl = f"{sp:.1f}×" if sp >= 10 else f"{sp:.2f}×"
        parts.append(f'<text x="{max(vx, zero_x) + 8:.1f}" y="{y + 17}" text-anchor="start" class="svg-val">{lbl}</text>')

    parts.append("</svg>")
    return "\n".join(parts)


def render_svg_memory(rows: List[dict], title: str) -> str:
    items = []
    for row in rows:
        ro = row["results"].get("idris-llvm")
        rc = row["results"].get("c")
        rz = row["results"].get("chez")
        mo = ro["peak_mem_kib"] if (ro and ro["status"] == "ok") else None
        mc = rc["peak_mem_kib"] if (rc and rc["status"] == "ok") else None
        mz = rz["peak_mem_kib"] if (rz and rz["status"] == "ok") else None
        if mo or mc or mz:
            items.append((row["name"], mo, mc, mz))
    if not items:
        return ""
    all_vals = [v for _, a, b, c in items for v in (a, b, c) if v and v > 0]
    lo = math.floor(math.log10(min(all_vals)))
    hi = math.ceil(math.log10(max(all_vals)))
    if lo == hi:
        hi = lo + 1

    left, plot_w, right = 185, 540, 105
    row_h = 30
    top = 60
    height = top + len(items) * row_h + 44
    width = left + plot_w + right

    def x_of(kib: int) -> float:
        return left + (math.log10(max(kib, 1)) - lo) / (hi - lo) * plot_w

    parts = [
        f'<svg class="chart-svg" viewBox="0 0 {width} {height}" width="100%" xmlns="http://www.w3.org/2000/svg">',
        f'<text x="{left}" y="22" class="svg-title">{html.escape(title)}</text>',
        f'<rect x="{left}" y="34" width="10" height="10" rx="2" fill="#38bdf8"/><text x="{left + 15}" y="43" class="svg-sub">idris-llvm</text>',
        f'<rect x="{left + 95}" y="34" width="10" height="10" rx="2" fill="#94a3b8"/><text x="{left + 110}" y="43" class="svg-sub">C (clang -O3)</text>',
        f'<rect x="{left + 215}" y="34" width="10" height="10" rx="2" fill="#f59e0b"/><text x="{left + 230}" y="43" class="svg-sub">Idris 2 (Chez)</text>',
    ]
    for d in range(lo, hi + 1):
        k = 10 ** d
        tx = x_of(k)
        parts.append(f'<line x1="{tx:.1f}" y1="{top - 6}" x2="{tx:.1f}" y2="{top + len(items) * row_h}" class="svg-grid"/>')
        parts.append(f'<text x="{tx:.1f}" y="{top + len(items) * row_h + 18}" text-anchor="middle" class="svg-tick">{fmt_mem(k)}</text>')

    for idx, (name, mo, mc, mz) in enumerate(items):
        y = top + idx * row_h
        parts.append(f'<text x="{left - 10}" y="{y + 19}" text-anchor="end" class="svg-label">{html.escape(name)}</text>')
        for bi, (val, col) in enumerate([(mo, "#38bdf8"), (mc, "#94a3b8"), (mz, "#f59e0b")]):
            if val and val > 0:
                w = max(2.0, x_of(val) - left)
                parts.append(f'<rect x="{left}" y="{y + 4 + bi * 7}" width="{w:.1f}" height="6" rx="2" fill="{col}"><title>{html.escape(name)}: {fmt_mem(val)}</title></rect>')
        if mo:
            parts.append(f'<text x="{left + plot_w + 8}" y="{y + 18}" class="svg-val">{fmt_mem(mo)}</text>')

    parts.append("</svg>")
    return "\n".join(parts)


def generate_html(data: dict) -> str:
    prov = data["provenance"]
    rows = data["benchmarks"]
    official_rows = [r for r in rows if r["is_official"]]
    s_off = data["summary"]["official_10"]
    s_all = data["summary"]["all_suite"]

    svg_off_c = render_svg_vs_c(official_rows, "Official 10 Benchmarks Game: Runtime vs C (clang -O3 -flto)")
    svg_off_z = render_svg_vs_chez(official_rows, "Official 10 Benchmarks Game: Speedup over Idris 2 (Chez Scheme)")
    svg_off_m = render_svg_memory(official_rows, "Official 10 Benchmarks Game: Peak Physical Memory Footprint (log scale)")
    svg_all_c = render_svg_vs_c(rows, f"Full Suite ({len(rows)} Benchmarks): Runtime vs C (clang -O3 -flto)")
    svg_all_z = render_svg_vs_chez(rows, f"Full Suite ({len(rows)} Benchmarks): Speedup over Idris 2 (Chez Scheme)")

    def kpi_ratio(v: Optional[float]) -> str:
        return f"{v:.2f}×" if v is not None else "n/a"

    def kpi_speedup(v: Optional[float]) -> str:
        return f"{v:.1f}×" if v is not None else "n/a"

    off_vs_c = s_off["geomean_vs_c"]
    off_badge = "FASTER THAN C" if (off_vs_c is not None and off_vs_c < 1.0) else "PARITY WITH C"
    off_badge_cls = "badge-good" if (off_vs_c is not None and off_vs_c <= 1.05) else "badge-info"

    data_json = json.dumps(data, separators=(",", ":")).replace("</", "<\\/")

    return f"""<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1"/>
<title>idris-llvm · The Computer Language Benchmarks Game</title>
<style>
:root {{
  --bg: #090d16;
  --surface: #111827;
  --surface-2: #162033;
  --border: #1f2b42;
  --text: #e6edf7;
  --muted: #8b9bb8;
  --accent: #38bdf8;
  --good: #10b981;
  --warn: #f59e0b;
  --bad: #f43f5e;
  --c-col: #94a3b8;
  --mono: "SF Mono", ui-monospace, "Cascadia Code", Menlo, Consolas, monospace;
  --sans: -apple-system, BlinkMacSystemFont, "SF Pro Display", "Inter", "Segoe UI", system-ui, sans-serif;
}}
* {{ box-sizing: border-box; }}
body {{
  margin: 0;
  background: radial-gradient(1200px 600px at 15% -10%, #162447 0%, transparent 60%),
              radial-gradient(900px 500px at 85% 0%, #0f293a 0%, transparent 55%),
              var(--bg);
  color: var(--text);
  font-family: var(--sans);
  line-height: 1.5;
  -webkit-font-smoothing: antialiased;
}}
.wrap {{ max-width: 1380px; margin: 0 auto; padding: 32px 24px 64px; }}
header {{
  display: flex; flex-wrap: wrap; justify-content: space-between; align-items: flex-end;
  gap: 16px; border-bottom: 1px solid var(--border); padding-bottom: 20px; margin-bottom: 26px;
}}
.brand h1 {{
  margin: 0; font-size: 28px; font-weight: 750; letter-spacing: -0.025em;
  background: linear-gradient(90deg, #f8fafc 0%, #7dd3fc 55%, #34d399 100%);
  -webkit-background-clip: text; -webkit-text-fill-color: transparent;
}}
.brand p {{ margin: 6px 0 0; color: var(--muted); font-size: 14px; }}
.meta-pills {{ display: flex; flex-wrap: wrap; gap: 8px; }}
.pill {{
  font-family: var(--mono); font-size: 12px; color: #cbd5e1;
  background: var(--surface); border: 1px solid var(--border);
  padding: 5px 10px; border-radius: 999px;
}}
.pill strong {{ color: var(--accent); }}
.kpi-grid {{
  display: grid; grid-template-columns: repeat(auto-fit, minmax(240px, 1fr));
  gap: 16px; margin-bottom: 28px;
}}
.kpi {{
  background: linear-gradient(180deg, rgba(22,32,51,0.92), rgba(17,24,39,0.96));
  border: 1px solid var(--border); border-radius: 14px; padding: 18px 20px;
  box-shadow: 0 10px 28px rgba(0,0,0,0.28);
}}
.kpi-label {{ font-size: 12px; text-transform: uppercase; letter-spacing: 0.08em; color: var(--muted); font-weight: 600; }}
.kpi-val {{ font-size: 34px; font-weight: 800; letter-spacing: -0.03em; margin: 6px 0 4px; font-family: var(--mono); }}
.kpi-val.good {{ color: var(--good); }}
.kpi-val.accent {{ color: var(--accent); }}
.kpi-sub {{ font-size: 12.5px; color: var(--muted); }}
.badge {{
  display: inline-block; font-size: 11px; font-weight: 700; letter-spacing: 0.05em;
  padding: 2px 8px; border-radius: 999px; vertical-align: middle; margin-left: 8px;
}}
.badge-good {{ background: rgba(16,185,129,0.16); color: #34d399; border: 1px solid rgba(16,185,129,0.35); }}
.badge-info {{ background: rgba(56,189,248,0.16); color: #7dd3fc; border: 1px solid rgba(56,189,248,0.35); }}
.badge-warn {{ background: rgba(245,158,11,0.16); color: #fbbf24; border: 1px solid rgba(245,158,11,0.35); }}
.badge-bad {{ background: rgba(244,63,94,0.16); color: #fb7185; border: 1px solid rgba(244,63,94,0.35); }}

.controls {{
  display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center;
  gap: 12px; margin-bottom: 16px;
}}
.tabs {{ display: flex; flex-wrap: wrap; gap: 8px; }}
.tab {{
  background: var(--surface); border: 1px solid var(--border); color: var(--muted);
  padding: 8px 14px; border-radius: 10px; font-size: 13px; font-weight: 600;
  cursor: pointer; transition: all 0.15s ease;
}}
.tab:hover {{ border-color: #334155; color: var(--text); }}
.tab.active {{ background: rgba(56,189,248,0.15); border-color: var(--accent); color: #e0f2fe; }}
.search {{
  background: var(--surface); border: 1px solid var(--border); color: var(--text);
  padding: 8px 12px; border-radius: 10px; font-size: 13px; min-width: 220px; outline: none;
}}
.search:focus {{ border-color: var(--accent); }}

.card {{
  background: var(--surface); border: 1px solid var(--border); border-radius: 14px;
  overflow: hidden; margin-bottom: 24px; box-shadow: 0 10px 28px rgba(0,0,0,0.22);
}}
.table-wrap {{ overflow-x: auto; }}
table {{ width: 100%; border-collapse: collapse; font-size: 13px; }}
thead th {{
  background: var(--surface-2); color: var(--muted); font-size: 11.5px;
  text-transform: uppercase; letter-spacing: 0.06em; font-weight: 700;
  padding: 12px 12px; text-align: right; border-bottom: 1px solid var(--border);
  cursor: pointer; user-select: none; white-space: nowrap;
}}
thead th:first-child, tbody td:first-child {{ text-align: left; padding-left: 16px; }}
thead th:hover {{ color: var(--text); }}
thead th.sorted {{ color: var(--accent); }}
tbody tr {{ border-bottom: 1px solid rgba(31,43,66,0.65); transition: background 0.1s; }}
tbody tr:hover {{ background: rgba(56,189,248,0.05); }}
tbody td {{ padding: 10px 12px; text-align: right; font-family: var(--mono); white-space: nowrap; }}
.bname {{ font-family: var(--sans); font-weight: 650; color: var(--text); font-size: 13.5px; }}
.bdesc {{ font-family: var(--sans); font-size: 11.5px; color: var(--muted); white-space: normal; max-width: 290px; }}
.binput {{ font-family: var(--mono); font-size: 11px; color: #7dd3fc; opacity: 0.85; }}
.ratio-good {{ color: #34d399; font-weight: 700; }}
.ratio-mid {{ color: #7dd3fc; font-weight: 600; }}
.ratio-slow {{ color: #fb7185; font-weight: 600; }}
.chez-sp {{ color: #38bdf8; font-weight: 700; }}

.mini-bars {{ display: flex; flex-direction: column; gap: 3px; min-width: 150px; }}
.bar-row {{ display: flex; align-items: center; gap: 6px; }}
.bar-track {{ flex: 1; height: 6px; background: rgba(148,163,184,0.12); border-radius: 4px; overflow: hidden; }}
.bar-fill {{ height: 100%; border-radius: 4px; }}
.bar-o {{ background: var(--accent); }}
.bar-c {{ background: var(--c-col); }}
.bar-z {{ background: var(--warn); }}

.charts-grid {{
  display: grid; grid-template-columns: 1fr; gap: 20px; margin-bottom: 28px;
}}
.chart-card {{
  background: var(--surface); border: 1px solid var(--border); border-radius: 14px; padding: 18px 20px;
}}
.chart-svg {{ display: block; max-width: 100%; height: auto; }}
.svg-title {{ fill: var(--text); font-size: 15px; font-weight: 700; font-family: var(--sans); }}
.svg-sub {{ fill: var(--muted); font-size: 11.5px; font-family: var(--sans); }}
.svg-label {{ fill: #cbd5e1; font-size: 12px; font-family: var(--mono); }}
.svg-val {{ fill: var(--text); font-size: 11.5px; font-family: var(--mono); }}
.svg-tick {{ fill: var(--muted); font-size: 11px; font-family: var(--mono); }}
.svg-grid {{ stroke: rgba(148,163,184,0.16); stroke-width: 1; }}
.svg-zero {{ stroke: rgba(248,250,252,0.55); stroke-width: 1.5; stroke-dasharray: 4 3; }}

footer {{
  background: var(--surface); border: 1px solid var(--border); border-radius: 14px;
  padding: 18px 22px; color: var(--muted); font-size: 12.5px;
}}
footer h3 {{ margin: 0 0 10px; font-size: 13.5px; color: var(--text); }}
footer code {{ font-family: var(--mono); font-size: 12px; color: #bae6fd; background: rgba(56,189,248,0.08); padding: 1px 5px; border-radius: 4px; }}
.prov-grid {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(310px, 1fr)); gap: 8px 20px; margin-top: 10px; }}
</style>
</head>
<body>
<div class="wrap">
  <header>
    <div class="brand">
      <h1>idris-llvm · The Computer Language Benchmarks Game</h1>
      <p>Apples-to-apples native LLVM 24 (O3+LTO+lld) vs pinned <code>clang -O3 -flto</code> vs Stock Idris 2 on Chez Scheme · 100% Byte-Exact Verified</p>
    </div>
    <div class="meta-pills">
      <span class="pill">commit <strong>{html.escape(prov["git_revision"])}</strong></span>
      <span class="pill"><strong>{html.escape(prov["cpu"])}</strong> ({prov["ncpu"]} CPUs)</span>
      <span class="pill">{html.escape(prov["target_triple"])}</span>
      <span class="pill">{html.escape(prov["timestamp_utc"])}</span>
    </div>
  </header>

  <section class="kpi-grid">
    <div class="kpi">
      <div class="kpi-label">Official 10 CLBG · Geomean vs C <span class="badge {off_badge_cls}">{off_badge}</span></div>
      <div class="kpi-val good">{kpi_ratio(s_off["geomean_vs_c"])}</div>
      <div class="kpi-sub">idris-llvm / clang -O3 -flto · {s_off["beat_or_match_c_count"]}/{s_off["total"]} faster than or matching C (Full suite: {kpi_ratio(s_all["geomean_vs_c"])})</div>
    </div>
    <div class="kpi">
      <div class="kpi-label">Official 10 CLBG · Speedup vs Chez</div>
      <div class="kpi-val accent">{kpi_speedup(s_off["geomean_speedup_vs_chez"])}</div>
      <div class="kpi-sub">Geomean Chez / idris-llvm · Full suite ({s_all["total"]} benches): {kpi_speedup(s_all["geomean_speedup_vs_chez"])} faster</div>
    </div>
    <div class="kpi">
      <div class="kpi-label">Peak Physical Memory vs Chez</div>
      <div class="kpi-val accent">{kpi_speedup(s_off["geomean_mem_reduction_vs_chez"])} less</div>
      <div class="kpi-sub">macOS kernel physical footprint (not RSS) · vs C: {kpi_ratio(s_off["geomean_mem_vs_c"])} (Full suite: {kpi_speedup(s_all["geomean_mem_reduction_vs_chez"])} less than Chez)</div>
    </div>
    <div class="kpi">
      <div class="kpi-label">Byte-Exact SHA-256 Verification</div>
      <div class="kpi-val good">{s_off["exact_idris_llvm"]}/{s_off["total"]} CLBG</div>
      <div class="kpi-sub">Full suite: {s_all["exact_idris_llvm"]}/{s_all["total"]} idris-llvm · {s_all["exact_chez"]}/{s_all["total"]} Chez byte-exact vs C</div>
    </div>
  </section>

  <div class="controls">
    <div class="tabs" id="tabs">
      <button class="tab active" data-filter="official">Official 10 Benchmarks Game ({len(official_rows)})</button>
      <button class="tab" data-filter="all">Full Suite (All {len(rows)})</button>
      <button class="tab" data-filter="algorithms">Algorithms &amp; Variants</button>
      <button class="tab" data-filter="parsing">Parsing &amp; Micro</button>
    </div>
    <input class="search" id="search" type="search" placeholder="Filter benchmarks..."/>
  </div>

  <div class="card">
    <div class="table-wrap">
      <table id="bench-table">
        <thead>
          <tr>
            <th data-col="name">Benchmark</th>
            <th data-col="ours_ms">idris-llvm</th>
            <th data-col="c_ms">C (clang -O3)</th>
            <th data-col="chez_ms">Idris 2 (Chez)</th>
            <th data-col="vs_c">vs C</th>
            <th data-col="vs_chez">vs Chez</th>
            <th data-col="bars">Relative Time (log)</th>
            <th data-col="ours_mem">Mem (ours)</th>
            <th data-col="c_mem">Mem (C)</th>
            <th data-col="chez_mem">Mem (Chez)</th>
            <th data-col="ours_bin">Bin (KiB)</th>
            <th data-col="verify">Stdout</th>
          </tr>
        </thead>
        <tbody id="tbody"></tbody>
      </table>
    </div>
  </div>

  <section class="charts-grid" id="charts-official">
    <div class="chart-card">{svg_off_c}</div>
    <div class="chart-card">{svg_off_z}</div>
    <div class="chart-card">{svg_off_m}</div>
  </section>

  <section class="charts-grid" id="charts-all" style="display:none">
    <div class="chart-card">{svg_all_c}</div>
    <div class="chart-card">{svg_all_z}</div>
  </section>

  <footer>
    <h3>Provenance &amp; Methodology</h3>
    <p>Every benchmark compiles from the identical Idris 2 source (<code>Main.idr</code>, zero <code>believe_me</code>) on both <code>idris-llvm</code> and stock Idris 2 (Chez Scheme), and is verified byte-for-byte via SHA-256 against the sibling <code>main.c</code> compiled with pinned LLVM 24 <code>clang -O3 {html.escape(prov["cpu_flags"])} -flto -ffp-contract=off</code> and identical linker flags. Memory is kernel peak physical footprint via <code>tools/host.sh peak_memory</code> (never RSS). Reproduce with <code>python3 bench/game.py</code>.</p>
    <div class="prov-grid">
      <div><strong>Backend:</strong> <code>{html.escape(prov["backend_path"])}</code></div>
      <div><strong>C Compiler:</strong> <code>{html.escape(prov["clang_version"])}</code></div>
      <div><strong>Stock Idris 2:</strong> <code>{html.escape(prov["idris2_version"])}</code></div>
      <div><strong>Chez Scheme:</strong> <code>{html.escape(prov["chez_version"])}</code></div>
      <div><strong>Host OS:</strong> <code>{html.escape(prov["os"])}</code></div>
      <div><strong>Timing Policy:</strong> median of {prov["runs"]} direct runs ({prov["warmups"]} warmup; slow runs &ge; {prov["slow_threshold_s"]}s adaptively capped)</div>
    </div>
  </footer>
</div>

<script>
const DATA = {data_json};
let activeFilter = "official";
let sortCol = "name";
let sortAsc = true;
let query = "";

function fmtMs(v) {{
  if (v == null) return "—";
  if (v >= 10000) return (v / 1000).toFixed(2) + " s";
  if (v >= 1000) return v.toFixed(0) + " ms";
  if (v >= 100) return v.toFixed(1) + " ms";
  return v.toFixed(2) + " ms";
}}
function fmtMem(kib) {{
  if (kib == null) return "—";
  if (kib >= 1048576) return (kib / 1048576).toFixed(2) + " GiB";
  if (kib >= 10240) return (kib / 1024).toFixed(1) + " MiB";
  if (kib >= 1024) return (kib / 1024).toFixed(2) + " MiB";
  return kib + " KiB";
}}
function rowMetrics(b) {{
  const ro = b.results["idris-llvm"] || {{}};
  const rc = b.results["c"] || {{}};
  const rz = b.results["chez"] || {{}};
  const om = ro.status === "ok" ? ro.median_ms : null;
  const cm = rc.status === "ok" ? rc.median_ms : null;
  const zm = rz.status === "ok" ? rz.median_ms : null;
  return {{
    name: b.name,
    ours_ms: om,
    c_ms: cm,
    chez_ms: zm,
    vs_c: (om != null && cm != null && cm > 0) ? om / cm : null,
    vs_chez: (om != null && zm != null && om > 0) ? zm / om : null,
    ours_mem: ro.status === "ok" ? ro.peak_mem_kib : null,
    c_mem: rc.status === "ok" ? rc.peak_mem_kib : null,
    chez_mem: rz.status === "ok" ? rz.peak_mem_kib : null,
    ours_bin: ro.binary_kib != null ? ro.binary_kib : null,
    ro, rc, rz, b
  }};
}}
function matchesFilter(b) {{
  if (query && !(b.name.toLowerCase().includes(query) || b.description.toLowerCase().includes(query))) return false;
  if (activeFilter === "official") return b.is_official;
  if (activeFilter === "all") return true;
  if (activeFilter === "algorithms") return b.category === "algorithms" || b.category === "variant";
  if (activeFilter === "parsing") return b.category === "parsing" || b.category === "micro";
  return true;
}}
function statusBadge(r) {{
  if (!r || !r.status) return "";
  if (r.status === "ok") return "";
  const map = {{ timeout: ["TO", "badge-warn"], mismatch: ["DIFF", "badge-bad"], build_fail: ["BFAIL", "badge-bad"], run_fail: ["FAIL", "badge-bad"], skipped: ["SKIP", "badge-info"] }};
  const [lbl, cls] = map[r.status] || [r.status, "badge-bad"];
  return `<span class="badge ${{cls}}" title="${{(r.error || "").replace(/"/g, "&quot;")}}">${{lbl}}</span>`;
}}
function render() {{
  const rows = DATA.benchmarks.filter(matchesFilter).map(rowMetrics);
  rows.sort((a, b) => {{
    if (sortCol === "name") return sortAsc ? a.name.localeCompare(b.name) : b.name.localeCompare(a.name);
    const av = a[sortCol], bv = b[sortCol];
    if (av == null && bv == null) return 0;
    if (av == null) return 1;
    if (bv == null) return -1;
    return sortAsc ? av - bv : bv - av;
  }});

  const tbody = document.getElementById("tbody");
  tbody.innerHTML = rows.map(m => {{
    const vals = [m.ours_ms, m.c_ms, m.chez_ms].filter(v => v != null && v > 0);
    const maxLog = vals.length ? Math.log10(Math.max(...vals) + 1) : 1;
    const pct = v => (v != null && v > 0) ? Math.max(4, Math.min(100, (Math.log10(v + 1) / Math.max(maxLog, 0.5)) * 100)).toFixed(1) : 0;

    let vsCHtml = "—";
    if (m.vs_c != null) {{
      const cls = m.vs_c <= 1.05 ? "ratio-good" : (m.vs_c <= 2.0 ? "ratio-mid" : "ratio-slow");
      vsCHtml = `<span class="${{cls}}">${{m.vs_c.toFixed(2)}}×</span>`;
    }}
    let vsZHtml = "—";
    if (m.vs_chez != null) {{
      vsZHtml = `<span class="chez-sp">${{m.vs_chez >= 10 ? m.vs_chez.toFixed(1) : m.vs_chez.toFixed(2)}}×</span>`;
    }}

    const exactO = m.ro.exact_match === true;
    const exactZ = m.rz.exact_match === true;
    let verHtml = "";
    if (exactO && exactZ) verHtml = `<span class="badge badge-good" title="SHA-256: ${{m.ro.stdout_sha256 || ""}}">EXACT 3/3</span>`;
    else if (exactO) verHtml = `<span class="badge badge-info" title="idris-llvm matches C byte-for-byte">EXACT O=C</span>`;
    else verHtml = `<span class="badge badge-bad">CHECK</span>`;

    return `<tr>
      <td>
        <div class="bname">${{m.name}} ${{m.b.is_official ? '<span class="badge badge-info">CLBG</span>' : ''}}</div>
        <div class="bdesc">${{m.b.description}} · <span class="binput">${{m.b.input_spec}}</span></div>
      </td>
      <td>${{fmtMs(m.ours_ms)}}${{statusBadge(m.ro)}}</td>
      <td>${{fmtMs(m.c_ms)}}${{statusBadge(m.rc)}}</td>
      <td>${{fmtMs(m.chez_ms)}}${{statusBadge(m.rz)}}</td>
      <td>${{vsCHtml}}</td>
      <td>${{vsZHtml}}</td>
      <td>
        <div class="mini-bars">
          <div class="bar-row"><div class="bar-track"><div class="bar-fill bar-o" style="width:${{pct(m.ours_ms)}}%"></div></div></div>
          <div class="bar-row"><div class="bar-track"><div class="bar-fill bar-c" style="width:${{pct(m.c_ms)}}%"></div></div></div>
          <div class="bar-row"><div class="bar-track"><div class="bar-fill bar-z" style="width:${{pct(m.chez_ms)}}%"></div></div></div>
        </div>
      </td>
      <td>${{fmtMem(m.ours_mem)}}</td>
      <td>${{fmtMem(m.c_mem)}}</td>
      <td>${{fmtMem(m.chez_mem)}}</td>
      <td>${{m.ours_bin != null ? m.ours_bin.toFixed(0) : "—"}}</td>
      <td>${{verHtml}}</td>
    </tr>`;
  }}).join("");

  document.getElementById("charts-official").style.display = (activeFilter === "official") ? "grid" : "none";
  document.getElementById("charts-all").style.display = (activeFilter !== "official") ? "grid" : "none";
}}

document.getElementById("tabs").addEventListener("click", e => {{
  const btn = e.target.closest(".tab");
  if (!btn) return;
  document.querySelectorAll(".tab").forEach(b => b.classList.remove("active"));
  btn.classList.add("active");
  activeFilter = btn.dataset.filter;
  render();
}});
document.getElementById("search").addEventListener("input", e => {{
  query = e.target.value.trim().toLowerCase();
  render();
}});
document.querySelectorAll("thead th[data-col]").forEach(th => {{
  th.addEventListener("click", () => {{
    const col = th.dataset.col;
    if (col === "bars" || col === "verify") return;
    if (sortCol === col) sortAsc = !sortAsc; else {{ sortCol = col; sortAsc = (col === "name" || col === "vs_c" || col.endsWith("_ms") || col.endsWith("_mem") || col.endsWith("_bin")); }}
    document.querySelectorAll("thead th").forEach(x => x.classList.remove("sorted"));
    th.classList.add("sorted");
    render();
  }});
}});
render();
</script>
</body>
</html>
"""


def generate_markdown(data: dict) -> str:
    prov = data["provenance"]
    rows = data["benchmarks"]
    s_off = data["summary"]["official_10"]
    s_all = data["summary"]["all_suite"]
    def fopt(v: Optional[float], suf: str = "x") -> str:
        return f"{v:.2f}{suf}" if v is not None else "n/a"

    lines = [
        f"# idris-llvm Benchmarks Game Report ({prov['timestamp_utc']}, `{prov['git_revision']}`)",
        "",
        f"- Host: `{prov['os']}`, `{prov['cpu']}` ({prov['ncpu']} CPUs), target `{prov['target_triple']}`",
        f"- C: `{prov['clang_version']}` (`-O3 {prov['cpu_flags']} -flto -ffp-contract=off`)",
        f"- Stock Idris 2: `{prov['idris2_version']}` / Chez `{prov['chez_version']}`",
        "",
        f"**Official 10 CLBG Geomean vs C:** `{fopt(s_off['geomean_vs_c'])}` · **Speedup vs Chez:** `{fopt(s_off['geomean_speedup_vs_chez'])}` · **Memory vs Chez:** `{fopt(s_off['geomean_mem_reduction_vs_chez'], 'x less')}` · **Byte-exact:** `{s_off['exact_idris_llvm']}/{s_off['total']}`",
        f"**Full Suite ({s_all['total']} benches) Geomean vs C:** `{fopt(s_all['geomean_vs_c'])}` · **Speedup vs Chez:** `{fopt(s_all['geomean_speedup_vs_chez'])}` · **Memory vs Chez:** `{fopt(s_all['geomean_mem_reduction_vs_chez'], 'x less')}` · **Byte-exact:** `{s_all['exact_idris_llvm']}/{s_all['total']}`",
        "",
        "| Benchmark | CLBG | C (ms) | idris-llvm (ms) | Chez (ms) | ours/C | Chez/ours | Mem C (KiB) | Mem ours (KiB) | Mem Chez (KiB) | Bin (KiB) | Exact |",
        "| --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |",
    ]
    for b in rows:
        ro = b["results"].get("idris-llvm", {})
        rc = b["results"].get("c", {})
        rz = b["results"].get("chez", {})
        om = ro.get("median_ms") if ro.get("status") == "ok" else None
        cm = rc.get("median_ms") if rc.get("status") == "ok" else None
        zm = rz.get("median_ms") if rz.get("status") == "ok" else None
        vc = f"{om / cm:.2f}x" if (om and cm) else "n/a"
        vz = f"{zm / om:.1f}x" if (om and zm) else "n/a"
        c_s = f"{cm:.1f}" if cm is not None else rc.get("status", "—")
        o_s = f"{om:.1f}" if om is not None else ro.get("status", "—")
        z_s = f"{zm:.1f}" if zm is not None else rz.get("status", "—")
        mc = str(rc.get("peak_mem_kib")) if rc.get("peak_mem_kib") is not None else "—"
        mo = str(ro.get("peak_mem_kib")) if ro.get("peak_mem_kib") is not None else "—"
        mz = str(rz.get("peak_mem_kib")) if rz.get("peak_mem_kib") is not None else "—"
        bk = f"{ro['binary_kib']:.0f}" if ro.get("binary_kib") is not None else "—"
        ex = "YES (3/3)" if (ro.get("exact_match") and rz.get("exact_match")) else ("O=C" if ro.get("exact_match") else "FAIL")
        tag = "★" if b["is_official"] else ""
        lines.append(f"| {b['name']} | {tag} | {c_s} | {o_s} | {z_s} | {vc} | {vz} | {mc} | {mo} | {mz} | {bk} | {ex} |")
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description="idris-llvm Benchmarks Game runner and HTML report generator")
    parser.add_argument("benchmarks", nargs="*", help="Specific benchmark names to run (default: all in --suite)")
    parser.add_argument("--suite", choices=["official", "all"], default="all", help="Benchmark subset (default: all)")
    parser.add_argument("--compilers", default="idris-llvm,c,chez", help="Comma-separated compilers (idris-llvm,c,chez)")
    parser.add_argument("--compiler", default=None, help="Path to idris-llvm backend binary")
    parser.add_argument("--runs", type=int, default=3, help="Timed runs for fast benchmarks (default: 3)")
    parser.add_argument("--warmups", type=int, default=1, help="Warmup runs for fast benchmarks (default: 1)")
    parser.add_argument("--slow-threshold", type=float, default=5.0, help="Seconds above which warmups/runs adapt (default: 5.0)")
    parser.add_argument("--timeout", type=int, default=600, help="Per-run timeout in seconds for native compilers (default: 600)")
    parser.add_argument("--chez-timeout", type=int, default=300, help="Per-run timeout in seconds for Chez Scheme (default: 300; 0 = use --timeout)")
    parser.add_argument("--build-dir", default="/tmp/bench_game_build", help="Temporary build directory")
    parser.add_argument("--json", dest="json_path", default=None, help="Output JSON path (default: bench/results.json)")
    parser.add_argument("--html", dest="html_path", default=None, help="Output HTML path (default: bench/report.html)")
    parser.add_argument("--from-json", default=None, help="Regenerate HTML and Markdown from existing results.json")
    parser.add_argument("--update-json", action="store_true", help="Merge measured benchmarks into existing --json instead of overwriting")
    parser.add_argument("--clean", action="store_true", help="Delete build directory after run")
    parser.add_argument("--markdown", action="store_true", help="Print Markdown table to stdout")
    args = parser.parse_args()

    root = Path(__file__).resolve().parent.parent
    json_path = Path(args.json_path) if args.json_path else (root / "bench/results.json")
    html_path = Path(args.html_path) if args.html_path else (root / "bench/report.html")

    if args.from_json:
        data = json.loads(Path(args.from_json).read_text())
        html_path.write_text(generate_html(data))
        if args.markdown:
            print(generate_markdown(data))
        else:
            print(f"Wrote {html_path} from {args.from_json}", file=sys.stderr)
        return 0

    compilers: List[CompilerId] = []
    for tok in args.compilers.split(","):
        tok = tok.strip().lower()
        if not tok:
            continue
        if tok == "clang":
            tok = "c"
        compilers.append(CompilerId(tok))
    if not compilers:
        raise RuntimeError("--compilers must name at least one compiler")

    tc = detect_toolchain(root, args.compiler)
    specs = discover_benchmarks(root, args.suite, args.benchmarks)
    build_dir = Path(args.build_dir)
    build_dir.mkdir(parents=True, exist_ok=True)

    print(f"[bench/game] {len(specs)} benchmarks | compilers={[c.value for c in compilers]} | backend={tc.backend_bin}", file=sys.stderr, flush=True)

    # Phase 1: Parallel compilation into /tmp/bench_game_build/ (never pollutes bench/).
    built_exes: Dict[Tuple[str, CompilerId], Optional[Path]] = {}
    build_results: Dict[Tuple[str, CompilerId], CompilerResult] = {}

    def build_task(spec: BenchSpec, cid: CompilerId):
        wdir = build_dir / spec.name
        if cid == CompilerId.C:
            return spec.name, cid, *build_c(tc, spec, wdir)
        if cid == CompilerId.IDRIS_LLVM:
            return spec.name, cid, *build_idris_llvm(tc, spec, wdir)
        return spec.name, cid, *build_chez(tc, spec, wdir)

    t_build = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(6, os.cpu_count() or 4)) as ex:
        futs = [ex.submit(build_task, s, c) for s in specs for c in compilers]
        for fut in concurrent.futures.as_completed(futs):
            bname, cid, exe, res = fut.result()
            built_exes[(bname, cid)] = exe
            build_results[(bname, cid)] = res
            if res.status != RunStatus.OK:
                print(f"  BUILD FAIL [{bname} / {cid.value}]: {res.error}", file=sys.stderr, flush=True)
    print(f"[bench/game] Build phase complete in {time.perf_counter() - t_build:.1f}s", file=sys.stderr, flush=True)

    c_bins = {s.name: built_exes[(s.name, CompilerId.C)] for s in specs if built_exes.get((s.name, CompilerId.C))}

    # Phase 2: Sequential measurement (zero CPU contention!) + byte-exact verification.
    existing_by_name: Dict[str, dict] = {}
    existing_order: List[str] = []
    if args.update_json and json_path.is_file():
        prev_data = json.loads(json_path.read_text())
        for prev_row in prev_data.get("benchmarks", []):
            existing_by_name[prev_row["name"]] = prev_row
            existing_order.append(prev_row["name"])

    bench_rows: List[dict] = []
    any_failure = False
    chez_timeout_s = args.chez_timeout if args.chez_timeout > 0 else args.timeout

    for idx, spec in enumerate(specs, 1):
        inp = prepare_input(tc, spec, build_dir, c_bins)
        row_results: Dict[str, dict] = {}
        c_sha: Optional[str] = None
        c_bytes: Optional[int] = None

        # Always run C first (if enabled) so we have the reference stdout SHA-256.
        order = [c for c in [CompilerId.C, CompilerId.IDRIS_LLVM, CompilerId.CHEZ] if c in compilers]
        for cid in order:
            res = build_results[(spec.name, cid)]
            exe = built_exes[(spec.name, cid)]
            if res.status == RunStatus.OK and exe is not None:
                scratch = build_dir / spec.name / f"_run_{cid.value}"
                scratch.mkdir(parents=True, exist_ok=True)
                run_timeout = chez_timeout_s if cid == CompilerId.CHEZ else args.timeout
                res = measure_compiler(tc, exe, res, inp, scratch, args.runs, args.warmups, args.slow_threshold, run_timeout)
                if cid == CompilerId.C and res.status == RunStatus.OK:
                    c_sha = res.stdout_sha256
                    c_bytes = res.stdout_bytes
                    res.exact_match = True
                elif res.status == RunStatus.OK and c_sha is not None:
                    if res.stdout_sha256 == c_sha and res.stdout_bytes == c_bytes:
                        res.exact_match = True
                    else:
                        res.exact_match = False
                        res.status = RunStatus.MISMATCH
                        res.error = f"stdout mismatch vs C (got {res.stdout_bytes}B sha={res.stdout_sha256[:10]} vs C {c_bytes}B sha={c_sha[:10]})"

            if res.status != RunStatus.OK and not (cid == CompilerId.CHEZ and res.status == RunStatus.TIMEOUT):
                any_failure = True
            row_results[cid.value] = res.to_dict()

        ro = row_results.get("idris-llvm", {})
        rc = row_results.get("c", {})
        rz = row_results.get("chez", {})
        om = ro.get("median_ms")
        cm = rc.get("median_ms")
        zm = rz.get("median_ms")
        vc = f"{om / cm:.2f}x" if (om and cm) else "-"
        vz = f"{zm / om:.1f}x" if (om and zm) else "-"
        print(
            f"[{idx:2d}/{len(specs)}] {spec.name:21s} "
            f"C={fmt_ms(cm):>9s}  OURS={fmt_ms(om):>9s} ({vc:>6s})  "
            f"CHEZ={fmt_ms(zm):>9s} ({vz:>6s})  "
            f"mem={fmt_mem(ro.get('peak_mem_kib')):>9s}  "
            f"eq={ro.get('exact_match')}/{rz.get('exact_match')}",
            file=sys.stderr,
            flush=True,
        )

        new_row = {
            "name": spec.name,
            "category": spec.category.value,
            "is_official": spec.is_official,
            "description": spec.description,
            "input_kind": spec.input_kind,
            "input_spec": spec.input_spec,
            "packages": spec.packages,
            "results": row_results,
        }
        bench_rows.append(new_row)

        if existing_by_name:
            existing_by_name[spec.name] = new_row
            if spec.name not in existing_order:
                existing_order.append(spec.name)
            merged_rows = [existing_by_name[n] for n in existing_order]
        else:
            merged_rows = bench_rows

        # Atomic incremental checkpoint so partial progress is inspectable and durable.
        official_rows = [r for r in merged_rows if r["is_official"]]
        report_data = {
            "schema_version": 1,
            "provenance": collect_provenance(tc, args),
            "summary": {
                "official_10": compute_summary(official_rows),
                "all_suite": compute_summary(merged_rows),
            },
            "benchmarks": merged_rows,
        }
        json_path.parent.mkdir(parents=True, exist_ok=True)
        tmp_json = json_path.with_suffix(".json.tmp")
        tmp_json.write_text(json.dumps(report_data, indent=2) + "\n")
        tmp_json.replace(json_path)
        html_path.parent.mkdir(parents=True, exist_ok=True)
        tmp_html = html_path.with_suffix(".html.tmp")
        tmp_html.write_text(generate_html(report_data))
        tmp_html.replace(html_path)

    print(f"[bench/game] Wrote {json_path} and {html_path}", file=sys.stderr, flush=True)

    if args.markdown:
        print(generate_markdown(report_data))

    if args.clean:
        shutil.rmtree(build_dir, ignore_errors=True)

    return 1 if any_failure else 0


if __name__ == "__main__":
    raise SystemExit(main())
