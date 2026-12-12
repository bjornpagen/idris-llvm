#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Time native Benchmarks Game programs and produce a self-contained report.

idris-llvm, C and Rust run by default. Stock Idris 2 on Chez is opt-in.
Each measurement records its own output digest, timings and host memory metric.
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
import shlex
import shutil
import signal
import statistics
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple


class CompilerId(str, enum.Enum):
    IDRIS_LLVM = "idris-llvm"
    C = "c"
    RUST = "rust"
    CHEZ = "chez"


LABELS = {"idris-llvm": "idris-llvm", "c": "C", "rust": "Rust", "chez": "Idris 2 (Chez)"}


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
    "spectral-norm": (BenchCategory.OFFICIAL, "Power-method eigenvalue of infinite matrix A (N=5500)"),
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
    description: str
    input_kind: str  # literal, generator or missing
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
    cpu_flags: List[str]
    target_triple: str
    link_flags: List[str]
    gmp_prefix: Path
    rustc: Optional[str]
    rust_flags: List[str]
    build_timeout: int

    @property
    def c_flags(self):
        # The driver supplies the target, ThinLTO mode and platform libraries.
        return ["-O3", *self.cpu_flags, "-ffp-contract=off"]


def run_process(cmd, *, timeout, input=None, capture_output=False, **kwargs):
    """Bound the entire compiler, linker or memory-measurement process group."""
    if input is not None:
        kwargs["stdin"] = subprocess.PIPE
    if capture_output:
        kwargs["stdout"] = kwargs["stderr"] = subprocess.PIPE
    with subprocess.Popen(cmd, start_new_session=True, **kwargs) as process:
        try:
            stdout, stderr = process.communicate(input, timeout=timeout)
        except BaseException:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            raise
        return subprocess.CompletedProcess(cmd, process.returncode, stdout, stderr)


def detect_toolchain(root: Path, args, compilers, specs) -> Toolchain:
    front_bin = root / "compiler/front/build/exec/idris-llvm-front"
    backend_bin = Path(args.compiler).resolve() if args.compiler else root / "compiler/uop/build/exec/idris-llvm"

    toolchain = Path(os.environ.get("IDRIS_LLVM_TOOLCHAIN") or root / ".toolchain").resolve()
    clang_bin = toolchain / "llvm/bin/clang"
    idris2_bin = toolchain / "idris2/bin/idris2"
    chez_bin = toolchain / "chez/bin/scheme"
    gmp_prefix = toolchain / "sysroot/usr"
    checkout_prefix = root / "build/idris2"
    idris_prefix = toolchain / "idris2"
    host_packages = f"{root}/build/idris2-host/idris2-0.8.0:{idris_prefix}/idris2-0.8.0"

    rustc = args.rustc or os.environ.get("RUSTC")
    linker = os.environ.get("RUST_LINKER") or os.environ.get("CC") or str(clang_bin)
    rust_flags = ["--edition=2024", "-Copt-level=3", "-Ctarget-cpu=native",
                  "-Clto=fat", "-Ccodegen-units=1", "-Cpanic=abort", "-Clinker=" + linker]
    if CompilerId.RUST in compilers:
        if not rustc:
            # The bootstrap resolves the host and verifies the pinned commit.
            p = run_process(["sh", "-c", 'root=$1; . "$root/tools/toolchain.sh" && project_rustc',
                             "_", str(root)], capture_output=True, text=True, timeout=30)
            if p.returncode or not p.stdout.strip():
                raise RuntimeError("Pinned rustc missing or wrong revision. Bootstrap Rust or pass --rustc.")
            rustc = p.stdout.strip()
        found = shutil.which(rustc)
        if not found:
            raise RuntimeError(f"Cannot find Rust compiler {rustc}. Set RUSTC or --rustc.")
        rustc = os.path.abspath(found)

    needs_c = CompilerId.C in compilers or any(s.input_kind == "generator" for s in specs)
    required = []
    if needs_c or (CompilerId.RUST in compilers and linker == str(clang_bin)):
        required.append(("clang", clang_bin))
    if any(s.name == "pidigits" for s in specs):
        if CompilerId.C in compilers:
            required.append(("GMP header", gmp_prefix / "include/gmp.h"))
        if CompilerId.C in compilers or CompilerId.RUST in compilers:
            required.append(("static GMP archive", gmp_prefix / "lib/libgmp.a"))
    if CompilerId.IDRIS_LLVM in compilers:
        required.append(("idris-llvm-front", front_bin))
    if needs_c or CompilerId.IDRIS_LLVM in compilers:
        required.append(("idris-llvm backend", backend_bin))
    if CompilerId.CHEZ in compilers:
        required.extend([("idris2", idris2_bin), ("chez scheme", chez_bin)])
    for label, path in required:
        if not path.is_file():
            raise RuntimeError(f"Missing required tool {label}: {path}")

    def query(option):
        result = run_process([str(backend_bin), option], capture_output=True, text=True, timeout=30)
        if result.returncode:
            raise RuntimeError(f"{backend_bin} {option} failed: {result.stderr.strip()}")
        return result.stdout.strip()

    cpu_flags = shlex.split(query("--print-cpu-flags")) if needs_c else []
    target_triple = query("--print-target-triple") if needs_c or CompilerId.IDRIS_LLVM in compilers else ""
    # The driver also prints its runtime archive dependency. Only pidigits
    # uses GMP among the C programs, and must use the matching pinned headers.
    link_flags = [f for f in shlex.split(query("--print-link-flags"))
                  if Path(f).name != "libgmp.a"] if needs_c else []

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
        cpu_flags=cpu_flags,
        target_triple=target_triple,
        link_flags=link_flags,
        gmp_prefix=gmp_prefix,
        rustc=rustc,
        rust_flags=rust_flags,
        build_timeout=args.build_timeout,
    )


def discover_benchmarks(root: Path, suite: str, selected: List[str]) -> List[BenchSpec]:
    # The manifest defines membership independently of installed sources and
    # executables. Missing inputs must stay visible in the final report.
    official = [name for name, (category, _) in BENCH_META.items() if category == BenchCategory.OFFICIAL]
    unofficial = sorted(BENCH_META.keys() - set(official))
    names = selected or {"official": official, "unofficial": unofficial, "all": official + unofficial}[suite]
    specs = []
    for name in names:
        if name not in BENCH_META:
            raise RuntimeError(f"Unknown benchmark: {name}")
        entry = root / "bench" / name
        if (entry / "input").is_file():
            kind = "literal"
            spec_str = (entry / "input").read_text().strip()
        elif (entry / "input-from").is_file():
            kind = "generator"
            spec_str = (entry / "input-from").read_text().strip()
        else:
            kind = "missing"
            spec_str = ""
        pkgs = (entry / "packages").read_text().split() if (entry / "packages").is_file() else []
        cat, desc = BENCH_META[name]
        specs.append(BenchSpec(name, cat, desc, kind, spec_str, pkgs))
    return specs


def clean_idris_env(extra: Dict[str, str]) -> Dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("IDRIS2_")}
    env.update(extra)
    return env


def stripped_size_kib(tc: Toolchain, exe: Path, scratch: Path) -> float:
    stripped = scratch / (exe.name + ".stripped")
    try:
        strip = tc.clang_bin.with_name("llvm-strip")
        p = run_process([str(strip), "-o", str(stripped), str(exe)], capture_output=True, timeout=15)
        if p.returncode == 0 and stripped.is_file():
            sz = stripped.stat().st_size / 1024.0
            stripped.unlink(missing_ok=True)
            return sz
    except (OSError, subprocess.TimeoutExpired):
        pass
    return exe.stat().st_size / 1024.0


def build_native(tc: Toolchain, name: str, wdir: Path, cid: CompilerId) -> Tuple[Optional[Path], CompilerResult]:
    directory = wdir / cid.value
    directory.mkdir(parents=True, exist_ok=True)
    exe = directory / "prog"
    source = tc.root / "bench" / name
    if cid == CompilerId.RUST:
        src = source / "main.rs"
        cmd = [tc.rustc, *tc.rust_flags, str(src), "-o", str(exe)]
        if name == "pidigits":
            cmd.extend(["-L", f"native={tc.gmp_prefix}/lib"])
    else:
        src = source / "main.c"
        cmd = [str(tc.clang_bin), *tc.c_flags, str(src), "-o", str(exe), *tc.link_flags]
        if name == "pidigits":
            cmd.extend(["-I", str(tc.gmp_prefix / "include"), str(tc.gmp_prefix / "lib/libgmp.a")])
    if not src.is_file():
        return None, CompilerResult(cid, RunStatus.SKIPPED, f"Missing {src.name}")
    t0 = time.perf_counter()
    p = run_process(cmd, capture_output=True, text=True, timeout=tc.build_timeout)
    ms = (time.perf_counter() - t0) * 1000.0
    if p.returncode != 0 or not exe.is_file():
        err = (p.stderr or p.stdout or "Missing executable").strip().splitlines()[:6]
        return None, CompilerResult(cid, RunStatus.BUILD_FAIL, " | ".join(err), compile_ms=ms)
    sz = stripped_size_kib(tc, exe, directory)
    return exe, CompilerResult(cid, RunStatus.OK, compile_ms=ms, binary_kib=sz)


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
    p1 = run_process(
        [str(tc.front_bin), "Main.idr", *pkg_flags, "--prefix", str(tc.checkout_prefix), "-o", str(uir)],
        cwd=o_dir,
        env=env,
        capture_output=True,
        text=True,
        timeout=tc.build_timeout,
    )
    if p1.returncode != 0:
        ms = (time.perf_counter() - t0) * 1000.0
        err = (p1.stderr or p1.stdout).strip().splitlines()[:3]
        return None, CompilerResult(CompilerId.IDRIS_LLVM, RunStatus.BUILD_FAIL, "FRONT: " + " | ".join(err), compile_ms=ms)

    p2 = run_process(
        [str(tc.backend_bin), str(uir), "-o", str(exe)],
        capture_output=True,
        text=True,
        timeout=tc.build_timeout,
    )
    ms = (time.perf_counter() - t0) * 1000.0
    uir.unlink(missing_ok=True)
    if p2.returncode != 0 or not exe.is_file():
        err = (p2.stderr or p2.stdout).strip().splitlines()[:3]
        return None, CompilerResult(CompilerId.IDRIS_LLVM, RunStatus.BUILD_FAIL, "BACKEND: " + " | ".join(err), compile_ms=ms)

    sz = stripped_size_kib(tc, exe, o_dir)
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
    p = run_process(
        [str(tc.idris2_bin), "--no-banner", "--no-color", *pkg_flags, "--cg", "chez", "-o", "prog", "Main.idr"],
        cwd=z_dir,
        env=env,
        capture_output=True,
        text=True,
        timeout=tc.build_timeout,
    )
    ms = (time.perf_counter() - t0) * 1000.0
    exe = z_dir / "build/exec/prog"
    if p.returncode != 0 or not exe.is_file():
        err = (p.stderr or p.stdout).strip().splitlines()[:3]
        return None, CompilerResult(CompilerId.CHEZ, RunStatus.BUILD_FAIL, " | ".join(err), compile_ms=ms)

    so_file = z_dir / "build/exec/prog_app/prog.so"
    sz = (so_file.stat().st_size / 1024.0) if so_file.is_file() else (exe.stat().st_size / 1024.0)
    return exe, CompilerResult(CompilerId.CHEZ, RunStatus.OK, compile_ms=ms, binary_kib=sz)


def prebuilt_path(base: Path, name: str, cid: CompilerId) -> Path:
    folder = {CompilerId.IDRIS_LLVM: "ours", CompilerId.CHEZ: "chez/build/exec"}.get(cid, cid.value)
    exe = base / name / folder / "prog"
    if not exe.is_file() or not os.access(exe, os.X_OK):
        raise RuntimeError(f"Missing executable {exe}")
    return exe


def prepare_input(root: Path, tc: Optional[Toolchain], spec: BenchSpec, build_dir: Path,
                  c_bins: Dict[str, Path], args) -> Path:
    inputs_dir = build_dir / "_inputs"
    inputs_dir.mkdir(parents=True, exist_ok=True)
    if spec.input_kind == "missing":
        raise RuntimeError(f"{spec.name} has no input or input-from file")
    if spec.input_kind == "literal":
        return root / "bench" / spec.name / "input"
    parts = spec.input_spec.split()
    if len(parts) != 2:
        raise RuntimeError(f"Invalid {spec.name}/input-from, expected generator and argument")
    gen_name, gen_arg = parts
    cached = inputs_dir / f"{gen_name}_{gen_arg}.bin"
    if cached.is_file():
        return cached
    gen_exe = c_bins.get(gen_name)
    if gen_exe is None and args.prebuilt_dir:
        gen_exe = prebuilt_path(args.prebuilt_dir, gen_name, CompilerId.C)
    if gen_exe is None:
        assert tc is not None
        gen_wdir = build_dir / "_gen" / gen_name
        gen_exe, res = build_native(tc, gen_name, gen_wdir, CompilerId.C)
        if gen_exe is None:
            raise RuntimeError(f"Generator {gen_name} failed to build: {res.error}")
        c_bins[gen_name] = gen_exe
    pending = cached.with_suffix(".partial")
    with open(pending, "wb") as out_f:
        p = run_process([str(gen_exe)], input=(gen_arg + "\n").encode(), stdout=out_f,
                        stderr=subprocess.PIPE, timeout=args.timeout)
    if p.returncode != 0 or not pending.stat().st_size:
        raise RuntimeError(f"Generator {gen_name} {gen_arg} failed or produced no input, rc={p.returncode}")
    pending.replace(cached)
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


def run_verify_and_memory(host_sh: Path, exe: Path, inp: Path, scratch: Path, timeout_s: int) -> Tuple[RunStatus, str, Optional[float], Optional[int], Optional[str], Optional[int]]:
    mem_file = scratch / "peak_mem.txt"
    out_file = scratch / "verify_stdout.bin"
    err_file = scratch / "verify_stderr.txt"
    mem_file.unlink(missing_ok=True)
    out_file.unlink(missing_ok=True)
    err_file.unlink(missing_ok=True)

    # The host reports physical footprint on macOS and maximum RSS on Linux.
    cmd = [
        "sh",
        "-c",
        '. "$1" && peak_memory "$2" "$3"',
        "_",
        str(host_sh),
        str(mem_file),
        str(exe),
    ]
    try:
        with open(inp, "rb") as inf, open(out_file, "wb") as outf, open(err_file, "wb") as errf:
            t0 = time.perf_counter_ns()
            p = run_process(cmd, stdin=inf, stdout=outf, stderr=errf, timeout=timeout_s)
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
            p = run_process([str(exe)], stdin=inf, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=timeout_s)
            elapsed_ms = (time.perf_counter_ns() - t0) / 1e6
    except subprocess.TimeoutExpired:
        return RunStatus.TIMEOUT, f"timed out after {timeout_s}s", None
    if p.returncode != 0:
        err_txt = p.stderr.decode(errors="replace").strip().splitlines()[:2]
        return RunStatus.RUN_FAIL, f"rc={p.returncode}: {' | '.join(err_txt)}", None
    return RunStatus.OK, "", elapsed_ms


def measure_compiler(
    host_sh: Path,
    exe: Path,
    res: CompilerResult,
    inp: Path,
    scratch: Path,
    runs: int,
    warmups: int,
    slow_threshold_s: float,
    timeout_s: int,
    reference: Optional[CompilerResult],
) -> CompilerResult:
    # A single output and memory pass warms caches before direct timing.
    status, err, verify_ms, peak_kib, sha, nbytes = run_verify_and_memory(host_sh, exe, inp, scratch, timeout_s)
    if status != RunStatus.OK:
        res.status = status
        res.error = err
        return res

    res.peak_mem_kib = peak_kib
    res.stdout_sha256 = sha
    res.stdout_bytes = nbytes
    assert verify_ms is not None and sha is not None
    if reference is not None:
        res.exact_match = sha == reference.stdout_sha256 and nbytes == reference.stdout_bytes
        if not res.exact_match:
            res.status = RunStatus.MISMATCH
            res.error = (f"stdout mismatch vs C (got {nbytes}B sha={sha} "
                         f"vs C {reference.stdout_bytes}B sha={reference.stdout_sha256})")
            return res

    # Only direct runs with the same stdout sink contribute to the median.
    verify_s = verify_ms / 1000.0
    if verify_s < slow_threshold_s:
        extra_warmups = max(0, warmups - 1)
        target_runs = runs
    else:
        extra_warmups = 0
        target_runs = 1 if verify_s >= 10.0 else min(runs, 2)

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


def collect_provenance(tc: Optional[Toolchain], args: argparse.Namespace, compilers, specs) -> dict:
    def first_line(cmd: List[str]) -> str:
        try:
            out = subprocess.check_output(cmd, stderr=subprocess.STDOUT, text=True, timeout=10)
            return out.strip().splitlines()[0] if out.strip() else "unknown"
        except Exception:
            return "unknown"

    cpu = platform.machine()
    if platform.system() == "Darwin":
        cpu = first_line(["sysctl", "-n", "machdep.cpu.brand_string"])
    elif Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu = line.split(":", 1)[1].strip()
                break
        else:
            model = Path("/proc/device-tree/model")
            if model.is_file():
                cpu = model.read_bytes().rstrip(b"\x00").decode(errors="replace")

    prov = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "compilers": [c.value for c in compilers],
        "memory_metric": "peak physical footprint" if platform.system() == "Darwin" else "peak RSS",
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
        "cpu": cpu,
        "ncpu": os.cpu_count() or 1,
        "runs": args.runs,
        "warmups": args.warmups,
        "slow_threshold_s": args.slow_threshold,
        "timeout_s": args.timeout,
    }
    if hasattr(os, "sched_getaffinity"):
        prov["cpu_affinity"] = sorted(os.sched_getaffinity(0))
    if CompilerId.CHEZ in compilers:
        prov["chez_timeout_s"] = args.chez_timeout or args.timeout
    if tc is None:
        prov.update(prebuilt_dir=str(args.prebuilt_dir), git_revision="prebuilt")
        return prov
    try:
        git = ["git", "-C", str(tc.root)]
        commit = subprocess.check_output([*git, "rev-parse", "--short", "HEAD"], text=True, timeout=10, stderr=subprocess.DEVNULL).strip()
        sources = ["bench/game.py", *(f"bench/{s.name}" for s in specs)]
        dirty = bool(subprocess.check_output([*git, "status", "--porcelain", "--", *sources], text=True, timeout=10).strip())
        rev = f"{commit}{'-dirty' if dirty else ''}"
    except (OSError, subprocess.SubprocessError):
        rev = "unknown"
    prov.update(git_revision=rev, build_timeout_s=args.build_timeout, jobs=args.jobs)
    if tc.target_triple:
        prov["target_triple"] = tc.target_triple
        prov["backend_path"] = str(tc.backend_bin)
    if CompilerId.IDRIS_LLVM in compilers:
        prov["frontend_path"] = str(tc.front_bin)
    if CompilerId.C in compilers or tc.cpu_flags:
        prov["clang_version"] = first_line([str(tc.clang_bin), "--version"])
        prov["cpu_flags"] = shlex.join(tc.cpu_flags)
        prov["link_flags"] = shlex.join(tc.link_flags)
        prov["c_flags"] = shlex.join([*tc.c_flags, *tc.link_flags])
    if any(s.name == "pidigits" for s in specs):
        prov["pidigits_lib_dir"] = str(tc.gmp_prefix / "lib")
        prov["pidigits_include_dir"] = str(tc.gmp_prefix / "include")
    if CompilerId.RUST in compilers:
        prov["rustc_version"] = first_line([tc.rustc, "--version"])
        prov["rustc_path"] = tc.rustc
        prov["rust_flags"] = shlex.join(tc.rust_flags)
    if CompilerId.CHEZ in compilers:
        prov["idris2_version"] = first_line([str(tc.idris2_bin), "--version"])
        prov["chez_version"] = first_line([str(tc.chez_bin), "--version"])
    return prov


def compiler_ids(rows):
    return [cid for cid in LABELS if any(cid in row["results"] for row in rows)]


def previous_measurements(path: Path, provenance: dict) -> Dict[str, dict]:
    # A report has one set of host and compiler labels. A subset rerun may
    # add generator or GMP metadata, but cannot relabel earlier measurements.
    old = json.loads(path.read_text())
    before = old["provenance"]
    changing = {"timestamp_utc", "suite", "jobs", "build_timeout_s", "timeout_s", "chez_timeout_s"}
    different = [key for key in (before.keys() & provenance.keys()) - changing
                 if before[key] != provenance[key]]
    if old.get("schema_version") != 2 or different or ("prebuilt_dir" in before) != ("prebuilt_dir" in provenance):
        reason = ", ".join(sorted(different)) or "schema or build mode"
        raise ValueError(f"Cannot merge different {reason}. Choose a separate --json output.")
    for key in before.keys() - provenance.keys() - changing:
        provenance[key] = before[key]
    rows = {}
    for row in old["benchmarks"]:
        row.setdefault("timestamp_utc", before["timestamp_utc"])
        rows[row["name"]] = row
    return rows


def metric(row, cid, key="median_ms"):
    result = row["results"].get(cid, {})
    return result.get(key) if result.get("status") == "ok" else None


def relative(row, cid, key="median_ms"):
    # Every displayed ratio uses the same numerator and only successful pairs.
    if "c" in row["results"] and metric(row, "c") is None:
        return None
    ours, other = metric(row, "idris-llvm", key), metric(row, cid, key)
    return ours / other if ours and other else None


def compute_summary(rows: List[dict]) -> dict:
    result = {"total": len(rows)}
    ids = compiler_ids(rows)
    for cid in ids:
        suffix = cid.replace("-", "_")
        cells = [row["results"][cid] for row in rows if cid in row["results"]]
        result["passed_" + suffix] = sum(cell["status"] == "ok" for cell in cells)
        if cid != "c" and "c" in ids:
            result["exact_" + suffix] = sum(cell.get("exact_match") is True for cell in cells)
        if cid == "idris-llvm" or "idris-llvm" not in ids:
            continue
        for key, kind in (("median_ms", ""), ("peak_mem_kib", "mem_")):
            values = [value for row in rows if (value := relative(row, cid, key))]
            ratio = geomean(values)
            result[f"{kind}pairs_vs_{suffix}"] = len(values)
            result[f"geomean_{kind}vs_{suffix}"] = round(ratio, 5) if ratio else None
            if not kind:
                result[f"beat_or_match_{suffix}_count"] = sum(v <= 1 for v in values)
            if cid == "chez":
                label = "mem_reduction" if kind else "speedup"
                result[f"geomean_{label}_vs_chez"] = round(1 / ratio, 5) if ratio else None
    return result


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


def ratio_text(value):
    return f"{value:.3g}×" if value else "—"


def memory_label(prov):
    if "memory_metric" in prov:
        return prov["memory_metric"]
    return "peak physical footprint" if prov["os"].startswith("Darwin") else "peak RSS"


def report_groups(rows):
    yield "All selected", rows
    for label, official in (("Official", True), ("Unofficial", False)):
        group = [r for r in rows if r["is_official"] == official]
        if 0 < len(group) < len(rows):
            yield label, group


def report_notes(prov, ids):
    yield "System", f"{prov['os']} · {prov['cpu']} · {prov['ncpu']} logical CPUs"
    if prov.get("cpu_affinity"):
        yield "CPU affinity", ", ".join(map(str, prov["cpu_affinity"]))
    if prov.get("prebuilt_dir"):
        yield "Prebuilt programs", prov["prebuilt_dir"]
        yield "Binary size", "On-disk size of each supplied executable."
    elif prov.get("target_triple") and ("c" in ids or "idris-llvm" in ids):
        yield "Backend target", prov["target_triple"]
    if not prov.get("prebuilt_dir"):
        yield "Binary size", "Native executable after llvm-strip where available."
        if "chez" in ids:
            yield "Chez size", "Compiled program image where available."
    if "idris-llvm" in ids and prov.get("backend_path"):
        yield "Frontend", prov.get("frontend_path", "idris-llvm-front")
        yield "Backend", prov.get("backend_path", "unknown")
    if "c" in ids and prov.get("clang_version"):
        yield "C", prov.get("clang_version", "unknown")
        if prov.get("c_flags"):
            yield "C flags", prov["c_flags"]
        elif prov.get("link_flags"):
            yield "Driver link flags", prov["link_flags"]
        if prov.get("pidigits_include_dir"):
            yield "C pidigits", f"-I {prov['pidigits_include_dir']} {prov['pidigits_lib_dir']}/libgmp.a"
    if "rust" in ids and prov.get("rustc_version"):
        yield "Rust", prov.get("rustc_version", "unknown")
        yield "Rust flags", prov.get("rust_flags", "unknown")
        if prov.get("pidigits_lib_dir"):
            yield "Rust pidigits", "-L native=" + prov["pidigits_lib_dir"]
    if "chez" in ids and prov.get("chez_version"):
        yield "Stock Idris 2", prov.get("idris2_version", "unknown")
        yield "Chez Scheme", prov.get("chez_version", "unknown")
    yield "Memory", memory_label(prov) + " measured separately with tools/host.sh"
    yield "Timing", (f"Median of up to {prov['runs']} direct runs per program. "
                     f"The initial output capture warms caches. Runs at or above "
                     f"{prov['slow_threshold_s']} s use an adaptive sample count.")
    if "c" in ids and len(ids) > 1:
        yield "Output", "Stdout size and SHA-256 must agree with C for inclusion in paired results."


def status_label(cell):
    return cell.get("status", "—").replace("_", " ")


def matching_label(row, ids):
    if "c" not in ids or len(ids) < 2:
        return "—"
    cells = [row["results"].get(cid, {}) for cid in ids if cid != "c"]
    if any(c.get("exact_match") is False for c in cells):
        return "Mismatch"
    if metric(row, "c") is None:
        return "No C result"
    return f"{sum(c.get('exact_match') is True for c in cells)}/{len(cells)}"


def generate_markdown(data: dict) -> str:
    prov, rows = data["provenance"], data["benchmarks"]
    ids = compiler_ids(rows)
    others = [cid for cid in ids if cid != "idris-llvm" and "idris-llvm" in ids]
    lines = [f"# Benchmarks Game · {prov['timestamp_utc']} · {prov['git_revision']}", ""]
    for label, group in report_groups(rows):
        summary = compute_summary(group)
        lines.extend([f"## {label} · {len(group)} programs", ""])
        for cid in ids:
            suffix = cid.replace("-", "_")
            lines.append(f"- {LABELS[cid]} completed {summary.get('passed_' + suffix, 0)}/{len(group)}.")
        for cid in others:
            ratio = ratio_text(summary.get("geomean_vs_" + cid))
            memory = ratio_text(summary.get("geomean_mem_vs_" + cid))
            count = summary.get("pairs_vs_" + cid, 0)
            lines.append(f"- idris-llvm / {LABELS[cid]} across {count} timed pairs. "
                         f"Geometric mean time {ratio}, {memory_label(prov)} {memory}.")
        lines.append("")
    columns = ["Benchmark", "Group"] + [LABELS[c] + " (ms)" for c in ids]
    columns += ["idris-llvm / " + LABELS[c] for c in others]
    columns += [f"{LABELS[c]} {memory_label(prov)} (KiB)" for c in ids]
    columns += [f"{LABELS[c]} binary (KiB)" for c in ids]
    if "c" in ids and len(ids) > 1:
        columns.append("Matches C")
    lines.extend(["| " + " | ".join(columns) + " |", "| --- | --- |" + " ---: |" * (len(columns) - 2)])
    for row in rows:
        cells = [row["name"], "Official" if row["is_official"] else row["category"]]
        for cid in ids:
            ms = metric(row, cid)
            cells.append(f"{ms:.3f}" if ms is not None else status_label(row["results"].get(cid, {})))
        cells.extend(ratio_text(relative(row, c)) for c in others)
        for key in ("peak_mem_kib", "binary_kib"):
            for cid in ids:
                value = metric(row, cid, key)
                cells.append(f"{value:g}" if value is not None else "—")
        if "c" in ids and len(ids) > 1:
            cells.append(matching_label(row, ids))
        lines.append("| " + " | ".join(cells) + " |")
    lines.extend(["", "## Run details", ""])
    lines.extend(f"- {label} · {value}" for label, value in report_notes(prov, ids))
    return "\n".join(lines) + "\n"


def generate_html(data: dict) -> str:
    prov, rows = data["provenance"], data["benchmarks"]
    ids = compiler_ids(rows)
    others = [cid for cid in ids if cid != "idris-llvm" and "idris-llvm" in ids]
    esc = html.escape
    colors = {"idris-llvm": "#61ddc4", "c": "#9cbbff", "rust": "#f6ad77", "chez": "#d7aaff"}
    groups = list(report_groups(rows))
    metrics = {"median_ms": "", "peak_mem_kib": " memory", "binary_kib": " KiB"}
    if not prov.get("prebuilt_dir"):
        metrics["compile_ms"] = " build"

    def cards(group):
        summary = compute_summary(group)
        for cid in ids:
            suffix = cid.replace("-", "_")
            passed = summary.get("passed_" + suffix, 0)
            if cid in others:
                ratio = ratio_text(summary.get("geomean_vs_" + cid))
                pairs = summary.get("pairs_vs_" + cid, 0)
                detail = f"idris-llvm / {LABELS[cid]} · {pairs} pairs"
            else:
                ratio, detail = f"{passed}/{len(group)}", "completed programs"
            yield (f'<article style="--series:{colors[cid]}"><b>{LABELS[cid]}</b>'
                   f'<strong>{ratio}</strong><span>{detail}</span></article>')

    def chart(group):
        if not others:
            return
        yield '<h2>Relative runtime</h2><p>Log scale centered at 1×. A shorter idris-llvm runtime extends left.</p>'
        for cid in others:
            values = [(row["name"], v) for row in group if (v := relative(row, cid))]
            if not values:
                continue
            extent = max([1.0] + [abs(math.log2(v)) for _, v in values])
            yield f'<h3>idris-llvm / {LABELS[cid]}</h3>'
            for name, value in sorted(values, key=lambda pair: pair[1]):
                delta = math.log2(value) / extent * 49
                color = colors["idris-llvm" if value <= 1 else cid]
                yield (f'<div class="chart"><span>{esc(name)}</span><div class="axis">'
                       f'<i style="left:{min(50, 50 + delta):.2f}%;width:{abs(delta):.2f}%;'
                       f'background:{color}"></i></div><b>{ratio_text(value)}</b></div>')

    def headings():
        yield "Program", ""
        for key, unit in metrics.items():
            for cid in ids:
                yield LABELS[cid] + unit, key
        for cid in others:
            yield "idris-llvm / " + LABELS[cid], "relative"
        if "c" in ids and len(ids) > 1:
            yield "Matches C", ""

    def numeric_cell(value, text, color=None, title=""):
        style = f' style="color:{color}"' if color else ""
        return (f'<td data-value="{value if value is not None else ""}"{style} '
                f'title="{esc(title)}">{esc(text)}</td>')

    def body():
        for row in rows:
            group = "Official" if row["is_official"] else "Unofficial"
            yield (f'<tr data-group="{group}"><td><b>{esc(row["name"])}</b>'
                   f'<small>{esc(row["category"])} · {esc(row["input_spec"])}</small>'
                   f'<small>{esc(row["description"])}</small></td>')
            for key in metrics:
                for cid in ids:
                    result = row["results"].get(cid, {})
                    value = metric(row, cid, key)
                    if value is None:
                        text = status_label(result) if key == "median_ms" and result.get("status") != "ok" else "—"
                    elif key == "peak_mem_kib":
                        text = fmt_mem(value)
                    elif key == "binary_kib":
                        text = f"{value:.1f}"
                    else:
                        text = fmt_ms(value)
                    title = result.get("error") or "Runs (ms) " + str(result.get("runs_ms", []))
                    yield numeric_cell(value, text, colors[cid] if key == "median_ms" else None, title)
            for cid in others:
                ratio = relative(row, cid)
                yield numeric_cell(ratio, ratio_text(ratio))
            if "c" in ids and len(ids) > 1:
                yield f'<td>{matching_label(row, ids)}</td>'
            yield "</tr>"

    tabs = "".join(f'<button data-group="{label}">{label} ({len(group)})</button>' for label, group in groups)
    groups_html = "".join(f'<section class="cards" data-panel="{label}">{"".join(cards(group))}</section>'
                          for label, group in groups)
    plots = "".join(f'<section data-panel="{label}">{"".join(chart(group))}</section>' for label, group in groups)
    headers = "".join(f'<th data-metric="{key}"><button>{title}</button></th>' for title, key in headings())
    notes = "".join(f'<dt>{label}</dt><dd>{esc(value)}</dd>' for label, value in report_notes(prov, ids))
    memory = esc(memory_label(prov))
    compile_option = '<option value="compile_ms">Build time</option>' if "compile_ms" in metrics else ""
    ratio_note = ("<p>Ratios show idris-llvm time divided by the other compiler’s time. "
                  "Geometric means include completed pairs only.</p>") if others else ""
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Benchmarks Game · {esc(prov["timestamp_utc"])}</title>
<style>
:root {{color-scheme:dark; --sub:#a6b6c9; --line:#28384a; --panel:#111d2b; --mint:#61ddc4}}
* {{box-sizing:border-box}}
body {{font:15px/1.5 system-ui,sans-serif;margin:0;color:#eff6ff;background:#0a121c}}
main {{max-width:1420px;padding:44px 4vw;margin:auto}}
h1 {{font-size:clamp(32px,4vw,54px);letter-spacing:-.045em;margin:0}}
h2 {{font-size:23px;margin:36px 0 6px}} h3 {{margin:28px 0 8px}}
p,dd,small,.cards span {{color:var(--sub)}}
header {{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:end;border-bottom:1px solid var(--line);margin-bottom:24px}}
header div:first-child>span {{text-transform:uppercase;letter-spacing:.16em;color:var(--mint);font-size:12px}}
nav,.controls {{display:flex;align-items:center;gap:8px;flex-wrap:wrap}}
button,input,select {{background:var(--panel);color:inherit;border:1px solid var(--line);font:inherit;border-radius:8px;padding:8px 14px}}
button {{cursor:pointer}} button:hover,button[aria-pressed=true] {{color:var(--mint);border-color:currentColor}}
.cards {{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:14px;margin:20px 0}}
article,.table {{background:var(--panel);border:1px solid var(--line);border-radius:12px}}
article {{padding:18px 22px}} article b {{color:var(--series)}} article strong {{display:block;font:600 33px/1.5 ui-monospace,monospace}}
.controls {{justify-content:space-between;margin:20px 0 12px}}
.table {{overflow-x:auto}}
table {{border-collapse:collapse;min-width:100%;font:14px/1.4 ui-monospace,monospace;text-align:right;white-space:nowrap}}
th,td {{padding:12px 14px;border-bottom:1px solid var(--line)}}
th,td:first-child {{font:14px/1.5 system-ui,sans-serif}}
th button {{padding:0;border:0;font-weight:600;color:#cedbea}}
tr:hover {{background:#17293c}}
th:first-child,td:first-child {{text-align:left;white-space:normal;min-width:210px}}
small {{display:block;max-width:300px}}
.chart {{display:grid;grid-template-columns:minmax(130px,18%) 1fr 70px;align-items:center;font:13px/1.9 ui-monospace,monospace}}
.chart b {{text-align:right}}
.axis {{height:15px;background:linear-gradient(90deg,transparent 49.92%,var(--sub) 50%,transparent 50.08%);position:relative}}
.axis i {{display:block;position:absolute;top:3px;height:9px;border-radius:3px;min-width:1px}}
dl {{display:grid;grid-template-columns:140px 1fr;gap:12px;font-size:14px}}
dt {{font-weight:600}} dd {{margin:0;overflow-wrap:anywhere}}
[hidden] {{display:none!important}}
@media (max-width:640px) {{main {{padding:22px 4vw}} dl {{display:block}} dd {{margin-bottom:14px}}}}
</style></head>
<body><main>
<header><div><span>idris-llvm</span><h1>Benchmarks Game</h1><p>{esc(prov["cpu"])} · {esc(prov["os"])}</p></div>
<p>{esc(prov["timestamp_utc"])} · {esc(prov["git_revision"])}</p></header>
<nav>{tabs}</nav>{groups_html}
{ratio_note}
<div class="controls"><label>View <select id="metric"><option value="median_ms">Median runtime</option>
<option value="peak_mem_kib">{memory[0].upper() + memory[1:]}</option><option value="binary_kib">Binary size</option>
{compile_option}</select></label><input id="search" type="search" placeholder="Find a program" aria-label="Find a program"></div>
<div class="table"><table><thead><tr>{headers}</tr></thead><tbody>{"".join(body())}</tbody></table></div>
{plots}
<h2>Run details</h2><dl>{notes}</dl>
</main><script>
const table = document.querySelector("table"), body = table.tBodies[0];
const headers = [...table.tHead.rows[0].cells], rows = [...body.rows];
const metric = document.querySelector("#metric"), search = document.querySelector("#search");
let group = "All selected", sorted = -1, direction = 1;
function display() {{
  document.querySelectorAll("nav button").forEach(b => b.setAttribute("aria-pressed", b.dataset.group === group));
  document.querySelectorAll("[data-panel]").forEach(p => p.hidden = p.dataset.panel !== group);
  const query = search.value.trim().toLowerCase();
  rows.forEach(r => r.hidden = (group !== "All selected" && r.dataset.group !== group) ||
    !r.cells[0].textContent.toLowerCase().includes(query));
  headers.forEach((th, i) => {{
    const key = th.dataset.metric;
    th.hidden = !!key && key !== metric.value && !(key === "relative" && metric.value === "median_ms");
    rows.forEach(r => r.cells[i].hidden = th.hidden);
  }});
}}
headers.forEach((th,i) => th.onclick = () => {{
  direction = sorted === i ? -direction : 1;
  sorted = i;
  rows.sort((a,b) => {{
    const x=a.cells[i], y=b.cells[i];
    if (!th.dataset.metric) return direction*x.textContent.localeCompare(y.textContent);
    if (!x.dataset.value || !y.dataset.value) return Number(!x.dataset.value)-Number(!y.dataset.value);
    return direction * (Number(x.dataset.value)-Number(y.dataset.value));
  }});
  body.append(...rows);
}});
document.querySelectorAll("nav button").forEach(b => b.onclick = () => {{ group = b.dataset.group; display(); }});
metric.onchange = search.oninput = display;
display();
</script></body></html>
"""


def main() -> int:
    parser = argparse.ArgumentParser(description="idris-llvm Benchmarks Game runner and HTML report generator")
    parser.add_argument("benchmarks", nargs="*", help="Specific benchmark names to run (default: all in --suite)")
    parser.add_argument("--suite", choices=["official", "unofficial", "all"], default="all", help="Benchmark subset (default: all)")
    parser.add_argument("--compilers", default="idris-llvm,c,rust", help="Comma-separated compilers (idris-llvm,c,rust by default, chez optional)")
    parser.add_argument("--compiler", default=None, help="Path to idris-llvm backend binary")
    parser.add_argument("--prebuilt-dir", type=Path, help="Run NAME/{ours,c,rust}/prog from this directory without a compiler")
    parser.add_argument("--rustc", help="Rust compiler (default: RUSTC or the project pin). RUST_LINKER or CC overrides the pinned clang linker.")
    parser.add_argument("--build-timeout", type=int, default=300, help="Timeout in seconds per compiler invocation")
    parser.add_argument("--jobs", type=int, default=1, help="Parallel compiler invocations. Measurements always run sequentially.")
    parser.add_argument("--runs", type=int, default=3, help="Timed runs for fast benchmarks (default: 3)")
    parser.add_argument("--warmups", type=int, default=1, help="Warmup runs for fast benchmarks (default: 1)")
    parser.add_argument("--slow-threshold", type=float, default=5.0, help="Seconds above which warmups/runs adapt (default: 5.0)")
    parser.add_argument("--timeout", type=int, default=600, help="Per-run timeout in seconds for native compilers (default: 600)")
    parser.add_argument("--chez-timeout", type=int, default=300, help="Per-run timeout in seconds for Chez Scheme (default: 300; 0 = use --timeout)")
    parser.add_argument("--build-dir", default="/tmp/bench_game_build", help="Temporary build directory")
    parser.add_argument("--json", dest="json_path", default=None, help="Output JSON path (default: bench/results.json)")
    parser.add_argument("--html", dest="html_path", default=None, help="Output HTML path (default: bench/report.html)")
    parser.add_argument("--from-json", default=None, help="Regenerate HTML and Markdown from existing results.json")
    parser.add_argument("--update-json", action="store_true", help="Update selected programs in --json using the same host, compilers and timing settings")
    parser.add_argument("--clean", action="store_true", help="Delete this run's temporary directory after reporting")
    parser.add_argument("--markdown", action="store_true", help="Print Markdown table to stdout")
    args = parser.parse_args()

    root = Path(__file__).resolve().parent.parent
    json_path = Path(args.json_path) if args.json_path else (root / "bench/results.json")
    html_path = Path(args.html_path) if args.html_path else (root / "bench/report.html")

    if args.from_json:
        data = json.loads(Path(args.from_json).read_text())
        html_path.parent.mkdir(parents=True, exist_ok=True)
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
        try:
            cid = CompilerId(tok)
        except ValueError:
            parser.error(f"Unsupported compiler: {tok}")
        if cid not in compilers:
            compilers.append(cid)
    if not compilers:
        parser.error("--compilers must name at least one compiler")
    if min(args.jobs, args.timeout, args.build_timeout, args.runs) < 1 or args.warmups < 0 or args.chez_timeout < 0:
        parser.error("Require positive jobs, runs and timeouts, and nonnegative warmups and Chez timeout")
    if not math.isfinite(args.slow_threshold) or args.slow_threshold <= 0:
        parser.error("Require a finite positive slow threshold")

    try:
        specs = discover_benchmarks(root, args.suite, list(dict.fromkeys(args.benchmarks)))
        if not specs:
            parser.error("No matching benchmarks")
        host_sh = root / "tools/host.sh"
        if not host_sh.is_file():
            parser.error(f"Missing memory measurement helper {host_sh}")
        if args.prebuilt_dir:
            args.prebuilt_dir = args.prebuilt_dir.resolve()
            if not args.prebuilt_dir.is_dir():
                parser.error(f"Missing prebuilt directory {args.prebuilt_dir}")
            tc = None
        else:
            tc = detect_toolchain(root, args, compilers, specs)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        parser.error(str(exc))
    provenance = collect_provenance(tc, args, compilers, specs)
    try:
        by_name = previous_measurements(json_path, provenance) if args.update_json and json_path.is_file() else {}
    except (OSError, ValueError, KeyError) as exc:
        parser.error(str(exc))
    scratch = Path(args.build_dir).resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    build_dir = Path(tempfile.mkdtemp(prefix="game-", dir=scratch))

    print(f"[bench/game] {len(specs)} benchmarks | compilers={provenance['compilers']} | build={build_dir}", file=sys.stderr, flush=True)

    # Each invocation owns a fresh directory, including generated inputs.
    built_exes: Dict[Tuple[str, CompilerId], Optional[Path]] = {}
    build_results: Dict[Tuple[str, CompilerId], CompilerResult] = {}

    def build_task(spec: BenchSpec, cid: CompilerId):
        wdir = build_dir / spec.name
        if tc is None:
            try:
                exe = prebuilt_path(args.prebuilt_dir, spec.name, cid)
                result = CompilerResult(cid, RunStatus.OK, binary_kib=exe.stat().st_size / 1024)
                return spec.name, cid, exe, result
            except (RuntimeError, OSError) as exc:
                return spec.name, cid, None, CompilerResult(cid, RunStatus.SKIPPED, str(exc))
        start = time.perf_counter()
        try:
            if cid in (CompilerId.C, CompilerId.RUST):
                return spec.name, cid, *build_native(tc, spec.name, wdir, cid)
            builder = build_idris_llvm if cid == CompilerId.IDRIS_LLVM else build_chez
            return spec.name, cid, *builder(tc, spec, wdir)
        except subprocess.TimeoutExpired as exc:
            ms = (time.perf_counter() - start) * 1000
            return spec.name, cid, None, CompilerResult(cid, RunStatus.TIMEOUT, f"build timed out after {exc.timeout}s", compile_ms=ms)
        except OSError as exc:
            ms = (time.perf_counter() - start) * 1000
            return spec.name, cid, None, CompilerResult(cid, RunStatus.BUILD_FAIL, str(exc), compile_ms=ms)

    t_build = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(build_task, s, c) for s in specs for c in compilers]
        for fut in concurrent.futures.as_completed(futs):
            bname, cid, exe, res = fut.result()
            built_exes[(bname, cid)] = exe
            build_results[(bname, cid)] = res
            if res.status != RunStatus.OK:
                print(f"  {res.status.value} [{bname} / {cid.value}]: {res.error}", file=sys.stderr, flush=True)
    if tc is not None:
        print(f"[bench/game] Build phase complete in {time.perf_counter() - t_build:.1f}s", file=sys.stderr, flush=True)

    c_bins = {s.name: built_exes[(s.name, CompilerId.C)] for s in specs if built_exes.get((s.name, CompilerId.C))}

    # Only one benchmark process runs at a time.
    chez_timeout_s = args.chez_timeout if args.chez_timeout > 0 else args.timeout

    for idx, spec in enumerate(specs, 1):
        try:
            inp = prepare_input(root, tc, spec, build_dir, c_bins, args)
        except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
            inp = None
            input_error = str(exc)
            print(f"  INPUT FAIL [{spec.name}]: {exc}", file=sys.stderr, flush=True)
        row_results: Dict[str, dict] = {}
        reference = None

        # Always run C first (if enabled) so we have the reference stdout SHA-256.
        order = sorted(compilers, key=lambda c: c != CompilerId.C)
        for cid in order:
            res = build_results[(spec.name, cid)]
            exe = built_exes[(spec.name, cid)]
            if inp is None and res.status == RunStatus.OK:
                res.status, res.error = RunStatus.SKIPPED, input_error
            elif res.status == RunStatus.OK and exe is not None:
                scratch = build_dir / spec.name / f"_run_{cid.value}"
                scratch.mkdir(parents=True, exist_ok=True)
                run_timeout = chez_timeout_s if cid == CompilerId.CHEZ else args.timeout
                try:
                    res = measure_compiler(host_sh, exe, res, inp, scratch, args.runs, args.warmups,
                                           args.slow_threshold, run_timeout, reference)
                except OSError as exc:
                    res.status, res.error = RunStatus.RUN_FAIL, str(exc)
                if cid == CompilerId.C and res.status == RunStatus.OK:
                    reference = res

                if res.status != RunStatus.OK:
                    print(f"  {res.status.value} [{spec.name} / {cid.value}]: {res.error}", file=sys.stderr, flush=True)
            row_results[cid.value] = res.to_dict()

        progress = []
        for cid in compilers:
            result = row_results[cid.value]
            value = fmt_ms(result["median_ms"]) if result["status"] == "ok" else result["status"]
            progress.append(f"{cid.value}={value}")
        print(f"[{idx:2d}/{len(specs)}] {spec.name:21s} " + "  ".join(progress), file=sys.stderr, flush=True)

        by_name[spec.name] = {
            "name": spec.name,
            "timestamp_utc": provenance["timestamp_utc"],
            "category": spec.category.value,
            "is_official": spec.category == BenchCategory.OFFICIAL,
            "description": spec.description,
            "input_kind": spec.input_kind,
            "input_spec": spec.input_spec,
            "packages": spec.packages,
            "results": row_results,
        }
        merged_rows = list(by_name.values())

        # Atomic incremental checkpoint so partial progress is inspectable and durable.
        official_rows = [r for r in merged_rows if r["is_official"]]
        provenance["suite"] = ("unofficial" if not official_rows else
                               "official" if len(official_rows) == len(merged_rows) else "all")
        report_data = {
            "schema_version": 2,
            "provenance": provenance,
            "summary": {
                "official_10": compute_summary(official_rows),
                "unofficial": compute_summary([r for r in merged_rows if not r["is_official"]]),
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

    return int(any(c["status"] != "ok" for row in merged_rows for c in row["results"].values()))


if __name__ == "__main__":
    raise SystemExit(main())
