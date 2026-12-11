#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""End-to-end live Apple Silicon Metal benchmark scoreboard:
pure-Idris `UOp.Emit.Metal.*` (MSL 3.2 + Metal 4 CoopTensor) vs `tinygrad`
(`@TinyJit` and eager) vs Apple `MetalPerformanceShaders` (`MPSMatrix*`).

Builds `bench/ml/DumpMetalBench.idr` and `bench/ml/metal_bench_idris.mm`
strictly under `/tmp/uop_mlbench` (never touching `compiler/uop/build/` or
leaving binaries/`__pycache__` in `bench/ml/`).
"""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import io
import json
import math
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable

JSON_MARKER = "__SCOREBOARD_TG_JSON__:"
ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")
METAL_LINE_RE = re.compile(
    r"^\*\*\*\s+METAL\s+\d+\s+(\S+)\s+.*?\btm\s+([0-9.]+)\s*(us|ms|s)\b"
)

WorkloadBuilder = Callable[
    [Any, Any], tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]
]


@dataclasses.dataclass(frozen=True)
class Workload:
    key: str
    kernel: str
    shape: str
    dtype: str
    unit: str  # "TFLOP/s" | "GB/s"
    flops: float
    bytes_alg: float
    build: WorkloadBuilder


def _check_finite(vals: list[float], tag: str) -> None:
    if not vals:
        raise AssertionError(f"{tag}: empty output")
    for v in vals:
        if not math.isfinite(v):
            raise AssertionError(f"{tag}: non-finite value {v!r}")


def _assert_shape_dtype(t: Any, shape: tuple[int, ...], dtype: Any, tag: str) -> None:
    if tuple(t.shape) != shape:
        raise AssertionError(f"{tag}: shape {t.shape} != {shape}")
    if t.dtype != dtype:
        raise AssertionError(f"{tag}: dtype {t.dtype} != {dtype}")


def _mk_gemm(m: int, n: int, k: int, in_f16: bool, out_f16: bool, bias_relu: bool = False) -> Workload:
    in_b = 2 if in_f16 else 4
    out_b = 2 if out_f16 else 4
    if bias_relu:
        key = f"gemm_bias_relu_f32_{m}"
        kernel = "Fused GEMM+Bias+ReLU"
        dtype_s = "F32"
        flops = 2.0 * m * n * k + 2.0 * m * n
        bytes_alg = (m * k + k * n + m * n + n) * 4.0
    elif in_f16 and out_f16:
        key = f"gemm_f16_{m}"
        kernel = "GEMM F16"
        dtype_s = "F16"
        flops = 2.0 * m * n * k
        bytes_alg = (m * k + k * n + m * n) * 2.0
    elif in_f16 and not out_f16:
        key = f"gemm_f16_f32_{m}"
        kernel = "GEMM F16->F32"
        dtype_s = "F16->F32"
        flops = 2.0 * m * n * k
        bytes_alg = (m * k + k * n) * in_b + (m * n) * out_b
    else:
        key = f"gemm_f32_{m}"
        kernel = "GEMM F32"
        dtype_s = "F32"
        flops = 2.0 * m * n * k
        bytes_alg = (m * k + k * n + m * n) * 4.0

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        # Scaled normal inputs so dot products stay O(1) across K=1024..4096.
        scale = 1.0 / math.sqrt(float(k))
        a = Tensor.randn(m, k) * scale
        b = Tensor.randn(k, n) * scale
        if in_f16:
            a = a.cast(dtypes.float16)
            b = b.cast(dtypes.float16)
        a, b = a.realize(), b.realize()
        out_dt = dtypes.float16 if out_f16 else dtypes.float32

        if bias_relu:
            bias = (Tensor.randn(n) * 0.1).realize()

            def verify_relu(out: Any) -> None:
                _assert_shape_dtype(out, (m, n), dtypes.float32, key)
                vals = out[0, : min(64, n)].tolist()
                _check_finite(vals, key)
                if any(v < 0.0 for v in vals):
                    raise AssertionError(f"{key}: negative ReLU output")

            return ((a, b, bias), lambda x, y, bi: (x @ y + bi).relu().realize(), verify_relu)

        def verify_mm(out: Any) -> None:
            _assert_shape_dtype(out, (m, n), out_dt, key)
            _check_finite(out[0, : min(32, n)].tolist(), key)

        if in_f16 and not out_f16:
            return ((a, b), lambda x, y: x.matmul(y, dtype=dtypes.float32).realize(), verify_mm)
        return ((a, b), lambda x, y: (x @ y).realize(), verify_mm)

    return Workload(key, kernel, f"{m}x{n}x{k}", dtype_s, "TFLOP/s", flops, bytes_alg, build)


def _mk_gemv(m: int, k: int, f16: bool) -> Workload:
    tag = "f16" if f16 else "f32"
    eb = 2 if f16 else 4
    key = f"gemv_{tag}_{m}x{k}"
    flops = 2.0 * m * k
    bytes_alg = (m * k + k + m) * float(eb)

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        dt = dtypes.float16 if f16 else dtypes.float32
        scale = 1.0 / math.sqrt(float(k))
        w = Tensor.randn(m, k) * scale
        x = Tensor.randn(k, 1) * scale
        if f16:
            w, x = w.cast(dt), x.cast(dt)
        w, x = w.realize(), x.realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (m, 1), dt, key)
            _check_finite([r[0] for r in out[: min(32, m)].tolist()], key)

        return ((w, x), lambda wm, xv: (wm @ xv).realize(), verify)

    return Workload(key, "GEMV (batch=1 decode)", f"{m}x{k}", tag.upper(), "GB/s", flops, bytes_alg, build)


def _mk_softmax(rows: int, cols: int) -> Workload:
    key = f"softmax_f32_{rows}x{cols}"

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        x = (Tensor.randn(rows, cols) + 500.0).realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (rows, cols), dtypes.float32, key)
            for r in (0, rows // 2, rows - 1):
                vals = out[r].tolist()
                _check_finite(vals, key)
                s = sum(vals)
                if abs(s - 1.0) > 1e-3:
                    raise AssertionError(f"{key}: row {r} sum={s}")

        return ((x,), lambda t: t.softmax(-1).realize(), verify)

    return Workload(key, "Fused Softmax", f"[{rows}, {cols}]", "F32", "GB/s",
                    5.0 * rows * cols, 2.0 * rows * cols * 4.0, build)


def _mk_layernorm(rows: int, cols: int, affine: bool) -> Workload:
    key = f"layernorm_{'affine_' if affine else ''}f32_{rows}x{cols}"
    label = "Fused LayerNorm+Affine" if affine else "Fused LayerNorm"
    bytes_alg = (2.0 * rows * cols + (2.0 * cols if affine else 0.0)) * 4.0
    flops = (9.0 if affine else 7.0) * rows * cols

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        x = (Tensor.randn(rows, cols) + 1000.0).realize()
        if affine:
            g = (Tensor.randn(cols) * 0.2 + 1.0).realize()
            b = (Tensor.randn(cols) * 0.1).realize()

            def verify_aff(out: Any) -> None:
                _assert_shape_dtype(out, (rows, cols), dtypes.float32, key)
                _check_finite(out[0, :64].tolist(), key)

            return ((x, g, b), lambda t, gm, bt: (t.layernorm(-1) * gm + bt).realize(), verify_aff)

        def verify_ln(out: Any) -> None:
            _assert_shape_dtype(out, (rows, cols), dtypes.float32, key)
            row = out[0].tolist()
            _check_finite(row, key)
            mu = sum(row) / len(row)
            var = sum((v - mu) ** 2 for v in row) / len(row)
            if abs(mu) > 2e-3 or abs(var - 1.0) > 2e-2:
                raise AssertionError(f"{key}: mean={mu:.4g} var={var:.4g}")

        return ((x,), lambda t: t.layernorm(-1).realize(), verify_ln)

    return Workload(key, label, f"[{rows}, {cols}]", "F32", "GB/s", flops, bytes_alg, build)


def _mk_sdpa(h: int, s: int, d: int, f16: bool) -> Workload:
    tag = "f16" if f16 else "f32"
    eb = 2 if f16 else 4
    key = f"sdpa_{tag}_1_{h}_{s}_{d}"
    flops = 4.0 * h * s * s * d + 6.0 * h * s * s
    bytes_alg = 4.0 * h * s * d * float(eb)

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        dt = dtypes.float16 if f16 else dtypes.float32
        q = Tensor.randn(1, h, s, d) * 0.25
        k = Tensor.randn(1, h, s, d) * 0.25
        v = Tensor.randn(1, h, s, d) * 0.25
        if f16:
            q, k, v = q.cast(dt), k.cast(dt), v.cast(dt)
        q, k, v = q.realize(), k.realize(), v.realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (1, h, s, d), dt, key)
            _check_finite(out[0, 0, 0, :].tolist(), key)

        return ((q, k, v), lambda qt, kt, vt: qt.scaled_dot_product_attention(kt, vt).realize(), verify)

    return Workload(key, "Fused Attention Tile", f"(1,{h},{s},{d})", tag.upper(), "TFLOP/s", flops, bytes_alg, build)


def _mk_saxpy(n: int) -> Workload:
    key = "saxpy_f32_1m"

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        x = (Tensor.randn(n) * 0.5).realize()
        y = (Tensor.randn(n) * 0.5).realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (n,), dtypes.float32, key)
            _check_finite(out[:64].tolist(), key)

        return ((x, y), lambda xt, yt: (0.0005 * xt + yt).realize(), verify)

    return Workload(key, "SAXPY (FMA)", f"N={n:,}", "F32", "GB/s", 2.0 * n, 3.0 * n * 4.0, build)


WORKLOADS: tuple[Workload, ...] = (
    _mk_gemm(1024, 1024, 1024, in_f16=True, out_f16=True),
    _mk_gemm(2048, 2048, 2048, in_f16=True, out_f16=True),
    _mk_gemm(4096, 4096, 4096, in_f16=True, out_f16=True),
    _mk_gemm(1024, 1024, 1024, in_f16=True, out_f16=False),
    _mk_gemm(2048, 2048, 2048, in_f16=True, out_f16=False),
    _mk_gemm(4096, 4096, 4096, in_f16=True, out_f16=False),
    _mk_gemm(1024, 1024, 1024, in_f16=False, out_f16=False),
    _mk_gemm(2048, 2048, 2048, in_f16=False, out_f16=False),
    _mk_gemm(1024, 1024, 1024, in_f16=False, out_f16=False, bias_relu=True),
    _mk_gemv(4096, 4096, f16=True),
    _mk_gemv(4096, 14336, f16=True),
    _mk_gemv(4096, 4096, f16=False),
    _mk_gemv(4096, 14336, f16=False),
    _mk_softmax(128, 4096),
    _mk_softmax(32, 8192),
    _mk_layernorm(128, 4096, affine=False),
    _mk_layernorm(128, 4096, affine=True),
    _mk_sdpa(8, 512, 64, f16=True),
    _mk_sdpa(8, 512, 64, f16=False),
    _mk_saxpy(1048576),
)

WORKLOAD_MAP: dict[str, Workload] = {w.key: w for w in WORKLOADS}


def percentile(sorted_xs: list[float], q: float) -> float:
    if not sorted_xs:
        return 0.0
    pos = q * (len(sorted_xs) - 1)
    lo = int(math.floor(pos))
    hi = min(len(sorted_xs) - 1, lo + 1)
    frac = pos - lo
    return sorted_xs[lo] * (1.0 - frac) + sorted_xs[hi] * frac


def parse_metal_debug2(text: str) -> tuple[float, list[str]]:
    total_us = 0.0
    kernels: list[str] = []
    for raw in text.splitlines():
        line = ANSI_RE.sub("", raw).strip()
        m = METAL_LINE_RE.match(line)
        if not m:
            continue
        kname, val_s, unit = m.group(1), m.group(2), m.group(3)
        val = float(val_s)
        if unit == "ms":
            val *= 1e3
        elif unit == "s":
            val *= 1e6
        total_us += val
        kernels.append(kname)
    return total_us, kernels


def run_tinygrad_worker(
    spec: Workload, mode: str, beam: int, warmup: int, iters: int, gpu_probes: int
) -> dict[str, Any]:
    from tinygrad import Context, Device, Tensor, TinyJit, dtypes

    dev = Device["METAL"]
    Tensor.manual_seed(42)

    with Context(BEAM=0):
        inputs, raw_fn, verify_fn = spec.build(Tensor, dtypes)
        dev.synchronize()

    if mode == "jit":
        @TinyJit
        def runner(*args: Any) -> Any:
            return raw_fn(*args)
    else:
        runner = raw_fn

    with Context(BEAM=beam):
        out = runner(*inputs)
        dev.synchronize()
        verify_fn(out)
        for _ in range(max(3, warmup)):
            _ = runner(*inputs)
            dev.synchronize()

        samples_us: list[float] = []
        for _ in range(iters):
            t0 = time.perf_counter_ns()
            _ = runner(*inputs)
            dev.synchronize()
            samples_us.append((time.perf_counter_ns() - t0) / 1e3)

        gpu_samples_us: list[float] = []
        last_kernels: list[str] = []
        if gpu_probes > 0 and mode == "jit":
            @TinyJit
            def probe_runner(*args: Any) -> Any:
                return raw_fn(*args)

            with Context(DEBUG=2):
                for idx in range(gpu_probes + 2):
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        _ = probe_runner(*inputs)
                        dev.synchronize()
                    if idx >= 2:
                        g_us, klist = parse_metal_debug2(buf.getvalue())
                        if klist:
                            gpu_samples_us.append(g_us)
                            last_kernels = klist

    samples_us.sort()
    wall_p50 = percentile(samples_us, 0.50)
    wall_p99 = percentile(samples_us, 0.99)
    gpu_p50 = percentile(sorted(gpu_samples_us), 0.50) if gpu_samples_us else None
    gpu_min = min(gpu_samples_us) if gpu_samples_us else None

    def to_rate(us: float | None) -> float | None:
        if us is None or us <= 0.0:
            return None
        if spec.unit == "TFLOP/s":
            return spec.flops / (us * 1e6)
        return spec.bytes_alg / (us * 1e3)

    return {
        "key": spec.key,
        "mode": mode,
        "beam": beam,
        "ok": True,
        "iters": iters,
        "warmup": warmup,
        "wall_p50_us": wall_p50,
        "wall_p99_us": wall_p99,
        "wall_min_us": samples_us[0],
        "gpu_p50_us": gpu_p50,
        "gpu_min_us": gpu_min,
        "wall_rate": to_rate(wall_p50),
        "gpu_rate": to_rate(gpu_p50),
        "kernel_count": len(last_kernels) if last_kernels else None,
        "kernels": last_kernels,
    }


def find_tinygrad_python(tinygrad_path: Path, explicit: str | None) -> str | None:
    if not tinygrad_path.is_dir():
        return None
    candidates: list[str] = []
    if explicit:
        candidates.append(explicit)
    for p in (
        sys.executable,
        "/opt/local/bin/python3.13",
        "/opt/local/bin/python3.12",
        "/opt/homebrew/bin/python3",
        shutil.which("python3.13") or "",
        shutil.which("python3.12") or "",
        shutil.which("python3.11") or "",
        shutil.which("python3") or "",
    ):
        if p and p not in candidates and Path(p).is_file():
            candidates.append(p)
    for py in candidates:
        env = os.environ.copy()
        env["PYTHONPATH"] = str(tinygrad_path)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        try:
            r = subprocess.run(
                [py, "-B", "-c", "import sys, tinygrad; assert sys.version_info >= (3, 10)"],
                env=env,
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
            if r.returncode == 0:
                return py
        except Exception:
            continue
    return None


def run_tinygrad_isolated(
    py_exe: str,
    tinygrad_path: Path,
    spec: Workload,
    mode: str,
    beam: int,
    warmup: int,
    iters: int,
    gpu_probes: int,
    timeout_s: float,
) -> dict[str, Any]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(tinygrad_path)
    env["DEV"] = "METAL"
    env.pop("METAL", None)
    env["COLOR"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    cmd = [
        py_exe,
        "-B",
        str(Path(__file__).resolve()),
        "--_tg-worker",
        spec.key,
        "--tg-mode",
        mode,
        "--beam",
        str(beam),
        "--warmup",
        str(warmup),
        "--iters",
        str(iters),
        "--gpu-probes",
        str(gpu_probes),
    ]
    try:
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout_s, check=False)
    except subprocess.TimeoutExpired:
        return {"key": spec.key, "mode": mode, "ok": False, "error": f"timeout ({timeout_s:.0f}s)"}
    if proc.returncode != 0:
        tail = (proc.stderr or proc.stdout).strip().splitlines()
        return {"key": spec.key, "mode": mode, "ok": False, "error": tail[-1] if tail else f"rc={proc.returncode}"}
    for line in reversed(proc.stdout.splitlines()):
        if line.startswith(JSON_MARKER):
            return json.loads(line[len(JSON_MARKER) :])
    return {"key": spec.key, "mode": mode, "ok": False, "error": "no json payload"}


def build_and_dump_idris_shaders(repo_root: Path, tmp_dir: Path) -> Path:
    src_stage = tmp_dir / "src"
    build_dir = tmp_dir / "build"
    out_dir = tmp_dir / "out"
    shader_dir = tmp_dir / "bench_shaders"
    for d in (src_stage, build_dir, out_dir, shader_dir):
        d.mkdir(parents=True, exist_ok=True)

    uop_link = src_stage / "UOp"
    dump_link = src_stage / "DumpMetalBench.idr"
    for link, target in (
        (uop_link, repo_root / "compiler" / "uop" / "src" / "UOp"),
        (dump_link, repo_root / "bench" / "ml" / "DumpMetalBench.idr"),
    ):
        if link.is_symlink() or link.exists():
            link.unlink()
        link.symlink_to(target)

    chez_bin = repo_root / ".toolchain" / "chez" / "bin" / "scheme"
    idris2_bin = repo_root / ".toolchain" / "idris2" / "bin" / "idris2"
    env = os.environ.copy()
    env["CHEZ"] = str(chez_bin)
    env["PATH"] = f"{chez_bin.parent}:{env.get('PATH', '')}"

    subprocess.run(
        [
            str(idris2_bin),
            "--source-dir", str(src_stage),
            "--build-dir", str(build_dir),
            "--output-dir", str(out_dir),
            "-o", "dump_metal_bench",
            str(dump_link),
        ],
        env=env,
        check=True,
        timeout=180,
    )
    subprocess.run(
        [str(out_dir / "dump_metal_bench"), "--out-dir", str(shader_dir)],
        env=env,
        check=True,
        timeout=30,
    )
    return shader_dir


def build_and_run_metal_bench(
    repo_root: Path, tmp_dir: Path, shader_dir: Path, warmup: int, iters: int, batch_n: int
) -> dict[str, Any]:
    runner_bin = tmp_dir / "metal_bench"
    src_mm = repo_root / "bench" / "ml" / "metal_bench_idris.mm"
    subprocess.run(
        [
            "clang++", "-O3", "-std=c++23", "-ObjC++", "-fobjc-arc",
            "-framework", "Metal", "-framework", "Foundation", "-framework", "MetalPerformanceShaders",
            str(src_mm), "-o", str(runner_bin),
        ],
        check=True,
        timeout=60,
    )
    proc = subprocess.run(
        [
            str(runner_bin),
            "--shader-dir", str(shader_dir),
            "--warmup", str(warmup),
            "--iters", str(iters),
            "--batch", str(batch_n),
            "--json",
        ],
        capture_output=True,
        text=True,
        check=True,
        timeout=300,
    )
    return json.loads(proc.stdout)


def fmt_us(v: float | None) -> str:
    if v is None:
        return "—"
    return f"{v:,.1f}" if v >= 1000.0 else f"{v:.1f}"


def fmt_rate(v: float | None, unit: str) -> str:
    if v is None:
        return "—"
    if unit == "TFLOP/s":
        return f"{v:.2f} T"
    return f"{v:.1f} GB/s"


def fmt_ratio(num: float | None, den: float | None) -> str:
    if num is None or den is None or den <= 0.0:
        return "—"
    r = num / den
    return f"**{r:.2f}x**" if r >= 1.0 else f"{r:.2f}x"


def host_banner(device: str, tinygrad_path: Path, tg_py: str | None) -> str:
    chip = platform.machine()
    gpu_cores = ""
    try:
        chip = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True, timeout=5).strip()
    except Exception:
        pass
    try:
        sp = subprocess.check_output(["system_profiler", "SPDisplaysDataType"], text=True, timeout=5)
        m = re.search(r"Total Number of Cores:\s*(\d+)", sp)
        if m:
            gpu_cores = f" ({m.group(1)}-core GPU)"
    except Exception:
        pass
    tg_info = "tinygrad unavailable"
    if tg_py:
        rev = "unknown"
        try:
            rev = subprocess.check_output(
                ["git", "-C", str(tinygrad_path), "rev-parse", "--short", "HEAD"], text=True, timeout=5
            ).strip()
        except Exception:
            pass
        py_ver = subprocess.check_output([tg_py, "-B", "-c", "import platform; print(platform.python_version())"], text=True, timeout=5).strip()
        tg_info = f"tinygrad `{rev}` (DEV=METAL, BEAM=0, Python {py_ver})"
    l1, l5, l15 = os.getloadavg()
    return (
        f"Host: {chip} / {device}{gpu_cores} | macOS {platform.mac_ver()[0]} | "
        f"{tg_info} | loadavg {l1:.2f}/{l5:.2f}/{l15:.2f}"
    )


def render_scoreboard(
    idris_data: dict[str, Any],
    tg_jit: dict[str, dict[str, Any]],
    tg_eager: dict[str, dict[str, Any]],
    banner: str,
) -> str:
    # Index rows by (key, backend).
    by_kb: dict[tuple[str, str], dict[str, Any]] = {}
    for row in idris_data.get("rows", []):
        by_kb[(row["key"], row["backend"])] = row

    lines = [
        "# Apple M2 Max Live GPU Benchmark Scoreboard: Pure-Idris `UOp.Emit.Metal.*` vs `tinygrad` vs Apple MPS",
        "",
        banner,
        "",
        "### 1. Head-to-Head Scoreboard (100% Pure-Idris Emitted `.metal`, Zero Hand-Edited Overrides)",
        "",
        "| Kernel | Shape | Dtype | Emitted Shader | `maxAbsErr` | idris GPU (µs) | idris Batch (µs) | idris Wall (µs) | idris Perf | tg JIT GPU (µs) | tg JIT Wall (µs) | tg Eager (µs) | tg Kernels | tg GPU Perf | MPS GPU (µs) | MPS Perf | vs tg GPU | vs tg Wall | vs MPS |",
        "| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]

    for spec in WORKLOADS:
        # Pick fastest verified pure-Idris `UOp.Emit.Metal.*` shader for this workload
        # (all MSL 3.2 M6 and Metal 4 CoopTensor numbers are also broken out in Table 2).
        cands = [
            by_kb.get((spec.key, b))
            for b in ("idris-llvm", "idris-llvm-m6", "idris-llvm-m4")
        ]
        ok_cands = [c for c in cands if c and c.get("ok")]
        idr = min(ok_cands, key=lambda c: c["gpu_p50_us"]) if ok_cands else next((c for c in cands if c), None)
        mps = by_kb.get((spec.key, "apple-mps"))
        jit = tg_jit.get(spec.key)
        eag = tg_eager.get(spec.key)

        idr_ok = bool(idr and idr.get("ok"))
        mps_ok = bool(mps and mps.get("ok"))
        jit_ok = bool(jit and jit.get("ok"))
        eag_ok = bool(eag and eag.get("ok"))

        idr_shader = f"`{idr['shader']}`" if idr else "—"
        idr_gpu = idr["gpu_p50_us"] if idr_ok else None
        idr_bat = idr["batched_gpu_us"] if idr_ok else None
        idr_wall = idr["wall_p50_us"] if idr_ok else None
        idr_perf = (idr["gpu_tflops"] if spec.unit == "TFLOP/s" else idr["gpu_gb_s"]) if idr_ok else None
        err_s = f"{idr['max_err']:.2e}" if idr_ok else ("FAIL" if idr else "—")

        jit_gpu = jit.get("gpu_p50_us") if jit_ok else None
        jit_wall = jit.get("wall_p50_us") if jit_ok else None
        jit_perf = jit.get("gpu_rate") if jit_ok else None
        jit_k = str(jit["kernel_count"]) if (jit_ok and jit.get("kernel_count") is not None) else "—"
        eag_wall = eag.get("wall_p50_us") if eag_ok else None

        mps_gpu = mps["gpu_p50_us"] if mps_ok else None
        mps_perf = (mps["gpu_tflops"] if spec.unit == "TFLOP/s" else mps["gpu_gb_s"]) if mps_ok else None

        lines.append(
            f"| {spec.kernel} | `{spec.shape}` | `{spec.dtype}` | {idr_shader} | `{err_s}` | "
            f"{fmt_us(idr_gpu)} | {fmt_us(idr_bat)} | {fmt_us(idr_wall)} | {fmt_rate(idr_perf, spec.unit)} | "
            f"{fmt_us(jit_gpu)} | {fmt_us(jit_wall)} | {fmt_us(eag_wall)} | {jit_k} | {fmt_rate(jit_perf, spec.unit)} | "
            f"{fmt_us(mps_gpu)} | {fmt_rate(mps_perf, spec.unit)} | "
            f"{fmt_ratio(jit_gpu, idr_gpu)} | {fmt_ratio(jit_wall, idr_wall)} | {fmt_ratio(mps_gpu, idr_gpu)} |"
        )

    # Table 2: Explicit Pure-Idris MSL 3.2 M6 (`simdgroup_matrix` + CuTe Swizzle + ping-pong)
    # vs Pure-Idris Metal 4.0 Cooperative Tensor (`mpp::tensor_ops::matmul2d`) vs Apple MPS vs tinygrad
    m4_rows = [r for r in idris_data.get("rows", []) if r["backend"] == "idris-llvm-m4"]
    if m4_rows:
        lines += [
            "",
            "### 2. GEMM Mode Breakdown: Pure-Idris MSL 3.2 M6 (`simdgroup_matrix` CuTe Swizzle) vs Metal 4.0 CoopTensor (`mpp::tensor_ops::matmul2d`)",
            "",
            "| Kernel | Shape | Dtype | MSL 3.2 M6 GPU (µs) | MSL 3.2 M6 Perf | MSL 3.2 `maxErr` | Metal 4 Coop GPU (µs) | Metal 4 Coop Perf | Metal 4 `maxErr` | tinygrad GPU (µs) | MPS GPU (µs) | M4 vs MPS | M4 vs tg GPU |",
            "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
        for r in m4_rows:
            k = r["key"]
            m6 = by_kb.get((k, "idris-llvm"))
            mps = by_kb.get((k, "apple-mps"))
            jit = tg_jit.get(k)
            m6_ok = bool(m6 and m6.get("ok"))
            m4_ok = bool(r.get("ok"))
            m6_gpu = m6["gpu_p50_us"] if m6_ok else None
            m6_perf = (m6["gpu_tflops"] if m6["unit"] == "TFLOP/s" else m6["gpu_gb_s"]) if m6_ok else None
            m6_err = f"{m6['max_err']:.2e}" if m6_ok else "FAIL"
            m4_gpu = r["gpu_p50_us"] if m4_ok else None
            m4_perf = (r["gpu_tflops"] if r["unit"] == "TFLOP/s" else r["gpu_gb_s"]) if m4_ok else None
            m4_err = f"{r['max_err']:.2e}" if m4_ok else "FAIL"
            mps_gpu = mps["gpu_p50_us"] if (mps and mps.get("ok")) else None
            jit_gpu = jit.get("gpu_p50_us") if (jit and jit.get("ok")) else None
            lines.append(
                f"| {r['kernel'].replace(' (Metal4 Coop)', '').replace(' (M4 Coop)', '')} | `{r['shape']}` | `{r['dtype']}` | "
                f"{fmt_us(m6_gpu)} | {fmt_rate(m6_perf, r['unit'])} | `{m6_err}` | "
                f"{fmt_us(m4_gpu)} | {fmt_rate(m4_perf, r['unit'])} | `{m4_err}` | "
                f"{fmt_us(jit_gpu)} | {fmt_us(mps_gpu)} | {fmt_ratio(mps_gpu, m4_gpu)} | {fmt_ratio(jit_gpu, m4_gpu)} |"
            )

    return "\n".join(lines)


def main(argv: list[str]) -> int:
    repo_root = Path(__file__).resolve().parents[2]
    p = argparse.ArgumentParser(description="Live Metal GPU scoreboard: pure-Idris UOp.Emit.Metal vs tinygrad vs Apple MPS.")
    p.add_argument("--tmp-dir", type=Path, default=Path("/tmp/uop_mlbench"))
    p.add_argument("--tinygrad-path", type=Path, default=Path("/tmp/tinygrad"))
    p.add_argument("--tinygrad-python", type=str, default=None)
    p.add_argument("--beam", type=int, default=0)
    p.add_argument("--warmup", type=int, default=20)
    p.add_argument("--iters", type=int, default=100)
    p.add_argument("--eager-iters", type=int, default=30)
    p.add_argument("--batch", type=int, default=100)
    p.add_argument("--gpu-probes", type=int, default=7)
    p.add_argument("--skip-tinygrad", action="store_true")
    p.add_argument("--json-out", type=Path, default=None)
    p.add_argument("--_tg-worker", type=str, default=None, help=argparse.SUPPRESS)
    p.add_argument("--tg-mode", type=str, default="jit", help=argparse.SUPPRESS)
    args = p.parse_args(argv)

    if args._tg_worker is not None:
        spec = WORKLOAD_MAP[args._tg_worker]
        res = run_tinygrad_worker(spec, args.tg_mode, args.beam, args.warmup, args.iters, args.gpu_probes)
        print(JSON_MARKER + json.dumps(res), flush=True)
        return 0

    sys.stderr.write("[1/3] Emitting pure-Idris Metal shaders via DumpMetalBench.idr into /tmp/uop_mlbench...\n")
    shader_dir = build_and_dump_idris_shaders(repo_root, args.tmp_dir)

    sys.stderr.write("[2/3] Running live Metal + Apple MPS benchmark with FP64 CPU numerical oracle...\n")
    idris_data = build_and_run_metal_bench(repo_root, args.tmp_dir, shader_dir, args.warmup, args.iters, args.batch)

    tg_py = None if args.skip_tinygrad else find_tinygrad_python(args.tinygrad_path, args.tinygrad_python)
    tg_jit: dict[str, dict[str, Any]] = {}
    tg_eager: dict[str, dict[str, Any]] = {}
    if tg_py:
        sys.stderr.write(f"[3/3] Running live tinygrad (DEV=METAL, BEAM={args.beam}) via {tg_py}...\n")
        for spec in WORKLOADS:
            # Cap 4096^3 eager iterations so total runtime stays snappy while keeping 100 iters for @TinyJit.
            jit_iters = 50 if "4096x4096x4096" in spec.shape else args.iters
            eag_iters = 10 if "4096x4096x4096" in spec.shape else args.eager_iters
            sys.stderr.write(f"  tinygrad @TinyJit {spec.key}...\n")
            tg_jit[spec.key] = run_tinygrad_isolated(
                tg_py, args.tinygrad_path, spec, "jit", args.beam, args.warmup, jit_iters, args.gpu_probes, 180.0
            )
            sys.stderr.write(f"  tinygrad eager    {spec.key}...\n")
            tg_eager[spec.key] = run_tinygrad_isolated(
                tg_py, args.tinygrad_path, spec, "eager", args.beam, 5, eag_iters, 0, 180.0
            )
    else:
        sys.stderr.write("[3/3] tinygrad not found or skipped; reporting pure-Idris vs Apple MPS.\n")

    banner = host_banner(idris_data.get("device", "Apple GPU"), args.tinygrad_path, tg_py)
    md = render_scoreboard(idris_data, tg_jit, tg_eager, banner)
    print(md, flush=True)

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(
            json.dumps({"banner": banner, "idris_and_mps": idris_data, "tinygrad_jit": tg_jit, "tinygrad_eager": tg_eager}, indent=2) + "\n",
            encoding="utf-8",
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
