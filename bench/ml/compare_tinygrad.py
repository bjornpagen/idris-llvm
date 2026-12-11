#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Head-to-head Metal ML benchmark driver: tinygrad vs idris-llvm.

Runs six core ML workload families on Apple Silicon Metal via tinygrad
(DEV=METAL, default BEAM=0, optional --beam 2, @TinyJit or eager) with
strict per-benchmark OS timeouts, contract spot-checks, wall-clock
p50/p99/p99.9 latency, achieved GFLOP/s, algorithmic GB/s, and Metal GPU
kernel timing. When bench/ml/metal_autotune is present, runs it as well
and prints a side-by-side Markdown scoreboard.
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
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable


JSON_MARKER = "__COMPARE_TINYGRAD_JSON__:"
ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")
METAL_LINE_RE = re.compile(
    r"^\*\*\*\s+METAL\s+\d+\s+(\S+)\s+.*?\btm\s+([0-9.]+)\s*(us|ms|s)\b"
)


WorkloadBuilder = Callable[
    [Any, Any], tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]
]


@dataclasses.dataclass(frozen=True)
class WorkloadSpec:
    key: str
    label: str
    category: str  # "gemm" | "gemv" | "norm" | "attention" | "overhead"
    flops: int
    bytes_alg: int
    default_iters: int
    warmup: int
    build: WorkloadBuilder


def _assert_shape_dtype(tensor: Any, shape: tuple[int, ...], dtype: Any, tag: str) -> None:
    if tuple(tensor.shape) != shape:
        raise AssertionError(f"{tag}: shape {tensor.shape} != {shape}")
    if tensor.dtype != dtype:
        raise AssertionError(f"{tag}: dtype {tensor.dtype} != {dtype}")


def check_finite_slice(vals: list[float], tag: str) -> None:
    if not vals:
        raise AssertionError(f"{tag}: empty output slice")
    for v in vals:
        if not math.isfinite(v):
            raise AssertionError(f"{tag}: non-finite value {v!r}")


def _make_gemm_spec(
    m: int, n: int, k: int, *, f16_in: bool, bias_relu: bool, iters: int, warmup: int
) -> WorkloadSpec:
    in_bytes = 2 if f16_in else 4
    if bias_relu:
        key = f"gemm_bias_relu_{m}"
        label = f"Fused GEMM+Bias+ReLU {m}^3"
        flops = 2 * m * n * k + 2 * m * n
        bytes_alg = (m * k + k * n + n + m * n) * 4
    elif f16_in:
        key = f"gemm_f16_f32_{m}"
        label = f"GEMM F16->F32 {m}x{n}x{k}"
        flops = 2 * m * n * k
        bytes_alg = (m * k + k * n) * in_bytes + (m * n) * 4
    else:
        key = f"gemm_f32_{m}"
        label = f"GEMM F32 {m}x{n}x{k}"
        flops = 2 * m * n * k
        bytes_alg = (m * k + k * n + m * n) * 4

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        a = Tensor.randn(m, k)
        b = Tensor.randn(k, n)
        if f16_in:
            a = a.cast(dtypes.float16)
            b = b.cast(dtypes.float16)
        a = a.realize()
        b = b.realize()
        if bias_relu:
            bias = Tensor.randn(n).realize()

            def verify_relu(out: Any) -> None:
                _assert_shape_dtype(out, (m, n), dtypes.float32, key)
                sample = out[0, : min(64, n)].tolist()
                check_finite_slice(sample, key)
                if any(v < 0.0 for v in sample):
                    raise AssertionError(f"{key}: ReLU output contains negative value")

            return ((a, b, bias), lambda x, y, bi: (x @ y + bi).relu().realize(), verify_relu)

        def verify_gemm(out: Any) -> None:
            _assert_shape_dtype(out, (m, n), dtypes.float32, key)
            check_finite_slice(out[0, : min(32, n)].tolist(), key)

        if f16_in:
            return ((a, b), lambda x, y: x.matmul(y, dtype=dtypes.float32).realize(), verify_gemm)
        return ((a, b), lambda x, y: (x @ y).realize(), verify_gemm)

    return WorkloadSpec(key, label, "gemm", flops, bytes_alg, iters, warmup, build)


def _make_gemv_spec(k: int, n: int, *, iters: int, warmup: int) -> WorkloadSpec:
    key = f"gemv_f32_1x{n}"
    label = f"GEMV F32 1x{k} @ {k}x{n}"
    flops = 2 * k * n
    bytes_alg = (k + k * n + n) * 4

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        v = Tensor.randn(1, k).realize()
        w = Tensor.randn(k, n).realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (1, n), dtypes.float32, key)
            check_finite_slice(out[0, : min(32, n)].tolist(), key)

        return ((v, w), lambda x, y: (x @ y).realize(), verify)

    return WorkloadSpec(key, label, "gemv", flops, bytes_alg, iters, warmup, build)


def _make_softmax_spec(rows: int, cols: int, *, iters: int, warmup: int) -> WorkloadSpec:
    key = f"softmax_f32_{rows}"
    label = f"Online Softmax F32 {rows}x{cols}"

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        x = Tensor.randn(rows, cols).realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (rows, cols), dtypes.float32, key)
            for row_idx in (0, rows // 2, rows - 1):
                row = out[row_idx].tolist()
                check_finite_slice(row, key)
                if any(v < 0.0 or v > 1.0 for v in row):
                    raise AssertionError(f"{key}: softmax entry outside [0, 1]")
                s = sum(row)
                if abs(s - 1.0) > 1e-3:
                    raise AssertionError(f"{key}: row {row_idx} sum={s}, expected ~1.0")

        return ((x,), lambda t: t.softmax(-1).realize(), verify)

    return WorkloadSpec(key, label, "norm", 5 * rows * cols, 2 * rows * cols * 4, iters, warmup, build)


def _make_layernorm_spec(rows: int, cols: int, *, iters: int, warmup: int) -> WorkloadSpec:
    key = f"layernorm_f32_{rows}"
    label = f"LayerNorm F32 {rows}x{cols}"

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        x = Tensor.randn(rows, cols).realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (rows, cols), dtypes.float32, key)
            for row_idx in (0, rows // 2, rows - 1):
                row = out[row_idx].tolist()
                check_finite_slice(row, key)
                mean = sum(row) / len(row)
                var = sum((v - mean) ** 2 for v in row) / len(row)
                if abs(mean) > 1e-3 or abs(var - 1.0) > 2e-2:
                    raise AssertionError(
                        f"{key}: row {row_idx} mean={mean:.4g} var={var:.4g}"
                    )

        return ((x,), lambda t: t.layernorm(-1).realize(), verify)

    return WorkloadSpec(key, label, "norm", 7 * rows * cols, 2 * rows * cols * 4, iters, warmup, build)


def _make_sdpa_spec(b: int, h: int, s: int, d: int, *, f16: bool, iters: int, warmup: int) -> WorkloadSpec:
    dtype_tag = "f16" if f16 else "f32"
    elem_bytes = 2 if f16 else 4
    key = f"sdpa_{dtype_tag}_{b}_{h}_{s}_{d}"
    label = f"SDPA {dtype_tag.upper()} ({b},{h},{s},{d})"
    flops = 4 * b * h * s * s * d + 6 * b * h * s * s
    bytes_alg = 4 * b * h * s * d * elem_bytes

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        target_dtype = dtypes.float16 if f16 else dtypes.float32
        q = Tensor.randn(b, h, s, d)
        k = Tensor.randn(b, h, s, d)
        v = Tensor.randn(b, h, s, d)
        if f16:
            q, k, v = q.cast(target_dtype), k.cast(target_dtype), v.cast(target_dtype)
        q, k, v = q.realize(), k.realize(), v.realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (b, h, s, d), target_dtype, key)
            check_finite_slice(out[0, 0, 0, :].tolist(), key)

        return ((q, k, v), lambda qt, kt, vt: qt.scaled_dot_product_attention(kt, vt).realize(), verify)

    return WorkloadSpec(key, label, "attention", flops, bytes_alg, iters, warmup, build)


def _make_dispatch_floor_spec() -> WorkloadSpec:
    key = "dispatch_floor_1elem"

    def build(Tensor: Any, dtypes: Any) -> tuple[tuple[Any, ...], Callable[..., Any], Callable[[Any], None]]:
        x = Tensor([1.0]).realize()

        def verify(out: Any) -> None:
            _assert_shape_dtype(out, (1,), dtypes.float32, key)
            check_finite_slice(out.tolist(), key)

        return ((x,), lambda t: (t + 1.0).realize(), verify)

    return WorkloadSpec(key, "Dispatch Floor (1-elem F32 add)", "overhead", 1, 8, 200, 15, build)


@dataclasses.dataclass(frozen=True)
class TimingResult:
    key: str
    label: str
    backend: str
    mode: str
    beam: int
    iters: int
    min_us: float
    p50_us: float
    p99_us: float
    p999_us: float
    mean_us: float
    gflops: float
    gb_s: float
    gpu_p50_us: float | None = None
    gpu_min_us: float | None = None
    gpu_gflops: float | None = None
    gpu_gb_s: float | None = None
    kernel_count: int | None = None
    kernels: tuple[str, ...] = ()
    compile_s: float | None = None


@dataclasses.dataclass(frozen=True)
class FailedResult:
    key: str
    label: str
    backend: str
    mode: str
    beam: int
    reason: str


BenchOutcome = TimingResult | FailedResult


WORKLOADS: tuple[WorkloadSpec, ...] = (
    _make_gemm_spec(512, 512, 512, f16_in=False, bias_relu=False, iters=120, warmup=10),
    _make_gemm_spec(1024, 1024, 1024, f16_in=False, bias_relu=False, iters=100, warmup=10),
    _make_gemm_spec(2048, 2048, 2048, f16_in=False, bias_relu=False, iters=50, warmup=8),
    _make_gemm_spec(1024, 1024, 1024, f16_in=True, bias_relu=False, iters=100, warmup=10),
    _make_gemm_spec(2048, 2048, 2048, f16_in=True, bias_relu=False, iters=50, warmup=8),
    _make_gemm_spec(1024, 1024, 1024, f16_in=False, bias_relu=True, iters=100, warmup=10),
    _make_gemv_spec(1024, 1024, iters=200, warmup=15),
    _make_gemv_spec(2048, 2048, iters=200, warmup=15),
    _make_softmax_spec(1024, 1024, iters=150, warmup=10),
    _make_layernorm_spec(1024, 1024, iters=150, warmup=10),
    _make_sdpa_spec(1, 8, 512, 64, f16=False, iters=100, warmup=10),
    _make_sdpa_spec(1, 8, 512, 64, f16=True, iters=100, warmup=10),
)

DISPATCH_FLOOR_SPEC = _make_dispatch_floor_spec()

ALL_SPECS: dict[str, WorkloadSpec] = {
    s.key: s for s in (*WORKLOADS, DISPATCH_FLOOR_SPEC)
}


def percentile(sorted_samples: list[float], q: float) -> float:
    if not sorted_samples:
        raise ValueError("percentile requires at least one sample")
    n = len(sorted_samples)
    if n == 1:
        return sorted_samples[0]
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = min(n - 1, lo + 1)
    frac = pos - lo
    return sorted_samples[lo] * (1.0 - frac) + sorted_samples[hi] * frac


def compute_rate(count: int, us: float) -> float:
    if us <= 0.0:
        return 0.0
    # count / (us * 1e-6) / 1e9 == count / (us * 1e3)
    return count / (us * 1e3)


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
    spec: WorkloadSpec,
    beam: int,
    mode: str,
    iters: int,
    warmup: int,
    gpu_probes: int,
) -> TimingResult:
    from tinygrad import Context, Device, Tensor, TinyJit, dtypes

    dev = Device["METAL"]
    Tensor.manual_seed(42)

    # Always generate input tensors with BEAM=0 so BEAM search measures only
    # the benchmarked workload kernels, never RNG or cast initialization.
    with Context(BEAM=0):
        inputs, raw_fn, verify_fn = spec.build(Tensor, dtypes)
        dev.synchronize()

    if mode == "jit":
        @TinyJit
        def runner(*args: Any) -> Any:
            return raw_fn(*args)
    elif mode == "eager":
        runner = raw_fn
    else:
        raise ValueError(f"unsupported mode: {mode}")

    t_compile_start = time.perf_counter()
    with Context(BEAM=beam):
        out = runner(*inputs)
        dev.synchronize()
        compile_s = time.perf_counter() - t_compile_start
        verify_fn(out)
        for _ in range(max(2, warmup)):
            out = runner(*inputs)
            dev.synchronize()

        samples_us: list[float] = []
        for _ in range(iters):
            t0 = time.perf_counter_ns()
            _ = runner(*inputs)
            dev.synchronize()
            samples_us.append((time.perf_counter_ns() - t0) / 1e3)

        # Post-loop GPU-only hardware timestamp probe via a fresh DEBUG=2 capture
        # so ops_metal records MTLCommandBuffer GPUStartTime/GPUEndTime instead of
        # falling back to CPU wall-clock synchronization (zero impact on wall loop).
        gpu_samples_us: list[float] = []
        last_kernels: list[str] = []
        if gpu_probes > 0:
            @TinyJit
            def gpu_probe_runner(*args: Any) -> Any:
                return raw_fn(*args)

            with Context(DEBUG=2):
                for probe_idx in range(gpu_probes + 2):
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        _ = gpu_probe_runner(*inputs)
                        dev.synchronize()
                    if probe_idx >= 2:
                        g_us, klist = parse_metal_debug2(buf.getvalue())
                        if klist:
                            gpu_samples_us.append(g_us)
                            last_kernels = klist

    samples_us.sort()
    p50 = percentile(samples_us, 0.50)
    p99 = percentile(samples_us, 0.99)
    p999 = percentile(samples_us, 0.999)
    min_us = samples_us[0]
    mean_us = statistics.fmean(samples_us)

    gpu_p50: float | None = None
    gpu_min: float | None = None
    gpu_gflops: float | None = None
    gpu_gb_s: float | None = None
    if gpu_samples_us:
        gpu_samples_us.sort()
        gpu_p50 = percentile(gpu_samples_us, 0.50)
        gpu_min = gpu_samples_us[0]
        gpu_gflops = compute_rate(spec.flops, gpu_p50)
        gpu_gb_s = compute_rate(spec.bytes_alg, gpu_p50)

    return TimingResult(
        key=spec.key,
        label=spec.label,
        backend="tinygrad",
        mode=mode,
        beam=beam,
        iters=iters,
        min_us=min_us,
        p50_us=p50,
        p99_us=p99,
        p999_us=p999,
        mean_us=mean_us,
        gflops=compute_rate(spec.flops, p50),
        gb_s=compute_rate(spec.bytes_alg, p50),
        gpu_p50_us=gpu_p50,
        gpu_min_us=gpu_min,
        gpu_gflops=gpu_gflops,
        gpu_gb_s=gpu_gb_s,
        kernel_count=len(last_kernels) if last_kernels else None,
        kernels=tuple(last_kernels),
        compile_s=compile_s,
    )


def run_tinygrad_isolated(
    spec: WorkloadSpec,
    tinygrad_path: Path,
    beam: int,
    mode: str,
    iters: int,
    warmup: int,
    timeout_s: float,
    gpu_probes: int,
    verbose: bool,
) -> BenchOutcome:
    env = os.environ.copy()
    existing_py = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = (
        f"{tinygrad_path}:{existing_py}" if existing_py else str(tinygrad_path)
    )
    env["DEV"] = "METAL"
    env.pop("METAL", None)
    env["COLOR"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    cmd = [
        sys.executable,
        "-B",
        str(Path(__file__).resolve()),
        "--_worker",
        spec.key,
        "--beam",
        str(beam),
        "--mode",
        mode,
        "--iters",
        str(iters),
        "--warmup",
        str(warmup),
        "--gpu-probes",
        str(gpu_probes),
    ]
    try:
        proc = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return FailedResult(
            key=spec.key,
            label=spec.label,
            backend="tinygrad",
            mode=mode,
            beam=beam,
            reason=f"timeout after {timeout_s:.0f}s",
        )

    if verbose and proc.stderr.strip():
        sys.stderr.write(f"[{spec.key} beam={beam}] stderr:\n{proc.stderr}\n")

    if proc.returncode != 0:
        err_tail = (proc.stderr or proc.stdout).strip().splitlines()
        msg = err_tail[-1] if err_tail else f"exit code {proc.returncode}"
        return FailedResult(
            key=spec.key,
            label=spec.label,
            backend="tinygrad",
            mode=mode,
            beam=beam,
            reason=f"rc={proc.returncode}: {msg}",
        )

    for line in reversed(proc.stdout.splitlines()):
        if line.startswith(JSON_MARKER):
            data = json.loads(line[len(JSON_MARKER) :])
            if "kernels" in data and isinstance(data["kernels"], list):
                data["kernels"] = tuple(data["kernels"])
            return TimingResult(**data)

    return FailedResult(
        key=spec.key,
        label=spec.label,
        backend="tinygrad",
        mode=mode,
        beam=beam,
        reason="worker produced no result payload",
    )


def canonicalize_key(raw: str) -> str | None:
    """Normalize external runner workload names into canonical WorkloadSpec keys."""
    s = raw.strip().lower()
    if s in ALL_SPECS:
        return s
    compact = re.sub(r"[^a-z0-9]+", "_", s).strip("_")
    if compact in ALL_SPECS:
        return compact

    # Pattern matching for common human-readable labels from native runners.
    if "dispatch" in compact and "floor" in compact:
        return "dispatch_floor_1elem"
    if "bias" in compact or "relu" in compact:
        if "1024" in compact:
            return "gemm_bias_relu_1024"
    if "gemv" in compact or "matvec" in compact:
        if "2048" in compact:
            return "gemv_f32_1x2048"
        if "1024" in compact:
            return "gemv_f32_1x1024"
    if "softmax" in compact:
        return "softmax_f32_1024"
    if "layernorm" in compact or "layer_norm" in compact:
        return "layernorm_f32_1024"
    if "sdpa" in compact or "attention" in compact or "flash" in compact:
        if "f16" in compact or "fp16" in compact or "half" in compact:
            return "sdpa_f16_1_8_512_64"
        return "sdpa_f32_1_8_512_64"
    if "gemm" in compact or "matmul" in compact:
        is_f16 = any(tok in compact for tok in ("f16", "fp16", "half"))
        if "2048" in compact:
            return "gemm_f16_f32_2048" if is_f16 else "gemm_f32_2048"
        if "1024" in compact:
            return "gemm_f16_f32_1024" if is_f16 else "gemm_f32_1024"
        if "512" in compact:
            return "gemm_f32_512"
    return None


def _timing_from_dict(entry: dict[str, Any], backend: str) -> TimingResult | None:
    raw_key = str(entry.get("key") or entry.get("name") or entry.get("workload") or "")
    key = canonicalize_key(raw_key)
    if key is None:
        return None
    spec = ALL_SPECS[key]

    p50_raw = entry.get("p50_us", entry.get("median_us", entry.get("us")))
    if p50_raw is None and "p50_ms" in entry:
        p50_raw = float(entry["p50_ms"]) * 1e3
    if p50_raw is None:
        return None
    p50 = float(p50_raw)
    p99 = float(entry.get("p99_us", p50))
    p999 = float(entry.get("p999_us", p99))
    min_us = float(entry.get("min_us", p50))
    mean_us = float(entry.get("mean_us", p50))
    gflops = float(entry.get("gflops", compute_rate(spec.flops, p50)))
    gb_s = float(entry.get("gb_s", compute_rate(spec.bytes_alg, p50)))
    gpu_p50 = float(entry["gpu_p50_us"]) if entry.get("gpu_p50_us") is not None else None

    return TimingResult(
        key=key,
        label=spec.label,
        backend=backend,
        mode=str(entry.get("mode", "native")),
        beam=int(entry.get("beam", 0)),
        iters=int(entry.get("iters", 0)),
        min_us=min_us,
        p50_us=p50,
        p99_us=p99,
        p999_us=p999,
        mean_us=mean_us,
        gflops=gflops,
        gb_s=gb_s,
        gpu_p50_us=gpu_p50,
        gpu_gflops=compute_rate(spec.flops, gpu_p50) if gpu_p50 else None,
        gpu_gb_s=compute_rate(spec.bytes_alg, gpu_p50) if gpu_p50 else None,
    )


def parse_external_output(text: str, backend: str = "idris-llvm") -> dict[str, TimingResult]:
    """Parse bench/ml/metal_autotune JSON, JSONL, key=value, or table output once."""
    results: dict[str, TimingResult] = {}
    stripped = text.strip()
    if not stripped:
        return results

    # 1) Whole-document JSON
    try:
        doc = json.loads(stripped)
        entries: list[dict[str, Any]] = []
        if isinstance(doc, list):
            entries = [e for e in doc if isinstance(e, dict)]
        elif isinstance(doc, dict):
            if isinstance(doc.get("results"), list):
                entries = [e for e in doc["results"] if isinstance(e, dict)]
            else:
                for k, v in doc.items():
                    if isinstance(v, dict):
                        entries.append({"key": k, **v})
        for e in entries:
            parsed = _timing_from_dict(e, backend)
            if parsed is not None:
                results[parsed.key] = parsed
        if results:
            return results
    except json.JSONDecodeError:
        pass

    # 2) Line-oriented JSONL or key=value lines
    kv_re = re.compile(r"([A-Za-z0-9_]+)=([^\s,;]+)")
    for raw_line in stripped.splitlines():
        line = ANSI_RE.sub("", raw_line).strip()
        if not line:
            continue
        if line.startswith("{") and line.endswith("}"):
            try:
                obj = json.loads(line)
                if isinstance(obj, dict):
                    parsed = _timing_from_dict(obj, backend)
                    if parsed is not None:
                        results[parsed.key] = parsed
                    continue
            except json.JSONDecodeError:
                pass
        pairs = dict(kv_re.findall(line))
        if pairs and any(k in pairs for k in ("key", "name", "workload")):
            parsed = _timing_from_dict(pairs, backend)
            if parsed is not None:
                results[parsed.key] = parsed
            continue
        # 3) Pipe-delimited Markdown table row: | name | p50_us | p99_us | ...
        if line.startswith("|") and line.endswith("|"):
            cells = [c.strip() for c in line.strip("|").split("|")]
            if len(cells) >= 2 and not all(set(c) <= set("-: ") for c in cells):
                key = canonicalize_key(cells[0])
                if key is not None:
                    nums = [
                        float(m.group(1))
                        for c in cells[1:]
                        if (m := re.search(r"([0-9]+(?:\.[0-9]+)?)", c))
                    ]
                    if nums:
                        spec = ALL_SPECS[key]
                        p50 = nums[0]
                        p99 = nums[1] if len(nums) >= 2 else p50
                        results[key] = TimingResult(
                            key=key,
                            label=spec.label,
                            backend=backend,
                            mode="native",
                            beam=0,
                            iters=0,
                            min_us=p50,
                            p50_us=p50,
                            p99_us=p99,
                            p999_us=p99,
                            mean_us=p50,
                            gflops=compute_rate(spec.flops, p50),
                            gb_s=compute_rate(spec.bytes_alg, p50),
                        )
    return results


def run_idris_runner(
    binary: Path, timeout_s: float, verbose: bool
) -> tuple[dict[str, TimingResult], str | None]:
    if not binary.is_file() or not os.access(binary, os.X_OK):
        return {}, None
    # Prefer --json when supported; fall back to no-arg invocation if rejected.
    for argv in ([str(binary), "--json"], [str(binary)]):
        try:
            proc = subprocess.run(
                argv,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return {}, f"{binary} timed out after {timeout_s:.0f}s"
        if verbose and proc.stderr.strip():
            sys.stderr.write(f"[{binary.name}] stderr:\n{proc.stderr}\n")
        if proc.returncode == 0:
            parsed = parse_external_output(proc.stdout, backend="idris-llvm")
            if parsed:
                return parsed, None
    return {}, f"{binary} ran but emitted no parseable benchmark rows"


def system_banner(tinygrad_path: Path) -> str:
    chip = platform.machine()
    gpu_cores = ""
    try:
        chip = subprocess.check_output(
            ["sysctl", "-n", "machdep.cpu.brand_string"], text=True, timeout=5
        ).strip()
    except Exception:
        pass
    try:
        sp = subprocess.check_output(
            ["system_profiler", "SPDisplaysDataType"], text=True, timeout=5
        )
        m = re.search(r"Total Number of Cores:\s*(\d+)", sp)
        if m:
            gpu_cores = f", {m.group(1)}-core GPU"
    except Exception:
        pass
    tg_rev = "unknown"
    try:
        tg_rev = subprocess.check_output(
            ["git", "-C", str(tinygrad_path), "rev-parse", "--short", "HEAD"],
            text=True,
            timeout=5,
        ).strip()
    except Exception:
        pass
    load1, load5, load15 = os.getloadavg()
    return (
        f"Host: {chip}{gpu_cores} | macOS {platform.mac_ver()[0]} | "
        f"Python {platform.python_version()} | tinygrad {tg_rev} (DEV=METAL) | "
        f"loadavg {load1:.2f}/{load5:.2f}/{load15:.2f}"
    )


def fmt_us(val: float | None) -> str:
    if val is None:
        return "—"
    if val >= 1000.0:
        return f"{val:,.1f}"
    return f"{val:.1f}"


def fmt_rate(val: float | None) -> str:
    if val is None:
        return "—"
    if val >= 100.0:
        return f"{val:,.1f}"
    if val >= 10.0:
        return f"{val:.2f}"
    return f"{val:.3f}"


def render_tinygrad_table(
    outcomes: list[BenchOutcome], beam: int, mode: str
) -> str:
    lines = [
        f"### tinygrad Metal Baseline (`DEV=METAL`, `BEAM={beam}`, mode=`{mode}`)",
        "",
        "| Workload | p50 (µs) | p99 (µs) | p99.9 (µs) | min (µs) | GPU p50 (µs) | Kernels | GFLOP/s (wall) | GFLOP/s (GPU) | GB/s (wall) | GB/s (GPU) |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for item in outcomes:
        if isinstance(item, FailedResult):
            lines.append(
                f"| {item.label} | FAIL | — | — | — | — | — | — | — | — | {item.reason} |"
            )
            continue
        kcnt = str(item.kernel_count) if item.kernel_count is not None else "—"
        lines.append(
            f"| {item.label} | {fmt_us(item.p50_us)} | {fmt_us(item.p99_us)} | "
            f"{fmt_us(item.p999_us)} | {fmt_us(item.min_us)} | "
            f"{fmt_us(item.gpu_p50_us)} | {kcnt} | {fmt_rate(item.gflops)} | "
            f"{fmt_rate(item.gpu_gflops)} | {fmt_rate(item.gb_s)} | "
            f"{fmt_rate(item.gpu_gb_s)} |"
        )
    return "\n".join(lines)


def render_side_by_side(
    tg_outcomes: list[BenchOutcome],
    idris_map: dict[str, TimingResult],
    beam: int,
    mode: str,
) -> str:
    lines = [
        f"### Side-by-Side Scoreboard: `idris-llvm` vs `tinygrad` (`BEAM={beam}`, mode=`{mode}`)",
        "",
        "| Workload | idris-llvm p50 (µs) | tinygrad p50 (µs) | Speedup | idris-llvm p99 (µs) | tinygrad p99 (µs) | idris-llvm GFLOP/s | tinygrad GFLOP/s | idris-llvm GB/s | tinygrad GB/s |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for item in tg_outcomes:
        idr = idris_map.get(item.key)
        if isinstance(item, FailedResult):
            idr_p50 = fmt_us(idr.p50_us) if idr else "—"
            idr_p99 = fmt_us(idr.p99_us) if idr else "—"
            idr_gf = fmt_rate(idr.gflops) if idr else "—"
            idr_gb = fmt_rate(idr.gb_s) if idr else "—"
            lines.append(
                f"| {item.label} | {idr_p50} | FAIL | — | {idr_p99} | — | {idr_gf} | — | {idr_gb} | — |"
            )
            continue
        if idr is None:
            lines.append(
                f"| {item.label} | — | {fmt_us(item.p50_us)} | — | — | "
                f"{fmt_us(item.p99_us)} | — | {fmt_rate(item.gflops)} | — | {fmt_rate(item.gb_s)} |"
            )
            continue
        speedup = item.p50_us / idr.p50_us if idr.p50_us > 0.0 else 0.0
        lines.append(
            f"| {item.label} | {fmt_us(idr.p50_us)} | {fmt_us(item.p50_us)} | "
            f"**{speedup:.2f}x** | {fmt_us(idr.p99_us)} | {fmt_us(item.p99_us)} | "
            f"{fmt_rate(idr.gflops)} | {fmt_rate(item.gflops)} | "
            f"{fmt_rate(idr.gb_s)} | {fmt_rate(item.gb_s)} |"
        )
    return "\n".join(lines)


def parse_args(argv: list[str]) -> argparse.Namespace:
    repo_root = Path(__file__).resolve().parents[2]
    p = argparse.ArgumentParser(
        description="Run live Metal benchmarks for tinygrad and optionally compare with bench/ml/metal_autotune."
    )
    p.add_argument(
        "--tinygrad-path",
        type=Path,
        default=Path("/tmp/tinygrad"),
        help="Path to tinygrad checkout (default: /tmp/tinygrad)",
    )
    p.add_argument(
        "--beam",
        type=str,
        default="0",
        help="Comma-separated BEAM levels to benchmark (default: 0; e.g. 2 or 0,2)",
    )
    p.add_argument(
        "--mode",
        choices=("jit", "eager", "both"),
        default="jit",
        help="Tinygrad execution mode: @TinyJit replay, eager realize(), or both (default: jit)",
    )
    p.add_argument(
        "--only",
        type=str,
        default="",
        help="Comma-separated workload keys to run (default: all 12 core ML workloads)",
    )
    p.add_argument(
        "--include-floor",
        action="store_true",
        help="Also benchmark the 1-element dispatch latency floor diagnostic",
    )
    p.add_argument(
        "--iters",
        type=int,
        default=0,
        help="Override timed iteration count for all workloads (default: per-workload 50..200)",
    )
    p.add_argument(
        "--warmup",
        type=int,
        default=0,
        help="Override warmup iteration count (default: per-workload 8..15)",
    )
    p.add_argument(
        "--gpu-probes",
        type=int,
        default=7,
        help="Post-loop DEBUG=2 GPU-timestamp probes per workload (default: 7)",
    )
    p.add_argument(
        "--timeout",
        type=float,
        default=120.0,
        help="Strict per-benchmark timeout in seconds (default: 120)",
    )
    p.add_argument(
        "--idris-bin",
        type=Path,
        default=repo_root / "bench" / "ml" / "metal_autotune",
        help="Path to idris-llvm Metal benchmark binary (default: bench/ml/metal_autotune)",
    )
    p.add_argument(
        "--idris-json",
        type=Path,
        default=None,
        help="Optional pre-recorded JSON/table output from idris-llvm runner",
    )
    p.add_argument(
        "--no-idris",
        action="store_true",
        help="Skip invoking bench/ml/metal_autotune even if present",
    )
    p.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write full structured JSON benchmark results",
    )
    p.add_argument(
        "--verbose",
        action="store_true",
        help="Print worker stderr and per-workload progress",
    )
    p.add_argument("--_worker", type=str, default=None, help=argparse.SUPPRESS)
    return p.parse_args(argv)


def main(argv: list[str]) -> int:
    args = parse_args(argv)

    if args._worker is not None:
        spec = ALL_SPECS[args._worker]
        beam = int(args.beam)
        iters = args.iters if args.iters > 0 else spec.default_iters
        warmup = args.warmup if args.warmup > 0 else spec.warmup
        res = run_tinygrad_worker(
            spec=spec,
            beam=beam,
            mode=args.mode,
            iters=iters,
            warmup=warmup,
            gpu_probes=args.gpu_probes,
        )
        print(JSON_MARKER + json.dumps(dataclasses.asdict(res)), flush=True)
        return 0

    if not args.tinygrad_path.is_dir():
        sys.stderr.write(f"error: tinygrad path not found: {args.tinygrad_path}\n")
        return 2

    beams = [int(x.strip()) for x in args.beam.split(",") if x.strip()]
    modes = ("jit", "eager") if args.mode == "both" else (args.mode,)

    if args.only.strip():
        selected: list[WorkloadSpec] = []
        for tok in args.only.split(","):
            k = tok.strip()
            if not k:
                continue
            if k not in ALL_SPECS:
                sys.stderr.write(
                    f"error: unknown workload {k!r}; valid keys: {', '.join(ALL_SPECS)}\n"
                )
                return 2
            selected.append(ALL_SPECS[k])
    else:
        selected = list(WORKLOADS)
        if args.include_floor:
            selected.append(DISPATCH_FLOOR_SPEC)

    banner = system_banner(args.tinygrad_path)
    print(f"# Metal ML Head-to-Head Benchmark\n\n{banner}\n", flush=True)

    idris_map: dict[str, TimingResult] = {}
    idris_note: str | None = None
    if args.idris_json is not None:
        idris_map = parse_external_output(
            args.idris_json.read_text(encoding="utf-8"), backend="idris-llvm"
        )
    elif not args.no_idris:
        idris_map, idris_note = run_idris_runner(
            args.idris_bin, timeout_s=max(args.timeout, 120.0), verbose=args.verbose
        )

    all_runs: dict[str, list[dict[str, Any]]] = {}
    had_failure = False

    for mode in modes:
        for beam in beams:
            outcomes: list[BenchOutcome] = []
            for spec in selected:
                iters = args.iters if args.iters > 0 else spec.default_iters
                warmup = args.warmup if args.warmup > 0 else spec.warmup
                if args.verbose:
                    sys.stderr.write(
                        f"Running {spec.key} (mode={mode}, BEAM={beam}, iters={iters})...\n"
                    )
                timeout_s = args.timeout if beam == 0 else max(args.timeout, 180.0)
                outcome = run_tinygrad_isolated(
                    spec=spec,
                    tinygrad_path=args.tinygrad_path,
                    beam=beam,
                    mode=mode,
                    iters=iters,
                    warmup=warmup,
                    timeout_s=timeout_s,
                    gpu_probes=args.gpu_probes,
                    verbose=args.verbose,
                )
                if isinstance(outcome, FailedResult):
                    had_failure = True
                outcomes.append(outcome)

            run_key = f"tinygrad_{mode}_beam{beam}"
            all_runs[run_key] = [dataclasses.asdict(o) for o in outcomes]
            print(render_tinygrad_table(outcomes, beam=beam, mode=mode), flush=True)
            print("", flush=True)

            if idris_map:
                print(
                    render_side_by_side(outcomes, idris_map, beam=beam, mode=mode),
                    flush=True,
                )
                print("", flush=True)

    if not idris_map:
        if idris_note:
            print(f"> Note: {idris_note}\n", flush=True)
        elif not args.no_idris:
            print(
                f"> Note: `{args.idris_bin}` not found; once built, re-run this script "
                "for the automatic side-by-side scoreboard.\n",
                flush=True,
            )

    if args.json_out is not None:
        payload = {
            "banner": banner,
            "runs": all_runs,
            "idris_llvm": {k: dataclasses.asdict(v) for k, v in idris_map.items()},
        }
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    return 1 if had_failure else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
