#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Matched Apple Silicon MLX Metal GPU baseline for metal_contractions.

Runs all matched contraction, GeGLU, fused GateUp+GeGLU, online Softmax, and
1-pass Vocab (lse, entropy, max) shapes on MLX's Metal GPU device in identical
row-major A[M, K] @ B[K, N] orientation, plus a layout sensitivity check
comparing A @ B vs A @ B.T.
"""

from __future__ import annotations

import argparse
import ctypes
import dataclasses
import gc
import math
import platform
import resource
import sys
import time
from typing import Callable, List, Optional, Tuple

import mlx.core as mx


# ---------------------------------------------------------------------------
# 1. Exact macOS Physical Footprint (`TASK_VM_INFO.phys_footprint`) via ctypes
# ---------------------------------------------------------------------------

_TASK_VM_INFO = 22
_TASK_VM_INFO_COUNT = 93
_OFF_PHYS_FOOTPRINT = 144
_OFF_LEDGER_PEAK = 168


def _init_mach_task_info():
    if sys.platform != "darwin":
        return None, None
    try:
        lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
        mach_task_self = lib.mach_task_self
        mach_task_self.restype = ctypes.c_uint32
        task_info = lib.task_info
        task_info.argtypes = [
            ctypes.c_uint32,
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_uint32),
        ]
        task_info.restype = ctypes.c_int
        return mach_task_self, task_info
    except OSError:
        return None, None


_MACH_TASK_SELF, _TASK_INFO = _init_mach_task_info()


def sample_phys_footprint_mib() -> Tuple[float, float]:
    """Return (current_phys_footprint_mib, lifetime_peak_phys_footprint_mib)."""
    k_mib = 1024.0 * 1024.0
    if _MACH_TASK_SELF is not None and _TASK_INFO is not None:
        buf = ctypes.create_string_buffer(_TASK_VM_INFO_COUNT * 4)
        count = ctypes.c_uint32(_TASK_VM_INFO_COUNT)
        kr = _TASK_INFO(_MACH_TASK_SELF(), _TASK_VM_INFO, buf, ctypes.byref(count))
        if kr == 0:
            cur_bytes = ctypes.c_uint64.from_buffer(buf, _OFF_PHYS_FOOTPRINT).value
            peak_bytes = ctypes.c_uint64.from_buffer(buf, _OFF_LEDGER_PEAK).value
            cur = cur_bytes / k_mib
            peak = max(cur, peak_bytes / k_mib)
            return cur, peak
    # Fallback: ru_maxrss (bytes on macOS, KiB on Linux).
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    mib = rss / k_mib if sys.platform == "darwin" else rss / 1024.0
    return mib, mib


# ---------------------------------------------------------------------------
# 2. Closed Benchmark Specification & Dtype Table
# ---------------------------------------------------------------------------

DTYPE_TABLE = {
    "f32": (mx.float32, 4),
    "f16": (mx.float16, 2),
    "bf16": (mx.bfloat16, 2),
}

SQRT_2_OVER_PI = math.sqrt(2.0 / math.pi)


@dataclasses.dataclass(frozen=True)
class BenchSpec:
    name: str
    kind: str  # dense, geglu, gateup_geglu_fused, softmax, vocab_online
    in_ty: str
    out_ty: str
    M: int
    N: int
    K: int
    variant: str = "spec"  # "spec" (row-major A@B) or "bt_layout" (A@B.T)


@dataclasses.dataclass
class BenchResult:
    spec: BenchSpec
    status: str
    p50_ms: float
    p95_ms: float
    tflops: float
    gbps: float
    mlx_peak_mib: float
    phys_peak_mib: float
    note: str = ""


def percentile(vals: List[float], q: float) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    pos = q * (len(s) - 1)
    lo = int(math.floor(pos))
    hi = min(len(s) - 1, lo + 1)
    frac = pos - lo
    return s[lo] * (1.0 - frac) + s[hi] * frac


def compute_throughput(spec: BenchSpec, p50_ms: float) -> Tuple[float, float]:
    if p50_ms <= 0.0:
        return 0.0, 0.0
    in_b = DTYPE_TABLE[spec.in_ty][1]
    out_b = DTYPE_TABLE[spec.out_ty][1]
    M, N, K = float(spec.M), float(spec.N), float(spec.K)
    flops = 0.0
    nbytes = 0.0
    if spec.kind == "dense":
        flops = 2.0 * M * N * K
        nbytes = (M * K + K * N) * in_b + (M * N) * out_b
    elif spec.kind == "gateup_geglu_fused":
        flops = 4.0 * M * N * K
        nbytes = (M * K + K * 2.0 * N) * in_b + (M * N) * out_b
    elif spec.kind == "geglu":
        nbytes = (M * 2.0 * N) * in_b + (M * N) * out_b
    elif spec.kind == "softmax":
        nbytes = (M * N) * (in_b + out_b)
    elif spec.kind == "vocab_online":
        nbytes = (M * N) * in_b + (3.0 * M) * out_b
    return flops / (p50_ms * 1e9), nbytes / (p50_ms * 1e6)


def is_contraction(kind: str) -> bool:
    return kind in ("dense", "gateup_geglu_fused")


# ---------------------------------------------------------------------------
# 3. Matched MLX Operations
# ---------------------------------------------------------------------------

@mx.compile
def _geglu_compiled(h: mx.array) -> mx.array:
    n = h.shape[-1] // 2
    g = h[:, :n].astype(mx.float32)
    u = h[:, n:].astype(mx.float32)
    t = mx.tanh(SQRT_2_OVER_PI * (g + 0.044715 * (g * g * g)))
    return (0.5 * g * (1.0 + t) * u).astype(h.dtype)


@mx.compile
def _vocab_online_compiled(x: mx.array) -> Tuple[mx.array, mx.array, mx.array]:
    m = mx.max(x, axis=-1)
    z = x - mx.expand_dims(m, axis=-1)
    w = mx.exp(z)
    d = mx.sum(w, axis=-1)
    e = mx.sum(w * z, axis=-1)
    ld = mx.log(d)
    lse = m + ld
    ent = ld - e / d
    return lse, ent, m


def build_benchmark_suite() -> List[BenchSpec]:
    specs: List[BenchSpec] = []

    # Core Gemma/Transformer dense GEMMs (row-major A[M, K] @ B[K, N])
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gemm_256x2816x2816_{dt}", "dense", dt, dt, 256, 2816, 2816))

    # Odd / non-tile-multiple shapes
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gemm_17x35x53_{dt}", "dense", dt, dt, 17, 35, 53))
    specs.append(BenchSpec("gemm_131x705x355_f16", "dense", "f16", "f16", 131, 705, 355))
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gemm_255x2813x2819_{dt}", "dense", dt, dt, 255, 2813, 2819))

    # QKV projection: 256 x 8192 x 2816
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"qkv_256x8192x2816_{dt}", "dense", dt, dt, 256, 8192, 2816))

    # GateUp projection: 256 x 4224 x 2816 + standalone GeGLU 256 x 2112 + end-to-end GateUp+GeGLU
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gateup_256x4224x2816_{dt}", "dense", dt, dt, 256, 4224, 2816))
    specs.append(BenchSpec("geglu_256x2112_f32", "geglu", "f32", "f32", 256, 2112, 4224))
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gateup_geglu_256x2112x2816_{dt}", "gateup_geglu_fused", dt, dt, 256, 2112, 2816))

    # Vocab lm_head: 256 x 262144 x 2816
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"lmhead_256x262144x2816_{dt}", "dense", dt, dt, 256, 262144, 2816))

    # Softmax & Online Vocab (lse, entropy, max)
    specs.append(BenchSpec("softmax_256x262144_f32", "softmax", "f32", "f32", 256, 262144, 0))
    specs.append(BenchSpec("vocab_online_256x262144_f32", "vocab_online", "f32", "f32", 256, 262144, 0))
    specs.append(BenchSpec("vocab_online_17x1027_f32", "vocab_online", "f32", "f32", 17, 1027, 0))

    # Transposed weight layout sensitivity checks: A[M, K] @ B_t[N, K].T
    for dt in ("f32", "f16", "bf16"):
        specs.append(
            BenchSpec(f"gemm_256x2816x2816_{dt}__bt", "dense", dt, dt, 256, 2816, 2816, variant="bt_layout")
        )
    specs.append(
        BenchSpec("lmhead_256x262144x2816_f16__bt", "dense", "f16", "f16", 256, 262144, 2816, variant="bt_layout")
    )

    return specs


def run_one(spec: BenchSpec, warmups: int, runs: int) -> BenchResult:
    gc.collect()
    mx.clear_cache()
    mx.reset_peak_memory()
    mx.random.seed(42)

    in_dt = DTYPE_TABLE[spec.in_ty][0]
    out_dt = DTYPE_TABLE[spec.out_ty][0]
    note_parts: List[str] = []

    if spec.kind == "dense":
        inv_sqrt_k = 1.0 / math.sqrt(max(1, spec.K))
        a = mx.random.uniform(-1.0, 1.0, shape=(spec.M, spec.K), dtype=in_dt)
        if spec.variant == "bt_layout":
            b_t = mx.random.uniform(-inv_sqrt_k, inv_sqrt_k, shape=(spec.N, spec.K), dtype=in_dt)
            mx.eval(a, b_t)
            note_parts.append("layout=A@B.T")

            def op() -> mx.array:
                return mx.matmul(a, b_t.T)
        else:
            b = mx.random.uniform(-inv_sqrt_k, inv_sqrt_k, shape=(spec.K, spec.N), dtype=in_dt)
            mx.eval(a, b)
            note_parts.append("layout=A@B")

            def op() -> mx.array:
                return mx.matmul(a, b)

    elif spec.kind == "geglu":
        h = mx.random.uniform(-3.0, 3.0, shape=(spec.M, 2 * spec.N), dtype=in_dt)
        mx.eval(h)
        note_parts.append("mx.compile")

        def op() -> mx.array:
            return _geglu_compiled(h)

    elif spec.kind == "gateup_geglu_fused":
        inv_sqrt_k = 1.5 / math.sqrt(max(1, spec.K))
        a = mx.random.uniform(-1.5, 1.5, shape=(spec.M, spec.K), dtype=in_dt)
        w = mx.random.uniform(-inv_sqrt_k, inv_sqrt_k, shape=(spec.K, 2 * spec.N), dtype=in_dt)
        mx.eval(a, w)
        note_parts.append("matmul+compiled_geglu")

        def op() -> mx.array:
            h = mx.matmul(a, w)
            return _geglu_compiled(h).astype(out_dt)

    elif spec.kind == "softmax":
        x = mx.random.uniform(-6.0, 6.0, shape=(spec.M, spec.N), dtype=in_dt)
        mx.eval(x)

        def op() -> mx.array:
            return mx.softmax(x, axis=-1)

    elif spec.kind == "vocab_online":
        x = mx.random.uniform(-6.0, 6.0, shape=(spec.M, spec.N), dtype=in_dt)
        mx.eval(x)
        note_parts.append("mx.compile")

        def op() -> Tuple[mx.array, mx.array, mx.array]:
            return _vocab_online_compiled(x)

    else:
        raise ValueError(f"unsupported kind: {spec.kind}")

    # Drop temporary PRNG buffers before measuring the op's own working-set peak
    # (mx.reset_peak_memory resets peak to current active_memory = live inputs).
    mx.clear_cache()
    mx.reset_peak_memory()

    # Correctness / finiteness check before timing.
    first = op()
    if isinstance(first, tuple):
        mx.eval(*first)
        valid = all(bool(mx.all(mx.isfinite(t)).item()) for t in first)
        if valid and spec.kind == "vocab_online":
            lse, ent, row_max = first
            min_ent = float(mx.min(ent).item())
            lse_ge_max = bool(mx.all(lse >= row_max - 1e-4).item())
            if min_ent < -1e-3 or not lse_ge_max:
                valid = False
                note_parts.append(f"invalid_vocab(min_ent={min_ent:.4g})")
    else:
        mx.eval(first)
        valid = bool(mx.all(mx.isfinite(first)).item())
        if valid and spec.kind == "softmax":
            row_sums = mx.sum(first.astype(mx.float32), axis=-1)
            max_sum_err = float(mx.max(mx.abs(row_sums - 1.0)).item())
            if max_sum_err > 1e-3:
                valid = False
                note_parts.append(f"row_sum_err={max_sum_err:.3e}")
    del first

    for _ in range(warmups):
        out = op()
        if isinstance(out, tuple):
            mx.eval(*out)
        else:
            mx.eval(out)
        del out

    times_ms: List[float] = []
    for _ in range(runs):
        t0 = time.perf_counter()
        out = op()
        if isinstance(out, tuple):
            mx.eval(*out)
        else:
            mx.eval(out)
        t1 = time.perf_counter()
        times_ms.append((t1 - t0) * 1000.0)
        del out

    p50 = percentile(times_ms, 0.50)
    p95 = percentile(times_ms, 0.95)
    tflops, gbps = compute_throughput(spec, p50)
    mlx_peak_mib = mx.get_peak_memory() / (1024.0 * 1024.0)
    phys_cur_mib, phys_peak_mib = sample_phys_footprint_mib()
    local_phys = max(phys_cur_mib, mlx_peak_mib)

    # Explicitly release tensors and MLX allocator cache between benchmarks.
    del op
    gc.collect()
    mx.clear_cache()

    return BenchResult(
        spec=spec,
        status="PASS" if valid else "FAIL",
        p50_ms=p50,
        p95_ms=p95,
        tflops=tflops,
        gbps=gbps,
        mlx_peak_mib=mlx_peak_mib,
        phys_peak_mib=local_phys,
        note=";".join(note_parts),
    )


def write_tsv(path: str, results: List[BenchResult]) -> None:
    with open(path, "w", encoding="utf-8") as f:
        f.write(
            "label\tname\tvariant\tkind\tin_ty\tout_ty\tM\tN\tK\tstatus\t"
            "p50_ms\tp95_ms\ttflops\tgbps\tmlx_peak_mib\tpeak_phys_mib\tnote\n"
        )
        for r in results:
            s = r.spec
            f.write(
                f"mlx\t{s.name}\t{s.variant}\t{s.kind}\t{s.in_ty}\t{s.out_ty}\t"
                f"{s.M}\t{s.N}\t{s.K}\t{r.status}\t"
                f"{r.p50_ms:.4f}\t{r.p95_ms:.4f}\t{r.tflops:.4f}\t{r.gbps:.2f}\t"
                f"{r.mlx_peak_mib:.1f}\t{r.phys_peak_mib:.1f}\t{r.note}\n"
            )


def print_report(results: List[BenchResult], warmups: int, runs: int) -> None:
    dev_info = mx.device_info()
    gpu_name = dev_info.get("architecture", str(mx.default_device()))
    print(
        f"\n=== MLX Metal GPU Baseline (mlx {mx.__version__}, {gpu_name}, {mx.default_device()}) "
        f"| warmups={warmups} runs={runs} ==="
    )
    print(
        f"{'name':<36} {'kind':<20} {'types':<12} {'MxNxK':<18} {'var':<10} "
        f"{'status':<7} {'p50_ms':>9} {'p95_ms':>9} {'perf':>11} {'mlxMiB':>8} {'physMiB':>8}"
    )
    print("-" * 160)

    by_key = {}
    for r in results:
        s = r.spec
        by_key[(s.kind, s.in_ty, s.out_ty, s.M, s.N, s.K, s.variant)] = r
        types = f"{s.in_ty}->{s.out_ty}"
        shape = f"{s.M}x{s.N}x{s.K}"
        perf = f"{r.tflops:.2f} TF" if is_contraction(s.kind) else f"{r.gbps:.1f} GB"
        print(
            f"{s.name:<36} {s.kind:<20} {types:<12} {shape:<18} {s.variant:<10} "
            f"{r.status:<7} {r.p50_ms:9.3f} {r.p95_ms:9.3f} {perf:>11} "
            f"{r.mlx_peak_mib:8.1f} {r.phys_peak_mib:8.1f}  [{r.note}]"
        )

    print("-" * 160)
    # Report A@B vs A@B.T layout sensitivity explicitly.
    bt_notes: List[str] = []
    for r in results:
        if r.spec.variant != "bt_layout":
            continue
        s = r.spec
        rm = by_key.get((s.kind, s.in_ty, s.out_ty, s.M, s.N, s.K, "spec"))
        if rm and rm.p50_ms > 0.0 and r.p50_ms > 0.0:
            ratio = rm.p50_ms / r.p50_ms
            bt_notes.append(
                f"{s.M}x{s.N}x{s.K} {s.in_ty}: A@B={rm.p50_ms:.3f}ms ({rm.tflops:.2f} TF) "
                f"vs A@B.T={r.p50_ms:.3f}ms ({r.tflops:.2f} TF) [{ratio:.2f}x]"
            )
    if bt_notes:
        print("Layout note (row-major A@B vs transposed A@B.T):")
        for line in bt_notes:
            print(f"  - {line}")

    cur_mib, peak_mib = sample_phys_footprint_mib()
    n_pass = sum(1 for r in results if r.status == "PASS")
    n_fail = len(results) - n_pass
    print(
        f"Summary [mlx]: PASS={n_pass} FAIL={n_fail} "
        f"| process_peak_phys_footprint={peak_mib:.1f} MiB (cur={cur_mib:.1f} MiB)"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Matched MLX Metal GPU contraction baseline.")
    parser.add_argument("--tsv-out", type=str, default=None, help="Output TSV file path.")
    parser.add_argument("--warmups", type=int, default=10, help="Warmup iterations per op.")
    parser.add_argument("--runs", type=int, default=50, help="Timed iterations per op.")
    args = parser.parse_args()

    dev = mx.default_device()
    if dev.type != mx.DeviceType.gpu:
        print(
            f"mlx_baseline.py: fatal: expected MLX GPU device, got {dev} on {platform.platform()}",
            file=sys.stderr,
        )
        return 2

    specs = build_benchmark_suite()
    results: List[BenchResult] = []
    # Prime Metal command queue once so the first benchmark's warmup doesn't absorb init latency.
    _prime = mx.matmul(mx.ones((64, 64), dtype=mx.float32), mx.ones((64, 64), dtype=mx.float32))
    mx.eval(_prime)
    del _prime
    gc.collect()
    mx.clear_cache()

    for spec in specs:
        results.append(run_one(spec, args.warmups, args.runs))
        # Release all local tensors from run_one before clearing MLX's Metal cache.
        gc.collect()
        mx.clear_cache()

    print_report(results, args.warmups, args.runs)
    if args.tsv_out:
        write_tsv(args.tsv_out, results)

    return 0 if all(r.status == "PASS" for r in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
