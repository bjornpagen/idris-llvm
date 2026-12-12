#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Matched Apple Silicon MLX Metal GPU baseline for metal_contractions.

Runs all matched contraction (row-major A[M, K] @ B[K, N] and transposed-B
A[M, K] @ B_t[N, K].T), GeGLU, fused GateUp+GeGLU (row-major and transposed-B),
online Softmax, 1-pass Vocab (lse, entropy, max), fused Vocab LM-head + softcap
+ online (lse, entropy, max, argmax), sparse top-64 continuous embedding
gather-reduce, and row-wise Sum shapes on MLX's Metal GPU device, plus a layout
sensitivity check comparing A @ B vs A @ B.T.
"""

from __future__ import annotations

import argparse
import ctypes
import dataclasses
from enum import Enum
import gc
import math
import platform
import resource
import sys
import time
from typing import Any, Callable, Dict, List, Optional, Tuple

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
VOCAB_SOFTCAP = 30.0
VOCAB_INV_TEMP = 1.25  # 1 / 0.8: non-unit scale so MLX does not constant-fold the multiply away
SC_VOCAB_SIZE = 262144


class BenchKind(Enum):
    DENSE = "dense"
    DENSE_BT = "dense_bt"
    GEGLU = "geglu"
    GATEUP_GEGLU_FUSED = "gateup_geglu_fused"
    GATEUP_GEGLU_FUSED_BT = "gateup_geglu_fused_bt"
    SOFTMAX = "softmax"
    VOCAB_ONLINE = "vocab_online"
    VOCAB_FUSED_ONLINE = "vocab_fused_online"
    SC_SPARSE_TOP64 = "sc_sparse_top64"
    ROW_SUM = "row_sum"


@dataclasses.dataclass(frozen=True)
class BenchSpec:
    name: str
    kind: BenchKind
    in_ty: str
    out_ty: str
    M: int
    N: int
    K: int
    variant: str = "spec"  # "spec" (matched baseline) or "bt_layout" (layout sensitivity check)


@dataclasses.dataclass(frozen=True)
class PreparedOp:
    run: Callable[[], Tuple[mx.array, ...]]
    check: Callable[[Tuple[mx.array, ...]], Optional[str]]
    note: str = ""


@dataclasses.dataclass(frozen=True)
class OpKind:
    is_contraction: bool
    flops_and_bytes: Callable[[BenchSpec, int, int], Tuple[float, float]]
    prepare: Callable[[BenchSpec, Any, Any], PreparedOp]
    row_major_pair: Optional[BenchKind] = None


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


# ---------------------------------------------------------------------------
# 3. Matched MLX Operations (Closed Table Driven by BenchKind)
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


@mx.compile
def _vocab_softcap_compiled(x: mx.array) -> mx.array:
    # Upcast to f32 before temperature scale, softcap, and online vocab reduction
    # so f16 sum(exp(z)) over N=262144 cannot overflow float16's 65504 ceiling.
    z = x.astype(mx.float32) * VOCAB_INV_TEMP
    return VOCAB_SOFTCAP * mx.tanh(z / VOCAB_SOFTCAP)


def _check_ok(_outs: Tuple[mx.array, ...]) -> Optional[str]:
    return None


def _check_softmax(outs: Tuple[mx.array, ...]) -> Optional[str]:
    row_sums = mx.sum(outs[0].astype(mx.float32), axis=-1)
    max_sum_err = float(mx.max(mx.abs(row_sums - 1.0)).item())
    if max_sum_err > 1e-3:
        return f"row_sum_err={max_sum_err:.3e}"
    return None


def _check_vocab_online(outs: Tuple[mx.array, ...]) -> Optional[str]:
    lse, ent, row_max = outs
    min_ent = float(mx.min(ent).item())
    lse_ge_max = bool(mx.all(lse >= row_max - 1e-4).item())
    if min_ent < -1e-3 or not lse_ge_max:
        return f"invalid_vocab(min_ent={min_ent:.4g})"
    return None


def _prepare_dense(spec: BenchSpec, in_dt: Any, _out_dt: Any) -> PreparedOp:
    inv_sqrt_k = 1.0 / math.sqrt(max(1, spec.K))
    a = mx.random.uniform(-1.0, 1.0, shape=(spec.M, spec.K), dtype=in_dt)
    b = mx.random.uniform(-inv_sqrt_k, inv_sqrt_k, shape=(spec.K, spec.N), dtype=in_dt)
    mx.eval(a, b)
    return PreparedOp(lambda: (mx.matmul(a, b),), _check_ok, "layout=A@B")


def _prepare_dense_bt(spec: BenchSpec, in_dt: Any, _out_dt: Any) -> PreparedOp:
    inv_sqrt_k = 1.0 / math.sqrt(max(1, spec.K))
    a = mx.random.uniform(-1.0, 1.0, shape=(spec.M, spec.K), dtype=in_dt)
    b_t = mx.random.uniform(-inv_sqrt_k, inv_sqrt_k, shape=(spec.N, spec.K), dtype=in_dt)
    mx.eval(a, b_t)
    return PreparedOp(lambda: (mx.matmul(a, b_t.T),), _check_ok, "layout=A@B.T")


def _prepare_geglu(spec: BenchSpec, in_dt: Any, _out_dt: Any) -> PreparedOp:
    h = mx.random.uniform(-3.0, 3.0, shape=(spec.M, 2 * spec.N), dtype=in_dt)
    mx.eval(h)
    return PreparedOp(lambda: (_geglu_compiled(h),), _check_ok, "mx.compile")


def _prepare_gateup_geglu_fused(spec: BenchSpec, in_dt: Any, out_dt: Any) -> PreparedOp:
    inv_sqrt_k = 1.5 / math.sqrt(max(1, spec.K))
    a = mx.random.uniform(-1.5, 1.5, shape=(spec.M, spec.K), dtype=in_dt)
    w = mx.random.uniform(-inv_sqrt_k, inv_sqrt_k, shape=(spec.K, 2 * spec.N), dtype=in_dt)
    mx.eval(a, w)
    return PreparedOp(
        lambda: (_geglu_compiled(mx.matmul(a, w)).astype(out_dt),),
        _check_ok,
        "matmul+compiled_geglu",
    )


def _prepare_gateup_geglu_fused_bt(spec: BenchSpec, in_dt: Any, out_dt: Any) -> PreparedOp:
    inv_sqrt_k = 1.5 / math.sqrt(max(1, spec.K))
    a = mx.random.uniform(-1.5, 1.5, shape=(spec.M, spec.K), dtype=in_dt)
    w_t = mx.random.uniform(-inv_sqrt_k, inv_sqrt_k, shape=(2 * spec.N, spec.K), dtype=in_dt)
    mx.eval(a, w_t)
    return PreparedOp(
        lambda: (_geglu_compiled(mx.matmul(a, w_t.T)).astype(out_dt),),
        _check_ok,
        "matmul_bt+compiled_geglu",
    )


def _prepare_softmax(spec: BenchSpec, in_dt: Any, _out_dt: Any) -> PreparedOp:
    x = mx.random.uniform(-6.0, 6.0, shape=(spec.M, spec.N), dtype=in_dt)
    mx.eval(x)
    return PreparedOp(lambda: (mx.softmax(x, axis=-1),), _check_softmax)


def _prepare_vocab_online(spec: BenchSpec, in_dt: Any, _out_dt: Any) -> PreparedOp:
    x = mx.random.uniform(-6.0, 6.0, shape=(spec.M, spec.N), dtype=in_dt)
    mx.eval(x)
    return PreparedOp(lambda: _vocab_online_compiled(x), _check_vocab_online, "mx.compile")


def _prepare_vocab_fused_online(spec: BenchSpec, in_dt: Any, _out_dt: Any) -> PreparedOp:
    inv_sqrt_k = 1.0 / math.sqrt(max(1, spec.K))
    a = mx.random.uniform(-1.0, 1.0, shape=(spec.M, spec.K), dtype=in_dt)
    w = mx.random.uniform(-inv_sqrt_k, inv_sqrt_k, shape=(spec.K, spec.N), dtype=in_dt)
    mx.eval(a, w)
    expected_shape = (spec.M,)

    def _run() -> Tuple[mx.array, ...]:
        z = _vocab_softcap_compiled(mx.matmul(a, w))
        lse, ent, row_max = _vocab_online_compiled(z)
        argmax = mx.argmax(z, axis=-1)
        return lse, ent, row_max, argmax

    def _check(outs: Tuple[mx.array, ...]) -> Optional[str]:
        err = _check_vocab_online(outs[:3])
        if err is not None:
            return err
        if any(t.shape != expected_shape for t in outs):
            return f"unexpected_shape({tuple(t.shape for t in outs)})"
        row_max, argmax = outs[2], outs[3]
        max_abs_m = float(mx.max(mx.abs(row_max)).item())
        if max_abs_m > VOCAB_SOFTCAP + 1e-3:
            return f"softcap_exceeded(max_abs={max_abs_m:.4g})"
        max_idx = int(mx.max(argmax).item())
        if max_idx >= spec.N:
            return f"argmax_oob({max_idx}>={spec.N})"
        return None

    return PreparedOp(_run, _check, "matmul+compiled_softcap_vocab+argmax")


def _prepare_sc_sparse_top64(spec: BenchSpec, in_dt: Any, out_dt: Any) -> PreparedOp:
    emb = mx.random.uniform(-1.0, 1.0, shape=(SC_VOCAB_SIZE, spec.N), dtype=in_dt)
    idx = mx.random.randint(0, SC_VOCAB_SIZE, shape=(spec.M, spec.K), dtype=mx.uint32)
    prob = mx.softmax(
        mx.random.uniform(-3.0, 3.0, shape=(spec.M, spec.K), dtype=mx.float32),
        axis=-1,
    )
    mx.eval(emb, idx, prob)
    expected_shape = (spec.M, spec.N)

    def _check(outs: Tuple[mx.array, ...]) -> Optional[str]:
        if outs[0].shape != expected_shape:
            return f"unexpected_shape({outs[0].shape})"
        if outs[0].dtype != out_dt:
            return f"unexpected_dtype({outs[0].dtype})"
        return None

    return PreparedOp(
        lambda: (mx.sum(mx.take(emb, idx, axis=0).astype(mx.float32) * prob[..., None], axis=1),),
        _check,
        "take+weighted_sum",
    )


def _prepare_row_sum(spec: BenchSpec, in_dt: Any, _out_dt: Any) -> PreparedOp:
    x = mx.random.uniform(-6.0, 6.0, shape=(spec.M, spec.N), dtype=in_dt)
    mx.eval(x)
    expected_shape = (spec.M,)

    def _check_row_sum(outs: Tuple[mx.array, ...]) -> Optional[str]:
        if outs[0].shape != expected_shape:
            return f"unexpected_shape({outs[0].shape})"
        return None

    return PreparedOp(lambda: (mx.sum(x, axis=-1),), _check_row_sum)


OP_TABLE: Dict[BenchKind, OpKind] = {
    BenchKind.DENSE: OpKind(
        is_contraction=True,
        flops_and_bytes=lambda s, ib, ob: (
            2.0 * s.M * s.N * s.K,
            float((s.M * s.K + s.K * s.N) * ib + (s.M * s.N) * ob),
        ),
        prepare=_prepare_dense,
    ),
    BenchKind.DENSE_BT: OpKind(
        is_contraction=True,
        flops_and_bytes=lambda s, ib, ob: (
            2.0 * s.M * s.N * s.K,
            float((s.M * s.K + s.N * s.K) * ib + (s.M * s.N) * ob),
        ),
        prepare=_prepare_dense_bt,
        row_major_pair=BenchKind.DENSE,
    ),
    BenchKind.GATEUP_GEGLU_FUSED: OpKind(
        is_contraction=True,
        flops_and_bytes=lambda s, ib, ob: (
            4.0 * s.M * s.N * s.K,
            float((s.M * s.K + s.K * 2 * s.N) * ib + (s.M * s.N) * ob),
        ),
        prepare=_prepare_gateup_geglu_fused,
    ),
    BenchKind.GATEUP_GEGLU_FUSED_BT: OpKind(
        is_contraction=True,
        flops_and_bytes=lambda s, ib, ob: (
            4.0 * s.M * s.N * s.K,
            float((s.M * s.K + 2 * s.N * s.K) * ib + (s.M * s.N) * ob),
        ),
        prepare=_prepare_gateup_geglu_fused_bt,
        row_major_pair=BenchKind.GATEUP_GEGLU_FUSED,
    ),
    BenchKind.GEGLU: OpKind(
        is_contraction=False,
        flops_and_bytes=lambda s, ib, ob: (
            0.0,
            float((s.M * 2 * s.N) * ib + (s.M * s.N) * ob),
        ),
        prepare=_prepare_geglu,
    ),
    BenchKind.SOFTMAX: OpKind(
        is_contraction=False,
        flops_and_bytes=lambda s, ib, ob: (
            0.0,
            float((s.M * s.N) * (ib + ob)),
        ),
        prepare=_prepare_softmax,
    ),
    BenchKind.VOCAB_ONLINE: OpKind(
        is_contraction=False,
        flops_and_bytes=lambda s, ib, ob: (
            0.0,
            float((s.M * s.N) * ib + (3 * s.M) * ob),
        ),
        prepare=_prepare_vocab_online,
    ),
    BenchKind.VOCAB_FUSED_ONLINE: OpKind(
        is_contraction=True,
        flops_and_bytes=lambda s, ib, _ob: (
            2.0 * s.M * s.N * s.K,
            float((s.M * s.K + s.K * s.N) * ib + 4 * s.M * 4),
        ),
        prepare=_prepare_vocab_fused_online,
    ),
    BenchKind.SC_SPARSE_TOP64: OpKind(
        is_contraction=False,
        flops_and_bytes=lambda s, ib, ob: (
            0.0,
            float((s.M * s.K * s.N) * ib + (s.M * s.N) * ob),
        ),
        prepare=_prepare_sc_sparse_top64,
    ),
    BenchKind.ROW_SUM: OpKind(
        is_contraction=False,
        flops_and_bytes=lambda s, ib, _ob: (
            0.0,
            float((s.M * s.N + s.M) * ib),
        ),
        prepare=_prepare_row_sum,
    ),
}

assert OP_TABLE.keys() == set(BenchKind), "OP_TABLE must cover every BenchKind"


def compute_throughput(spec: BenchSpec, p50_ms: float) -> Tuple[float, float]:
    if p50_ms <= 0.0:
        return 0.0, 0.0
    in_b = DTYPE_TABLE[spec.in_ty][1]
    out_b = DTYPE_TABLE[spec.out_ty][1]
    flops, nbytes = OP_TABLE[spec.kind].flops_and_bytes(spec, in_b, out_b)
    return flops / (p50_ms * 1e9), nbytes / (p50_ms * 1e6)


def build_benchmark_suite() -> List[BenchSpec]:
    specs: List[BenchSpec] = []

    # Core Gemma/Transformer dense GEMMs (row-major A[M, K] @ B[K, N])
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gemm_256x2816x2816_{dt}", BenchKind.DENSE, dt, dt, 256, 2816, 2816))

    # Odd / non-tile-multiple shapes
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gemm_17x35x53_{dt}", BenchKind.DENSE, dt, dt, 17, 35, 53))
    specs.append(BenchSpec("gemm_131x705x355_f16", BenchKind.DENSE, "f16", "f16", 131, 705, 355))
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gemm_255x2813x2819_{dt}", BenchKind.DENSE, dt, dt, 255, 2813, 2819))

    # QKV projection: 256 x 8192 x 2816
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"qkv_256x8192x2816_{dt}", BenchKind.DENSE, dt, dt, 256, 8192, 2816))

    # GateUp projection: 256 x 4224 x 2816 + standalone GeGLU 256 x 2112 + end-to-end GateUp+GeGLU
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"gateup_256x4224x2816_{dt}", BenchKind.DENSE, dt, dt, 256, 4224, 2816))
    specs.append(BenchSpec("geglu_256x2112_f32", BenchKind.GEGLU, "f32", "f32", 256, 2112, 4224))
    for dt in ("f32", "f16", "bf16"):
        specs.append(
            BenchSpec(f"gateup_geglu_256x2112x2816_{dt}", BenchKind.GATEUP_GEGLU_FUSED, dt, dt, 256, 2112, 2816)
        )
    specs.append(BenchSpec("gateup_geglu_17x35x53_f32", BenchKind.GATEUP_GEGLU_FUSED, "f32", "f32", 17, 35, 53))

    # Vocab lm_head: 256 x 262144 x 2816
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"lmhead_256x262144x2816_{dt}", BenchKind.DENSE, dt, dt, 256, 262144, 2816))

    # Matched transposed-B (A[M, K] @ B_t[N, K].T) contractions and fused GateUp+GeGLU
    for dt in ("f32", "f16", "bf16"):
        specs.append(BenchSpec(f"dense_bt_256x2816x2816_{dt}", BenchKind.DENSE_BT, dt, dt, 256, 2816, 2816))
    specs.append(BenchSpec("dense_bt_17x35x53_f16", BenchKind.DENSE_BT, "f16", "f16", 17, 35, 53))
    specs.append(BenchSpec("lmhead_bt_256x262144x2816_f16", BenchKind.DENSE_BT, "f16", "f16", 256, 262144, 2816))
    specs.append(
        BenchSpec("gateup_geglu_bt_256x2112x2816_f16", BenchKind.GATEUP_GEGLU_FUSED_BT, "f16", "f16", 256, 2112, 2816)
    )

    # Softmax, Online Vocab (lse, entropy, max), and Row-wise Sum
    row_reduction_shapes = (
        (256, 262144),
        (1, 262144),
        (17, 1027),
        (255, 1027),
        (257, 4099),
    )
    for m, n in row_reduction_shapes:
        specs.append(BenchSpec(f"softmax_{m}x{n}_f32", BenchKind.SOFTMAX, "f32", "f32", m, n, 0))
    for m, n in row_reduction_shapes:
        specs.append(BenchSpec(f"vocab_online_{m}x{n}_f32", BenchKind.VOCAB_ONLINE, "f32", "f32", m, n, 0))
    for m, n in ((17, 1027), (257, 4099)):
        specs.append(BenchSpec(f"row_sum_{m}x{n}_f32", BenchKind.ROW_SUM, "f32", "f32", m, n, 0))

    # Fused Vocab LM-head + softcap + online (lse, entropy, max, argmax)
    for dt in ("f16", "bf16"):
        specs.append(
            BenchSpec(
                f"vocab_fused_online_256x262144x2816_{dt}",
                BenchKind.VOCAB_FUSED_ONLINE,
                dt,
                "f32",
                256,
                262144,
                2816,
            )
        )
    specs.append(
        BenchSpec(
            "vocab_fused_online_17x4099x53_f32",
            BenchKind.VOCAB_FUSED_ONLINE,
            "f32",
            "f32",
            17,
            4099,
            53,
        )
    )

    # Sparse top-64 continuous embedding gather-reduce (idx[M, 64], prob[M, 64], emb[262144, N])
    specs.append(
        BenchSpec(
            "sc_sparse_top64_256x2816_f16",
            BenchKind.SC_SPARSE_TOP64,
            "f16",
            "f32",
            256,
            2816,
            64,
        )
    )

    # Transposed weight layout sensitivity checks: A[M, K] @ B_t[N, K].T
    for dt in ("f32", "f16", "bf16"):
        specs.append(
            BenchSpec(
                f"gemm_256x2816x2816_{dt}__bt", BenchKind.DENSE_BT, dt, dt, 256, 2816, 2816, variant="bt_layout"
            )
        )
    specs.append(
        BenchSpec(
            "lmhead_256x262144x2816_f16__bt", BenchKind.DENSE_BT, "f16", "f16", 256, 262144, 2816, variant="bt_layout"
        )
    )

    return specs


def run_one(spec: BenchSpec, warmups: int, runs: int) -> BenchResult:
    gc.collect()
    mx.clear_cache()
    mx.reset_peak_memory()
    mx.random.seed(42)

    in_dt = DTYPE_TABLE[spec.in_ty][0]
    out_dt = DTYPE_TABLE[spec.out_ty][0]
    prepared = OP_TABLE[spec.kind].prepare(spec, in_dt, out_dt)
    note_parts: List[str] = [prepared.note] if prepared.note else []

    # Drop temporary PRNG buffers before measuring the op's own working-set peak
    # (mx.reset_peak_memory resets peak to current active_memory = live inputs).
    mx.clear_cache()
    mx.reset_peak_memory()

    # Correctness / finiteness check before timing.
    first = prepared.run()
    mx.eval(*first)
    valid = all(bool(mx.all(mx.isfinite(t)).item()) for t in first)
    if valid:
        err = prepared.check(first)
        if err is not None:
            valid = False
            note_parts.append(err)
    del first

    for _ in range(warmups):
        out = prepared.run()
        mx.eval(*out)
        del out

    times_ms: List[float] = []
    for _ in range(runs):
        t0 = time.perf_counter()
        out = prepared.run()
        mx.eval(*out)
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
    del prepared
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
                f"mlx\t{s.name}\t{s.variant}\t{s.kind.value}\t{s.in_ty}\t{s.out_ty}\t"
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
    w_name = max(36, max((len(r.spec.name) for r in results), default=0))
    sep = "-" * (126 + w_name)
    print(
        f"{'name':<{w_name}} {'kind':<22} {'types':<12} {'MxNxK':<18} {'var':<10} "
        f"{'status':<7} {'p50_ms':>9} {'p95_ms':>9} {'perf':>11} {'mlxMiB':>8} {'physMiB':>8}"
    )
    print(sep)

    by_key = {}
    for r in results:
        s = r.spec
        by_key[(s.kind, s.in_ty, s.out_ty, s.M, s.N, s.K, s.variant)] = r
        types = f"{s.in_ty}->{s.out_ty}"
        shape = f"{s.M}x{s.N}x{s.K}"
        perf = f"{r.tflops:.2f} TF" if OP_TABLE[s.kind].is_contraction else f"{r.gbps:.1f} GB"
        print(
            f"{s.name:<{w_name}} {s.kind.value:<22} {types:<12} {shape:<18} {s.variant:<10} "
            f"{r.status:<7} {r.p50_ms:9.3f} {r.p95_ms:9.3f} {perf:>11} "
            f"{r.mlx_peak_mib:8.1f} {r.phys_peak_mib:8.1f}  [{r.note}]"
        )

    print(sep)
    # Report A@B vs A@B.T layout sensitivity explicitly.
    bt_notes: List[str] = []
    for r in results:
        if r.spec.variant != "bt_layout":
            continue
        s = r.spec
        base_kind = OP_TABLE[s.kind].row_major_pair
        if base_kind is None:
            continue
        rm = by_key.get((base_kind, s.in_ty, s.out_ty, s.M, s.N, s.K, "spec"))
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
