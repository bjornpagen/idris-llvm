#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Deterministic Multi-Core DAG Wave Builder for Idris 2 `.ipkg` packages.

Implements the exact `Core.ParallelCheck` topological wave peeling and LPT
(Longest-Processing-Time-First) work-stealing scheduling algorithm:
  1. Parse `.ipkg` package metadata and `.idr` source imports at the boundary.
  2. Build a canonically ordered `UnitGraph` (sorted by module name, integer
     slots `0..n-1`, rejecting duplicates and self-dependencies).
  3. Peel topological waves (`0` cycles verified) and assign deterministic LPT
     worker buckets (LOC descending, canonical slot tie-breaking).
  4. Verify `WaveCertificate` (`0` missing/duplicate units, `0` intra-wave
     conflicts, `0` backward edges, exact bucket partition) before dispatch.
  5. Dispatch up to `P` concurrent `idris2 --check` (or `idris-llvm-front`)
     workers per wave in LPT order, producing byte-identical `.ttc` output
     independent of worker count (`--jobs 1` == `--jobs N`).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import os
import platform
import re
import shlex
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Optional


class DriverKind(Enum):
    IDRIS2 = "idris2"
    FRONT = "front"


class GraphError(Exception):
    """Raised on duplicate modules, self-dependencies, or dependency cycles."""


class WaveVerificationError(Exception):
    """Raised if any wave independence or bucket-partition invariant fails."""


@dataclass(frozen=True)
class PackageSpec:
    name: str
    pkg_dir: Path
    source_dir: Path
    build_dir: Path
    depends: tuple[str, ...]
    opts: tuple[str, ...]
    modules: tuple[str, ...]


@dataclass(frozen=True)
class RawUnit:
    name: str
    path: Path
    cost: int
    deps: tuple[str, ...]


@dataclass(frozen=True)
class CheckUnit:
    slot: int
    name: str
    path: Path
    cost: int
    deps: tuple[int, ...]


@dataclass(frozen=True)
class UnitGraph:
    units: tuple[CheckUnit, ...]


@dataclass(frozen=True)
class WorkerBucket:
    worker_idx: int
    load: int
    tasks: tuple[int, ...]


@dataclass(frozen=True)
class Wave:
    wave_idx: int
    wave_work: int
    critical_cost: int
    makespan: int
    units: tuple[int, ...]
    lpt_order: tuple[int, ...]
    buckets: tuple[WorkerBucket, ...]


@dataclass(frozen=True)
class ParallelPlan:
    jobs: int
    phase1_order: tuple[int, ...]
    waves: tuple[Wave, ...]
    total_work: int
    critical_path: int
    scheduled_span: int


@dataclass(frozen=True)
class WaveCertificate:
    unit_count: int
    wave_count: int
    max_width: int


@dataclass(frozen=True)
class TaskOutcome:
    slot: int
    name: str
    elapsed_s: float
    returncode: int
    stderr: str


@dataclass(frozen=True)
class BuildReport:
    jobs: int
    build_dir: Path
    elapsed_s: float
    plan: ParallelPlan
    cert: WaveCertificate
    manifest: dict[str, str]
    root_sha256: str


# ---------------------------------------------------------------------------
# Host P-core detection and toolchain environment
# ---------------------------------------------------------------------------


def detect_p_cores() -> int:
    """Return host performance cores on Apple Silicon, online CPUs on POSIX (>= 1)."""
    if platform.system() == "Darwin":
        for key in ("hw.perflevel0.physicalcpu", "hw.physicalcpu", "hw.ncpu"):
            try:
                out = subprocess.check_output(
                    ["sysctl", "-n", key], text=True, stderr=subprocess.DEVNULL
                ).strip()
                val = int(out)
                if val > 0:
                    return val
            except (OSError, ValueError, subprocess.SubprocessError):
                pass
    return max(1, os.cpu_count() or 1)


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def default_compiler(driver: DriverKind) -> Path:
    root = repo_root()
    if driver == DriverKind.IDRIS2:
        return root / ".toolchain" / "idris2" / "bin" / "idris2"
    return root / "compiler" / "front" / "build" / "exec" / "idris-llvm-front"


def build_host_env(root: Path, extra_pkg_paths: tuple[str, ...] = ()) -> dict[str, str]:
    """Populate pinned Idris 2 toolchain environment matching Makefile IDRIS_HOST_ENV."""
    env = os.environ.copy()
    chez_bin = root / ".toolchain" / "chez" / "bin"
    idris_root = root / ".toolchain" / "idris2" / "idris2-0.8.0"
    host_prefix = root / "build" / "idris2-host"

    env.setdefault("CHEZ", str(chez_bin / "scheme"))
    if chez_bin.is_dir():
        cur_path = env.get("PATH", "")
        if str(chez_bin) not in cur_path.split(os.pathsep):
            env["PATH"] = f"{chez_bin}{os.pathsep}{cur_path}" if cur_path else str(chez_bin)
    env.setdefault("IDRIS2_PREFIX", str(host_prefix))
    env.setdefault("IDRIS2_DATA", str(idris_root / "support"))
    env.setdefault("IDRIS2_LIBS", str(idris_root / "lib"))
    default_pkg_path = f"{host_prefix / 'idris2-0.8.0'}:{idris_root}"
    pkg_path = env.get("IDRIS2_PACKAGE_PATH", default_pkg_path)
    if extra_pkg_paths:
        pkg_path = ":".join((*extra_pkg_paths, pkg_path))
    env["IDRIS2_PACKAGE_PATH"] = pkg_path
    return env


# ---------------------------------------------------------------------------
# Boundary parsers: `.ipkg` and Idris 2 `.idr` source imports
# ---------------------------------------------------------------------------

_FIELD_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*)$")
_BARE_KEY_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)\s*$")
_MOD_RE = re.compile(r"^module\s+([A-Za-z][A-Za-z0-9_.]*)\b")
_IMP_RE = re.compile(r"^import\s+(?:public\s+)?([A-Za-z][A-Za-z0-9_.]*)\b")


def _strip_ipkg_comment(line: str) -> str:
    in_str = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if ch == '"' and (i == 0 or line[i - 1] != "\\"):
            in_str = not in_str
        elif not in_str and ch == "-" and i + 1 < n and line[i + 1] == "-":
            return line[:i]
        i += 1
    return line


def _unquote(val: str) -> str:
    v = val.strip()
    if len(v) >= 2 and v[0] == '"' and v[-1] == '"':
        return v[1:-1]
    return v


def _parse_csv_items(raw: str) -> list[str]:
    out: list[str] = []
    for part in raw.split(","):
        tok = part.strip()
        if tok:
            out.append(tok)
    return out


def parse_ipkg(ipkg_path: Path) -> PackageSpec:
    """Parse an Idris 2 `.ipkg` file once at the boundary into `PackageSpec`."""
    ipkg_path = ipkg_path.resolve()
    text = ipkg_path.read_text(encoding="utf-8")
    pkg_dir = ipkg_path.parent

    name = ""
    fields: dict[str, list[str]] = {}
    cur_key: Optional[str] = None

    for raw_line in text.splitlines():
        line = _strip_ipkg_comment(raw_line).rstrip()
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("package ") and not line[0].isspace():
            name = stripped.split(None, 1)[1].strip()
            cur_key = None
            continue
        if not line[0].isspace():
            m = _FIELD_RE.match(stripped)
            if m:
                cur_key = m.group(1)
                fields[cur_key] = [m.group(2).strip()] if m.group(2).strip() else []
                continue
            m_bare = _BARE_KEY_RE.match(stripped)
            if m_bare:
                cur_key = m_bare.group(1)
                fields[cur_key] = []
                continue
        if cur_key is not None:
            cont = stripped
            if cont.startswith("="):
                cont = cont[1:].strip()
            if cont:
                fields[cur_key].append(cont)

    if not name:
        raise ValueError(f"{ipkg_path}: missing `package <name>` declaration")

    sourcedir_rel = _unquote(" ".join(fields.get("sourcedir", ["."])))
    builddir_rel = _unquote(" ".join(fields.get("builddir", ["build"])))
    source_dir = (pkg_dir / sourcedir_rel).resolve()
    build_dir = (pkg_dir / builddir_rel).resolve()

    depends_raw = " ".join(fields.get("depends", []))
    depends: list[str] = []
    for item in _parse_csv_items(depends_raw):
        # Strip optional version bounds such as `base >= 0.6.0`.
        pkg_tok = item.split()[0]
        if pkg_tok and pkg_tok not in depends:
            depends.append(pkg_tok)

    opts_raw = _unquote(" ".join(fields.get("opts", [])))
    opts = tuple(shlex.split(opts_raw)) if opts_raw else ()

    modules_raw = " ".join(fields.get("modules", []))
    modules = tuple(_parse_csv_items(modules_raw))
    if not modules:
        raise ValueError(f"{ipkg_path}: no modules listed")

    return PackageSpec(
        name=name,
        pkg_dir=pkg_dir,
        source_dir=source_dir,
        build_dir=build_dir,
        depends=tuple(depends),
        opts=opts,
        modules=modules,
    )


def strip_idris_comments(src: str) -> str:
    """Strip nested `{- ... -}` block comments and `--` line comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    in_char = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "{" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "}":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if in_char:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == "'":
                in_char = False
            i += 1
            continue
        if ch == "{" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'":
            in_char = True
            out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def parse_module_source(src: str) -> tuple[Optional[str], tuple[str, ...], int]:
    """Extract `(module_name, imported_modules, loc_cost)` from Idris 2 source."""
    loc = max(1, len(src.splitlines()))
    cleaned = strip_idris_comments(src)
    mod_name: Optional[str] = None
    imports: list[str] = []
    for raw_line in cleaned.splitlines():
        if not raw_line or raw_line[0].isspace():
            continue
        if mod_name is None:
            m_mod = _MOD_RE.match(raw_line)
            if m_mod:
                mod_name = m_mod.group(1)
                continue
        m_imp = _IMP_RE.match(raw_line)
        if m_imp:
            imports.append(m_imp.group(1))
    return mod_name, tuple(imports), loc


def module_to_path(source_dir: Path, mod_name: str) -> Path:
    parts = mod_name.split(".")
    return source_dir.joinpath(*parts[:-1], f"{parts[-1]}.idr")


def load_raw_units(pkg: PackageSpec, modules: tuple[str, ...]) -> list[RawUnit]:
    units: list[RawUnit] = []
    for mod in modules:
        path = module_to_path(pkg.source_dir, mod)
        if not path.is_file():
            raise FileNotFoundError(f"module {mod} not found at {path}")
        src = path.read_text(encoding="utf-8")
        declared, imps, loc = parse_module_source(src)
        if declared is not None and declared != mod:
            raise GraphError(f"{path}: module name `{declared}` != expected `{mod}`")
        units.append(RawUnit(name=mod, path=path, cost=loc, deps=imps))
    return units


# ---------------------------------------------------------------------------
# Exact `Core.ParallelCheck` canonical graph, wave peeling, LPT & verifier
# ---------------------------------------------------------------------------


def build_unit_graph(raw: list[RawUnit]) -> UnitGraph:
    """Parse raw units once into canonical name-sorted `UnitGraph` with `0..n-1` slots."""
    sorted_raw = sorted(raw, key=lambda u: u.name)
    for i in range(1, len(sorted_raw)):
        if sorted_raw[i - 1].name == sorted_raw[i].name:
            raise GraphError(f"duplicate unit: {sorted_raw[i].name}")

    name_to_slot = {u.name: idx for idx, u in enumerate(sorted_raw)}
    units: list[CheckUnit] = []
    for slot, ru in enumerate(sorted_raw):
        seen: set[int] = set()
        internal: list[int] = []
        for dep_name in ru.deps:
            dep_slot = name_to_slot.get(dep_name)
            if dep_slot is None:
                continue
            if dep_slot == slot:
                raise GraphError(f"self-dependency: {ru.name}")
            if dep_slot not in seen:
                seen.add(dep_slot)
                internal.append(dep_slot)
        units.append(
            CheckUnit(
                slot=slot,
                name=ru.name,
                path=ru.path,
                cost=max(1, ru.cost),
                deps=tuple(internal),
            )
        )
    return UnitGraph(units=tuple(units))


def filter_closed_subset(
    graph: UnitGraph, target_names: Optional[list[str]], limit: Optional[int]
) -> UnitGraph:
    """Select a dependency-closed subset of `graph` by explicit targets or topo limit."""
    if not target_names and limit is None:
        return graph

    selected_slots: set[int] = set()
    if target_names:
        name_map = {u.name: u.slot for u in graph.units}
        stack: list[int] = []
        for nm in target_names:
            if nm not in name_map:
                raise GraphError(f"requested module not in package: {nm}")
            stack.append(name_map[nm])
        while stack:
            s = stack.pop()
            if s in selected_slots:
                continue
            selected_slots.add(s)
            stack.extend(graph.units[s].deps)
    else:
        assert limit is not None
        if limit < 1:
            raise ValueError("--limit must be >= 1")
        # Peel in exact wave order so prefix of size `limit` is dependency-closed.
        plan = plan_parallel_waves(1, graph)
        for wave in plan.waves:
            for s in wave.lpt_order:
                if len(selected_slots) >= limit:
                    break
                selected_slots.add(s)
            if len(selected_slots) >= limit:
                break

    sub_raw = [
        RawUnit(
            name=u.name,
            path=u.path,
            cost=u.cost,
            deps=tuple(graph.units[d].name for d in u.deps),
        )
        for u in graph.units
        if u.slot in selected_slots
    ]
    return build_unit_graph(sub_raw)


def assign_lpt_buckets(
    jobs: int, graph: UnitGraph, wave_units: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[WorkerBucket, ...]]:
    """Exact `Core.ParallelCheck.assignLptBuckets`: LOC desc, slot asc tie-break."""
    if jobs < 1:
        raise ValueError(f"worker budget must be >= 1 (got {jobs})")
    ranked = tuple(
        sorted(wave_units, key=lambda s: (-graph.units[s].cost, s))
    )
    loads = [0] * jobs
    tasks: list[list[int]] = [[] for _ in range(jobs)]
    for s in ranked:
        # Smallest worker_idx wins ties, matching `argminLoad`.
        best_w = min(range(jobs), key=lambda w: (loads[w], w))
        tasks[best_w].append(s)
        loads[best_w] += graph.units[s].cost
    buckets = tuple(
        WorkerBucket(worker_idx=w, load=loads[w], tasks=tuple(tasks[w]))
        for w in range(jobs)
    )
    return ranked, buckets


def plan_parallel_waves(jobs: int, graph: UnitGraph) -> ParallelPlan:
    """Exact `Core.ParallelCheck.planParallelWaves` topological wave peeling."""
    if jobs < 1:
        raise ValueError(f"worker budget must be >= 1 (got {jobs})")
    n = len(graph.units)
    remaining = list(range(n))
    done: set[int] = set()
    waves: list[Wave] = []
    wave_idx = 0

    while remaining:
        ready = [u for u in remaining if all(d in done for d in graph.units[u].deps)]
        if not ready:
            cyc = ", ".join(graph.units[u].name for u in remaining)
            raise GraphError(f"cyclic dependency among: {cyc}")
        ready_set = set(ready)
        remaining = [u for u in remaining if u not in ready_set]

        ordered = tuple(sorted(ready))
        lpt_order, buckets = assign_lpt_buckets(jobs, graph, ordered)
        costs = [graph.units[u].cost for u in ordered]
        wave_work = sum(costs)
        crit = max(costs)
        makespan = max((b.load for b in buckets), default=0)
        waves.append(
            Wave(
                wave_idx=wave_idx,
                wave_work=wave_work,
                critical_cost=crit,
                makespan=makespan,
                units=ordered,
                lpt_order=lpt_order,
                buckets=buckets,
            )
        )
        done.update(ordered)
        wave_idx += 1

    return ParallelPlan(
        jobs=jobs,
        phase1_order=tuple(range(n)),
        waves=tuple(waves),
        total_work=sum(w.wave_work for w in waves),
        critical_path=sum(w.critical_cost for w in waves),
        scheduled_span=sum(w.makespan for w in waves),
    )


def verify_wave_independence(graph: UnitGraph, plan: ParallelPlan) -> WaveCertificate:
    """Exact `Core.ParallelCheck.verifyWaveIndependence`: certify 0 violations."""
    violations: list[str] = []
    unit_wave: dict[int, int] = {}

    for w in plan.waves:
        for u in w.units:
            if u in unit_wave:
                violations.append(f"duplicate unit in plan: {graph.units[u].name}")
            else:
                unit_wave[u] = w.wave_idx

    for u in graph.units:
        if u.slot not in unit_wave:
            violations.append(f"missing unit: {u.name}")

    for u in graph.units:
        wu = unit_wave.get(u.slot)
        if wu is None:
            continue
        for d in u.deps:
            wd = unit_wave.get(d)
            if wd is None:
                continue
            if wd == wu:
                violations.append(
                    f"same-wave conflict: {u.name} depends on {graph.units[d].name} in wave {wu}"
                )
            elif wd > wu:
                violations.append(
                    f"backward edge: {u.name}(w{wu}) depends on {graph.units[d].name}(w{wd})"
                )

    for w in plan.waves:
        flat = tuple(sorted(s for b in w.buckets for s in b.tasks))
        if flat != w.units:
            violations.append(f"worker bucket partition mismatch in wave {w.wave_idx}")

    if violations:
        raise WaveVerificationError("\n".join(violations))

    max_width = max((len(w.units) for w in plan.waves), default=0)
    return WaveCertificate(
        unit_count=len(graph.units), wave_count=len(plan.waves), max_width=max_width
    )


# ---------------------------------------------------------------------------
# Concurrent wave dispatch and deterministic SHA-256 verification
# ---------------------------------------------------------------------------


def _query_ttc_version(compiler: Path, env: dict[str, str]) -> Optional[str]:
    try:
        out = subprocess.check_output(
            [str(compiler), "--ttc-version"], env=env, text=True, stderr=subprocess.DEVNULL
        ).strip()
        m = re.search(r"(\d+)", out)
        return m.group(1) if m else None
    except (OSError, subprocess.SubprocessError):
        return None


def _precreate_ttc_dirs(
    build_dir: Path, ttc_version: Optional[str], units: tuple[CheckUnit, ...]
) -> None:
    """Create all TTC parent directories before dispatch to prevent concurrent mkdir races."""
    if ttc_version is None:
        return
    base = build_dir / "ttc" / ttc_version
    for u in units:
        parts = u.name.split(".")
        if len(parts) > 1:
            base.joinpath(*parts[:-1]).mkdir(parents=True, exist_ok=True)
        else:
            base.mkdir(parents=True, exist_ok=True)


def _worker_cmd(
    driver: DriverKind,
    compiler: Path,
    pkg: PackageSpec,
    build_dir: Path,
    unit: CheckUnit,
    front_prefix: Optional[Path],
) -> list[str]:
    if driver == DriverKind.IDRIS2:
        cmd = [
            str(compiler),
            "--check",
            "--no-banner",
            "--no-color",
            "--source-dir",
            str(pkg.source_dir),
            "--build-dir",
            str(build_dir),
        ]
        for dep in pkg.depends:
            cmd.extend(["-p", dep])
        cmd.extend(pkg.opts)
        cmd.append(str(unit.path))
        return cmd

    out_uir = build_dir / "uir" / f"{unit.name.replace('.', '_')}.uir"
    out_uir.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        str(compiler),
        str(unit.path),
        "-o",
        str(out_uir),
        "--source-dir",
        str(pkg.source_dir),
    ]
    if front_prefix is not None:
        cmd.extend(["--prefix", str(front_prefix)])
    for dep in pkg.depends:
        cmd.extend(["-p", dep])
    for opt in pkg.opts:
        if opt in ("--total", "--no-prelude"):
            cmd.append(opt)
    return cmd


def _run_unit(
    driver: DriverKind,
    compiler: Path,
    pkg: PackageSpec,
    build_dir: Path,
    unit: CheckUnit,
    env: dict[str, str],
    timeout_s: float,
    front_prefix: Optional[Path],
) -> TaskOutcome:
    cmd = _worker_cmd(driver, compiler, pkg, build_dir, unit, front_prefix)
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(pkg.pkg_dir),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    dt = time.perf_counter() - t0
    diag = (proc.stderr or "") + (proc.stdout if proc.returncode != 0 else "")
    return TaskOutcome(
        slot=unit.slot,
        name=unit.name,
        elapsed_s=dt,
        returncode=proc.returncode,
        stderr=diag.strip(),
    )


def hash_artifacts(build_dir: Path, suffix: str) -> tuple[dict[str, str], str]:
    """Compute canonical SHA-256 manifest of all `*<suffix>` outputs under `build_dir`."""
    manifest: dict[str, str] = {}
    root_hasher = hashlib.sha256()
    if build_dir.is_dir():
        files = sorted(
            (p for p in build_dir.rglob(f"*{suffix}") if p.is_file()),
            key=lambda p: p.relative_to(build_dir).as_posix(),
        )
        for path in files:
            rel = path.relative_to(build_dir).as_posix()
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            manifest[rel] = digest
            root_hasher.update(f"{rel}\0{digest}\n".encode("utf-8"))
    return manifest, root_hasher.hexdigest()


def run_wave_build(
    pkg: PackageSpec,
    graph: UnitGraph,
    jobs: int,
    driver: DriverKind,
    compiler: Path,
    build_dir: Path,
    env: dict[str, str],
    timeout_s: float,
    clean: bool,
    verbose: bool,
    front_prefix: Optional[Path] = None,
) -> BuildReport:
    """Plan, verify, and execute topological waves across `jobs` concurrent workers."""
    plan = plan_parallel_waves(jobs, graph)
    cert = verify_wave_independence(graph, plan)

    if clean and build_dir.exists():
        shutil.rmtree(build_dir)
    build_dir.mkdir(parents=True, exist_ok=True)

    ttc_ver = _query_ttc_version(compiler, env) if driver == DriverKind.IDRIS2 else None
    _precreate_ttc_dirs(build_dir, ttc_ver, graph.units)

    t0 = time.perf_counter()
    for wave in plan.waves:
        wave_t0 = time.perf_counter()
        width = min(jobs, len(wave.lpt_order))
        # Dispatch in exact LPT order (LOC descending, slot ascending) onto P workers.
        if width <= 1:
            outcomes = [
                _run_unit(
                    driver, compiler, pkg, build_dir, graph.units[s], env, timeout_s, front_prefix
                )
                for s in wave.lpt_order
            ]
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=width) as pool:
                futs = [
                    pool.submit(
                        _run_unit,
                        driver,
                        compiler,
                        pkg,
                        build_dir,
                        graph.units[s],
                        env,
                        timeout_s,
                        front_prefix,
                    )
                    for s in wave.lpt_order
                ]
                outcomes = [f.result() for f in futs]

        # Canonical slot merge order (independent of asynchronous worker completion).
        outcomes.sort(key=lambda o: o.slot)
        failures = [o for o in outcomes if o.returncode != 0]
        if failures:
            lines = [f"wave {wave.wave_idx} failed ({len(failures)} module(s)):"]
            for fail in failures:
                lines.append(f"  - {fail.name} (exit {fail.returncode}):\n{fail.stderr}")
            raise RuntimeError("\n".join(lines))

        if verbose:
            wave_dt = time.perf_counter() - wave_t0
            print(
                f"  wave {wave.wave_idx:02d}: {len(wave.units):3d} modules "
                f"(work={wave.wave_work:5d} LOC, makespan={wave.makespan:4d}) "
                f"in {wave_dt:.2f}s",
                flush=True,
            )

    elapsed = time.perf_counter() - t0
    suffix = ".ttc" if driver == DriverKind.IDRIS2 else ".uir"
    manifest, root_sha = hash_artifacts(build_dir, suffix)
    return BuildReport(
        jobs=jobs,
        build_dir=build_dir,
        elapsed_s=elapsed,
        plan=plan,
        cert=cert,
        manifest=manifest,
        root_sha256=root_sha,
    )


def compare_manifests(a: BuildReport, b: BuildReport) -> tuple[bool, list[str]]:
    """Verify byte-identical artifact sets and SHA-256 digests between two runs."""
    diffs: list[str] = []
    keys_a = set(a.manifest)
    keys_b = set(b.manifest)
    for missing in sorted(keys_a - keys_b):
        diffs.append(f"missing in jobs={b.jobs}: {missing}")
    for extra in sorted(keys_b - keys_a):
        diffs.append(f"extra in jobs={b.jobs}: {extra}")
    for rel in sorted(keys_a & keys_b):
        if a.manifest[rel] != b.manifest[rel]:
            diffs.append(
                f"digest mismatch {rel}: jobs={a.jobs} ({a.manifest[rel][:16]}) "
                f"!= jobs={b.jobs} ({b.manifest[rel][:16]})"
            )
    return (len(diffs) == 0 and a.root_sha256 == b.root_sha256), diffs


def print_plan(pkg: PackageSpec, graph: UnitGraph, plan: ParallelPlan, cert: WaveCertificate) -> None:
    pred_speedup = plan.total_work / plan.scheduled_span if plan.scheduled_span > 0 else 1.0
    ideal_speedup = plan.total_work / plan.critical_path if plan.critical_path > 0 else 1.0
    print(f"package:          {pkg.name} ({cert.unit_count} modules)")
    print(f"verified:         0 cycles, 0 intra-wave violations, 0 backward edges")
    print(f"waves:            {cert.wave_count} (max width {cert.max_width}, jobs={plan.jobs})")
    print(
        f"LOC work/crit/LPT:{plan.total_work} / {plan.critical_path} / {plan.scheduled_span} "
        f"(LPT predicted {pred_speedup:.2f}x, critical-path ceiling {ideal_speedup:.2f}x)"
    )
    for w in plan.waves:
        top = ", ".join(
            f"{graph.units[s].name}({graph.units[s].cost})" for s in w.lpt_order[:4]
        )
        suffix = f", +{len(w.units) - 4} more" if len(w.units) > 4 else ""
        print(
            f"  wave {w.wave_idx:02d}: n={len(w.units):3d} work={w.wave_work:5d} "
            f"crit={w.critical_cost:4d} lpt={w.makespan:4d} | {top}{suffix}"
        )


def parse_args(argv: list[str]) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="Deterministic multi-core DAG wave builder for Idris 2 .ipkg packages."
    )
    ap.add_argument("ipkg", type=Path, help="Path to .ipkg package file")
    ap.add_argument(
        "-j",
        "--jobs",
        type=int,
        default=detect_p_cores(),
        help="Concurrent workers per wave (default: host P-cores)",
    )
    ap.add_argument(
        "--driver",
        choices=("idris2", "front"),
        default="idris2",
        help="Worker compiler driver (default: idris2)",
    )
    ap.add_argument("--compiler", type=Path, default=None, help="Explicit compiler binary path")
    ap.add_argument("--build-dir", type=Path, default=None, help="Override package build directory")
    ap.add_argument(
        "--front-prefix",
        type=Path,
        default=None,
        help="Prefix directory passed to idris-llvm-front (--prefix)",
    )
    ap.add_argument(
        "--modules",
        type=str,
        default=None,
        help="Comma-separated target modules (closed over internal deps)",
    )
    ap.add_argument(
        "--limit",
        type=int,
        default=None,
        help="Check only the first N modules in wave order (dependency-closed)",
    )
    ap.add_argument(
        "--plan-only",
        action="store_true",
        help="Parse DAG, verify waves, print schedule, and exit without compiling",
    )
    ap.add_argument(
        "--verify-determinism",
        type=int,
        nargs=2,
        metavar=("JOBS_A", "JOBS_B"),
        default=None,
        help="Run clean builds with JOBS_A and JOBS_B and verify SHA-256 byte-identity",
    )
    ap.add_argument("--clean", action="store_true", help="Remove build-dir before building")
    ap.add_argument("--timeout", type=float, default=300.0, help="Per-module timeout in seconds")
    ap.add_argument("-v", "--verbose", action="store_true", help="Print per-wave timing lines")
    return ap.parse_args(argv)


def main(argv: list[str]) -> int:
    args = parse_args(argv)
    if args.jobs < 1:
        print(f"error: --jobs must be >= 1 (got {args.jobs})", file=sys.stderr)
        return 2

    driver = DriverKind(args.driver)
    compiler = (args.compiler or default_compiler(driver)).resolve()

    pkg = parse_ipkg(args.ipkg)
    raw = load_raw_units(pkg, pkg.modules)
    full_graph = build_unit_graph(raw)
    target_list = [m.strip() for m in args.modules.split(",") if m.strip()] if args.modules else None
    graph = filter_closed_subset(full_graph, target_list, args.limit)

    plan = plan_parallel_waves(args.jobs, graph)
    cert = verify_wave_independence(graph, plan)
    if args.plan_only:
        print_plan(pkg, graph, plan, cert)
        return 0

    if not compiler.is_file():
        print(f"error: compiler binary not found: {compiler}", file=sys.stderr)
        return 1

    env = build_host_env(repo_root())
    base_build_dir = (args.build_dir or pkg.build_dir).resolve()

    if args.verify_determinism is not None:
        ja, jb = args.verify_determinism
        if ja < 1 or jb < 1:
            print("error: --verify-determinism job counts must be >= 1", file=sys.stderr)
            return 2
        print_plan(pkg, graph, plan_parallel_waves(jb, graph), cert)
        print(f"\n[1/2] clean build --jobs {ja} -> {base_build_dir / f'j{ja}'}", flush=True)
        rep_a = run_wave_build(
            pkg, graph, ja, driver, compiler, base_build_dir / f"j{ja}",
            env, args.timeout, clean=True, verbose=args.verbose, front_prefix=args.front_prefix,
        )
        print(
            f"      done: {len(rep_a.manifest)} artifacts in {rep_a.elapsed_s:.2f}s "
            f"(sha256={rep_a.root_sha256})",
            flush=True,
        )
        print(f"[2/2] clean build --jobs {jb} -> {base_build_dir / f'j{jb}'}", flush=True)
        rep_b = run_wave_build(
            pkg, graph, jb, driver, compiler, base_build_dir / f"j{jb}",
            env, args.timeout, clean=True, verbose=args.verbose, front_prefix=args.front_prefix,
        )
        print(
            f"      done: {len(rep_b.manifest)} artifacts in {rep_b.elapsed_s:.2f}s "
            f"(sha256={rep_b.root_sha256})",
            flush=True,
        )
        ok, diffs = compare_manifests(rep_a, rep_b)
        speedup = rep_a.elapsed_s / rep_b.elapsed_s if rep_b.elapsed_s > 0 else 0.0
        print(
            f"\nspeedup (--jobs {ja} vs --jobs {jb}): "
            f"{rep_a.elapsed_s:.2f}s -> {rep_b.elapsed_s:.2f}s ({speedup:.2f}x)"
        )
        if not ok:
            print("DETERMINISM CHECK FAILED:", file=sys.stderr)
            for d in diffs[:20]:
                print(f"  {d}", file=sys.stderr)
            return 1
        print(
            f"DETERMINISM VERIFIED: {len(rep_a.manifest)}/{len(rep_b.manifest)} "
            f"artifacts 100% SHA-256 byte-identical ({rep_a.root_sha256})"
        )
        return 0

    rep = run_wave_build(
        pkg, graph, args.jobs, driver, compiler, base_build_dir,
        env, args.timeout, clean=args.clean, verbose=args.verbose, front_prefix=args.front_prefix,
    )
    print(
        f"built {pkg.name}: {cert.unit_count} modules in {cert.wave_count} waves "
        f"(jobs={rep.jobs}, {rep.elapsed_s:.2f}s, {len(rep.manifest)} artifacts, "
        f"sha256={rep.root_sha256})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
