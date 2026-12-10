<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-llvm

*Sub-zero cost abstractions: what you prove, you don't pay for.*

A whole-program compiler from a strict monomorphic subset of Idris 2 straight
to native code through a small hash-consed `UOp` IR and LLVM (`clang` / `lld`
— no MLIR).

## Status (2026-12-10 — Rung 0 Reset)

This repository is a clean-slate architectural reset (`BANKRUPTCY.md`),
replacing an earlier 584k-LOC MLIR experiment with a dense `<20k`-LOC compiler
core while salvaging the proven freestanding C++ runtime (`runtime/`), linear
and array libraries (`libs/`), QTT type checker (`compiler/checker/`), LLVM
driver/target infrastructure (`core/Driver`, `core/Target`), 34 C-baseline
benchmarks (`bench/`), and 850+ tests (`tests/`).

See [`BANKRUPTCY.md`](BANKRUPTCY.md) for the full specification, proposal
disposition, memory model, locked Sync/Async Rust + Shards + ML-kernel seams,
and the always-green Rung 0 → Rung 7 execution ladder.

## Architecture

```text
Idris 2 Source (.idr)
  │
  ▼  compiler/checker/   Trimmed Idris 2 QTT type checker
  ▼  compiler/front/     Simple total monomorphizer + TT -> .uir
  │
  ▼  core/               ~13k LOC C++23/26 (ZERO MLIR, ZERO TableGen)
       UOp + Props + Rewrite (hash-consed ~38-op IR, greedy PatternMatcher)
       Layout (DMP raw pointers, byte-class numerals, niche sums)
       Defunc + Opt + Arrays (10-411 movement/Rangeify + LArray move algebra)
       Memory (unified 4-layer Borrow + Perceus + FBIP Reuse + Escape)
       Tail (TRMC destination loops + constant-free LIFO frame stacks)
       EmitLLVM (direct llvm::IRBuilder, tailcc/musttail, SCC typed drops)
       Driver + Target (O3, post-O3 InlineAllocator, SCC bins, stack bounds)
  │
  ▼  runtime/ + lld      Freestanding snmalloc/GMP/simdutf/Ryu runtime
Native PIE Executable (arm64-darwin, arm64-linux 4K/16K, x86_64-linux)
```

## Layout

- `BANKRUPTCY.md` — binding reset architecture, LOC caps, and Rung 0–7 plan.
- `AGENTS.md` — repository engineering and language rules.
- `compiler/checker/` — our QTT type checker (with upstream Idris 2 attribution).
- `compiler/front/` — Idris frontend (Rung 3).
- `core/` — C++ UOp IR, passes, LLVM lowering, driver, and target codegen.
- `runtime/` — freestanding C++ runtime (`snmalloc`, GMP, `simdutf`, Ryu,
  `fast_float`, intrusive O(1)-stack RC, LIFO frame stacks, checked mode).
- `libs/` — `mlir-array`, `mlir-linear`, `mlir-hash` (two-host Idris libraries).
- `tests/` — Idris programs, structured refusals, runtime & upstream tests.
- `bench/` — 34 benchmarks paired with C `-O2` baselines.
- `upstream/` — pruned upstream patch quilt (`PINS.md`).
- `sources/` — compiler, PL, QTT, Perceus, and systems research archive.
- `tools/` — pinned toolchain bootstrap (`tools/bootstrap.sh`) and scripts.

## License

[0BSD](LICENSE). The Idris 2 dependency keeps its
[upstream license](third_party/Idris2/LICENSE).
