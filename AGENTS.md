<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Working on idris-llvm

`idris-llvm` compiles a strict monomorphic subset of Idris 2 straight to native
CPU, Wasm64, GPU and TPU code through a closed 38-op (hard cap ≤ 45)
Scoped-Region `UOp` IR, a pure `%default total` Idris 2 middle-end and emitter
suite (`compiler/uop/`), and LLVM 24 (`clang` + O3 + ThinLTO + `lld`) alongside
pure Idris 2 Apple Metal, NVIDIA PTX and Google TPU (plain-text StableHLO MLIR
and Mosaic) emitters. There is **no MLIR C++ build/dependency, no TableGen, no
ODS, and no `specgen`**. Comments explain why the code is the way it is; they
cite no documents and no rule numbers.

## What comes first

- **Representation first (with Brooks's Limit).** Every agent that edits code
  reads `.claude/skills/representation-first/SKILL.md` in full before its
  first edit, and `.claude/skills/testing-by-search/SKILL.md` before touching
  a test. Before adding a branch, flag or guard, change the data, types and
  invariants until the case is not special or not expressible — without
  building template interpreters or proof towers that still check at runtime.
- **Hard LOC discipline.** Keep `compiler/front/`, `compiler/uop/` and
  `runtime/rust/` lean and compact. If a subsystem grows bloated, fix its
  representation before adding features.
- **Fast self-hosting first (the OCaml model).** Compile quickly, self-host
  byte-identically (`stage 2 == stage 3`), and generate great code from the
  facts the representation keeps. An optimization may be missed; the facts
  that license it may not be lost.
- **Always-green `main`.** Never commit unbuilt or failing code. Every change
  compiles cleanly and passes its full verification gate before moving on.

## How work is done

- Decide by these principles and the evidence in front of you. Take to the
  owner only what they leave open (language meaning, user promises, scope),
  one issue at a time, with what each option costs and buys.
- **Hard cutover, hard culling.** Replace the old form outright (no shim,
  alias, dual path, fallback, compatibility flag, or "remove later") and
  delete the dead code, tests and comments it leaves.
- **Delete before you optimize.** Every pass, op, runtime function, test,
  tool and patch earns its keep with measurements.
- **A blowup is a bug**, fixed at its cause; never a governor or cap that
  keeps a runaway job alive.
- **Done means built, run, and passing** here on arm64 macOS. Type-checked is
  not built, and built is not run. Measure memory by physical footprint, not
  RSS, and report numbers honestly.
- **Disjoint ownership or standard git branches/worktrees.** No shared-tree
  hunk-surgery scripts.

## Targets, toolchain and linking

- **All CPU targets use 64-bit pointers and machine words.** WebAssembly is
  a first-class CPU target with one profile, `wasm64-unknown-unknown` with
  Memory64 and mandatory `+simd128,+bulk-memory,+tail-call` (freestanding
  libraries with zero imports). Preserve the declared widths of scalar values,
  tags and wire fields independently of the machine word.
- Native CPU profiles include arm64 macOS (16 KiB pages, PIE on `libSystem`),
  arm64 Linux (4 KiB or 16 KiB pages) and x86_64 Linux (4 KiB pages,
  AVX2/FMA/BMI2 `zen3` default plus `zen4`/`zen5`). Linux programs use PIE on
  `glibc`. Keep the platform facts in `UOp.TargetProofs`. The device backends
  (`idris-llvm-device`) target Apple Metal (8×8×8 `simdgroup_matrix` and Metal
  4.0 cooperative tensors), NVIDIA PTX (`sm_86`, `sm_120a`, `sm_100a`) and
  Google TPU (plain-text StableHLO MLIR and Mosaic for `tpu-v6e`/`tpu-v7`,
  plus freestanding PJRT host bridge in `packages/device-hosts/Tpu/`).
  `tools/bootstrap.sh` builds the toolchain on supported native hosts.
- Nothing assumes x86, arm64, Linux, ELF, glibc or a page size outside the
  target's entry in `tools/idris/Platform.idr`, `HwTarget`, and
  `tools/bootstrap.sh`. Intrinsics go through LLVM; no inline asm, no cpuid
  outside `runtime/rust/platform/cpu.c`, OS calls behind
  `runtime/rust/platform/` (and `runtime/Platform/`). Heap references are raw,
  untagged addresses (Apple Silicon DMP friendly).
- **Static linking:** link the OS's C library dynamically (`libSystem`,
  `glibc`) and everything else statically (our tools, every compiled program,
  LLVM and pinned `libc++`). The one exception is Chez Scheme loading Idris's
  support library during bootstrap.
- **Toolchain lives under `.toolchain/`**, built by `./dev bootstrap` (LLVM 24
  built with `clang;lld` only — no MLIR — plus pinned CMake, Ninja, GMP,
  `snmalloc`, `simdutf`, `simdjson`, Chez Scheme, Idris 2 from the
  `third_party/Idris2` submodule, and pinned nightly Rust via `rustup`); never
  touch global compilers or shell configs. LLVM and `third_party/Idris2` track
  `main`; other dependencies stay pinned in `toolchain.lock.json` (and nightly
  Rust in `packages/rust2idris/rust-toolchain.toml` and `rustc-commit`).

## The language

- **Strict subset of Idris 2, never a contradiction.** The compiler may refuse
  a program upstream accepts; an accepted program means what upstream's
  language says, and every flag, pragma and default (`partial`, `covering`,
  `total`, `%default`, `--total`) means what it means upstream.
- **Eager evaluation.** An unused computation's crash or divergence happens.
  Only a derived effect row with neither `CRASH` nor `DIVERGE` (nor `IO` nor
  `EXIT` nor `WAIT`) licenses deleting or moving a call.
- **Totality and erased-premise soundness.** Totality removes `DIVERGE`
  (`mustprogress`) but not `CRASH`. An erased quantity-0 proof (`LT`, `LTE`,
  `Fin`, `Equal`, `Void`) is trusted **only** when its transitive `refersTo`
  closure is total, covering, strictly positive, and escape-hatch-free;
  otherwise it states nothing (never UB, never refused).
- **No Chez oracle.** A test's expected files, our own reference checkers, and
  `runtime/`'s documented semantics are the specification — never compare
  against Chez.
- **Monomorphic by construction.** Bounded choices compile via specialization,
  closed sums, and defunctionalization. Megamorphic constructs are refused
  with a structured 4-field `unsupported` error (`what`, `where`, `why` rule
  enum, `guidance`), decided by total analyses — never by optimizer luck,
  never silently boxed.
- **Frame-limited counted memory (no GC, no cycles).** Reference knots are
  refused (`knots`); unproven library `in_place` promises on quantity-1
  parameters are refused (`uniqueness`).
- **Proper tail calls, TRMC, and statically bounded native stacks.** Tail
  calls (`tailcc`/`musttail`) never grow the stack; TRMC self-calls become
  destination loops; eligible non-tail recursive SCCs take a statically
  verified bounded native-stack fast path (`nativeFastBudget = 64` frames in
  `UOp.Pass.FrameCycles`) before spilling to headerless, linkless contiguous
  LIFO frame stacks (`runtime/rust/frames.rs`). Acyclic native stack depth is
  computed at build time from LLVM `.stack_sizes` sections and frame-size
  reports (`UOp.Emit.Driver`).
- **Strict hosts & Unix exit table.** Programs commit nothing before use and
  start under `overcommit_memory=2` and `ulimit -v`. Exit codes: `0` returned,
  `n` for `exit n` (outside 0..255 crashes), `1` crashed, `111` OOM, `126`
  unsupported CPU/page, `SIGABRT` internal error; stderr `<program>: fatal: <cause>`.
- **Single-meaning primitives.** Runtime primitives (strings, bigints, IO,
  buffers, frames, reactor, shards) live once in the `#![no_std]` Rust runtime
  under `runtime/rust/` (with ThinLTO fast paths imported from
  `idris_rt.thin.o`). Inline scalar arithmetic semantics, bounds, and
  compile-time folding live once in `UOp.Op`, `UOp.Pass.Rewrite`, and
  `UOp.Emit.LLVM`.
- **Rust is the one foreign world.** Refuse `%foreign`, C ABI exports, raw
  pointers, and finalizers as `unsupported`. Sync & async Rust interop goes
  through unified LLVM bitcode linking on our shared `snmalloc` heap; Rust
  never calls back into Idris.

## The IR, Middle-End, and Emitters (`compiler/uop/`)

- **Closed Scoped-Region UOp IR (38 ops, hard cap ≤ 45)** formalized, proved,
  optimized, and emitted in `compiler/uop/` (`%default total` Idris 2) with
  ordered `Region` spines (`params`, `stmts[]`, `term`) and canonical binary
  (`UIR\x11`, wire version 17) / ASCII `.uir` codecs. Zero dual-role ops:
  `opCanHashCons o == (opRole o == RolePure)` — only `OpConst`, `OpAlu`,
  `OpCast`, and `OpWhere` are `RolePure` (with recipe-checked scalar/unmanaged
  results). `OpField`, `OpTag`, `OpArrayIndex`, and `OpArrayView` are
  scheduled `RoleStmt` reads (`MemPure`/`MemEffectOnly`, never hash-consed at
  construction; `UOp.Pass.Rewrite` reuses earlier reads in scope until a memory
  barrier invalidates them). TRMC holes live under `OpHole`; `TReuseTok` is
  minted exclusively by `OpReset`; `OpCon` is NEVER hash-consed; `OpGuard`
  returns a witnessed `UOpId`. Leaf runtime calls, Rust shims, and shard
  dispatches share one `OpExtCall` op; there are no `OpParam`, `OpJoin`,
  `OpLoop`, `OpWait`, `OpAsyncCopy`, `OpUnreachable`, `CUSTOM`, `VECTORIZE`,
  `GEP`, `STACK`, `AFTER`, `END`, `FORK`, or e-graph ops.
- **Pure `%default total` Idris 2 middle-end (`compiler/uop/`).** All IR passes
  live in `compiler/uop/src/UOp/Pass/` (layout, defunctionalization, inlining,
  constant/algebraic rewrites, flow-sensitive Miné DBM zones, array fusion and
  Rangeify, explicit concurrency lowering in `Ordered.idr` for
  `Concurrent.Parallel.mapChunks` and `Concurrent.Sharded.at`, borrow
  inference, Perceus RC, FBIP reuse, static promotion, TRMC destination loops,
  bounded native-stack fast path and headerless LIFO frame stacks), backed by
  machine-checked theorems in `UOp.Proof.*`, ownership/credit verifiers
  (`ExpandReuse.idr`, `Destination.idr`, `FrameCredits.idr`), and the
  proof-carrying roofline tensor scheduler in `UOp.Schedule.*`. Structural
  properties (`ty`, `shape`, flow-insensitive `interval`, local 5-bit `effects`
  = `IO|CRASH|DIVERGE|EXIT|WAIT`, `has_effectful_drop`, `is_send`,
  `covered_promise`, `cost`) stay separate from immutable `TypeId`s — never
  bake mutable optimization facts (`Hold`, `Unique`, `Static`) into immutable
  `TypeId`s.
- **Pure Idris 2 emitters (`compiler/uop/src/UOp/Emit/`).** All backends live
  in pure Idris 2 (`UOp.Emit.Driver`, `UOp.Emit.LLVM.*`, `UOp.Emit.Wasm`,
  `UOp.Emit.Metal.*`, `UOp.Emit.PTX.*`, `UOp.Emit.TPU.*`), driving LLVM 24
  (`opt` + sharded ThinLTO O3 + `lld`) for CPU/Wasm64 and direct source
  emission for Metal, PTX, and TPU (StableHLO/Mosaic). Obey all LLVM soundness
  rules: `!invariant.group` on immutable cell loads + mandatory
  `llvm.launder.invariant.group.p0` on every allocation and recycle;
  `idris_rt_cell` / `idris_rt_free_token` / `idris_rt_free_sized` with proper
  `alloc-family`/`allockind` attributes and ThinLTO `idris_rt.thin.o` fast-path
  importing in release mode; sound `noalias` gating; `memory(read)` on pure
  readers; no TBAA.
- **`#![no_std]` Rust runtime (`runtime/rust/`) and lean native shims.** The
  runtime is `#![no_std]` Rust (`idris-rt`, `idris-rt-entry`, `idris-rt-shard`,
  `idris-rt-reactor-native`) compiled into `libidris_rt.a` /
  `libidris_rt_checked.a` plus `idris_rt.thin.o` (TLS-free and
  init-section-free, verified by `./dev check-archive`), alongside
  `runtime/rust/platform/cpu.c` and small C/C++/Obj-C++ shims in
  `tools/runtime-libs/` (`snmalloc`/`simdutf`) and `packages/device-hosts/`
  (`Ml/`, `Tpu/`). Keep native C/C++ helpers plain, iterative, and compiled
  with assertions ON (never `NDEBUG`).

## The Idris side (`compiler/` and `libs/`)

- **Two hosts, always:** all our Idris (`compiler/checker`, `compiler/uop`,
  `compiler/front`, `libs/`) compiles under stock Idris 2 on Chez and under
  `idris-llvm` itself in the strict subset. Linearity is a performance property,
  never a correctness one; `libs/` primitives (including rank-2 `Linear.ST`:
  `STRef`, `STArray`, `STVec`, `STTable`, `STBitSet`, zero-copy `Borrow`) keep
  pure bodies as their meaning on stock Chez and compile to direct unboxed
  in-place loops on `idris-llvm`.
- **Type-driven Idris, zero `believe_me` in our code.** Use indices, views,
  erased proofs, and QTT `0`/`1`/`ω` where they eliminate real runtime checks;
  do not build 35k-line termination proof towers that still check bounds at
  runtime.
- **`compiler/checker` is ours** (derived from Idris 2 with attribution); it
  carries our linear-array lexer/parser, flat-buffer TTC codecs, bit-parallel
  size-change termination, and open-addressed interning. Fix its bugs directly
  and evolve its representations post-self-host. Stock `third_party/Idris2`
  submodule stays unmodified except for pinned bootstrap patches.

## Upstream bugs

- Patch bugs in pinned upstreams (`LLVM`, `Clang`, `LLD`, `Idris2`,
  `snmalloc`, `simdutf`, `ChezScheme`) cleanly under
  `upstream/<NN>-<bug>/<project>.patch`, applied by `tools/bootstrap.sh` and
  verified by `tools/verify-pins.sh`, with a reproducer test in
  `tests/upstream-<bug>`. Delete any patch once the pin fixes it or nothing
  reaches it. Never send AI-generated PRs to upstream Idris 2.

## Tests and checks

- Tests assert contracts only (exit status, stdout/stderr, programmatic
  UOp/LLVM properties, `libidris_rt_checked.a` memory safety, differential
  pass-skipping checks) — never SSA names, clone numbers, or op order.
- Run `./dev uop-check`, `./dev build`, `./dev check-archive`, `./dev test`,
  and `./dev wasm-test` (plus `./dev devices` / `./dev self` when relevant)
  after changes — `./dev build` builds the frontend and compiler (there is no
  `./dev front`). Never report skipped tests as passed. Every test command has
  a timeout.
