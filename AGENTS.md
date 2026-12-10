<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Working on idris-llvm

`idris-llvm` compiles a strict subset of Idris 2 straight to native code
through our own hash-consed `UOp` IR and LLVM (`llvm::IRBuilder` → LLVM O3 +
`lld`). There is **no MLIR, no TableGen, no ODS, and no `specgen`**. Read
`BANKRUPTCY.md` before changing the architecture — it is the binding spec for
every subsystem, hard LOC cap, and future seam. Comments explain why the code
is the way it is; they cite no documents and no rule numbers.

## What comes first

- **Representation first (with Brooks's Limit).** Every agent that edits code
  reads `.claude/skills/representation-first/SKILL.md` in full before its
  first edit, and `.claude/skills/testing-by-search/SKILL.md` before touching
  a test. Before adding a branch, flag or guard, change the data, types and
  invariants until the case is not special or not expressible — without
  building template interpreters or proof towers that still check at runtime.
- **Hard LOC discipline.** The entire compiler core (`compiler/front/` +
  `core/`, excluding `compiler/checker/` and `runtime/`) stays under **20,000
  LOC** (target ~15,000 LOC). If a subsystem outgrows its budget, fix its
  representation before adding features.
- **Fast self-hosting first (the OCaml model).** Compile quickly, self-host
  byte-identically (`stage 2 == stage 3`), and generate great code from the
  facts the representation keeps. An optimization may be missed; the facts
  that license it may not be lost.
- **Always-green rungs.** Never commit unbuilt code to `main`. Each rung
  compiles cleanly and passes 100% of its gate before the next rung begins.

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

- **Four first-class targets:** arm64 macOS (`aarch64-apple-darwin`, 16 KiB
  pages, PIE on `libSystem`), arm64 Linux with 16 KiB pages, arm64 Linux with
  4 KiB pages, and x86_64 Linux with 4 KiB pages (each PIE on `glibc`). None
  is the default and none is the port; `tools/bootstrap.sh` builds the
  toolchain on any of them.
- Nothing assumes x86, arm64, Linux, ELF, glibc or a page size outside the
  target's entry in `CMakeLists.txt` and `tools/bootstrap.sh`. Intrinsics go
  through LLVM; no inline asm, no cpuid outside the target's startup check,
  OS calls behind `runtime/Platform/`. Heap references are raw, untagged
  addresses (Apple Silicon DMP friendly).
- **Static linking:** link the OS's C library dynamically (`libSystem`,
  `glibc`) and everything else statically (our tools, every compiled program,
  LLVM and pinned `libc++`). The one exception is Chez Scheme loading Idris's
  support library during bootstrap.
- **Toolchain lives under `.toolchain/`**, built by `make bootstrap` (LLVM
  built with `clang;lld` only — no MLIR); never touch global compilers or
  shell configs. LLVM and Idris 2 track `main`; other dependencies stay pinned
  to latest releases in `toolchain.lock.json`.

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
  destination loops; non-tail cycles live on headerless, linkless contiguous
  LIFO frame stacks (`runtime/Alloc/Frames.cpp`). Acyclic native stack depth
  is computed at build time from LLVM `DiagnosticInfoStackSize`.
- **Strict hosts & Unix exit table.** Programs commit nothing before use and
  start under `overcommit_memory=2` and `ulimit -v`. Exit codes: `0` returned,
  `n` for `exit n` (outside 0..255 crashes), `1` crashed, `111` OOM, `126`
  unsupported CPU/page, `SIGABRT` internal error; stderr `<program>: fatal: <cause>`.
- **Single-meaning primitives.** Runtime primitives (strings, bigints, IO,
  buffers) live once in `runtime/`, called natively by compile-time folders.
  Inline arithmetic lives once in `runtime/Numeric/` C++ templates (folder,
  bounds, LLVM lowering, runtime).
- **Rust is the one foreign world.** Refuse `%foreign`, C ABI exports, raw
  pointers, and finalizers as `unsupported`. Sync & async Rust interop
  (`BANKRUPTCY.md` §4.7) goes through unified LLVM bitcode linking on our
  shared `snmalloc` heap; Rust never calls back into Idris.

## The IR & C++ (`core/`)

- **Closed Scoped-Region UOp IR (45 ops, hard cap ≤ 45)** formalized and
  proved in `compiler/uop/` (Idris 2) and mirrored in a flat C++ arena
  `UOp(op, subop, flags, ty, home, src[], arg)` with ordered `Region` spines
  (`params`, `stmts[]`, `term`) and canonical binary (`UIR\x01`)/ASCII `.uir`
  codecs. Zero dual-role ops: `opCanHashCons o == (opRole o == RolePure)`
  (`FIELD` is 100% pure; TRMC holes live under `HOLE`; `TReuseTok` is minted
  exclusively by `RESET`; `CON` is NEVER hash-consed; heap-reading pure ops
  anchor causally in `stmts[]` and evict across memory barriers; `GUARD`
  returns a witnessed `UOpId`). Leaf runtime, future Rust shims, and shard
  `FORK` share one `EXT_CALL` op. No `CUSTOM`/`VECTORIZE`/`GEP`/`STACK`/
  `AFTER`/`END`/`FORK`/e-graph ops — see `BANKRUPTCY.md` §4.1.
- **Pure structural properties (`Props`)** indexed by `UOpId` / `TypeId`
  (`ty`, `shape`, flow-insensitive `interval`, local 5-bit `effects` =
  `IO|CRASH|DIVERGE|EXIT|WAIT`, `has_effectful_drop`, `is_send`,
  `covered_promise`, `cost`). Never bake mutable optimization facts (`Hold`,
  `Unique`, `Static`) into immutable `TypeId`s. Interprocedural `fn_effects`
  is a call-graph SCC fixpoint; `uses` is a computed reverse array;
  flow-sensitive Miné DBM zones run in `Opt.cpp`'s forward scoped walk.
- **Plain, fast-compiling C++23/26.** Exhaustive `switch`es over closed enums,
  small structs, flat dense integer-indexed vectors. No De Bruijn template
  interpreters, no pointer-keyed maps over freed IR, no recursion on input
  size (always iterative). LLVM and our C++ always build with assertions ON
  (never `NDEBUG`).
- **4-layer memory model (`Memory.cpp`) + direct LLVM IR (`EmitLLVM.cpp`).**
  Obey all LLVM soundness rules: `!invariant.group` on immutable cell loads +
  mandatory `llvm.intr.launder.invariant.group` on every allocation and
  recycle; opaque `idris_rt_cell`/`idris_rt_free_token` through O3 then
  force-inlined post-O3; sound `noalias` gating; `memory(read)` on pure
  readers; no TBAA.

## The Idris side (`compiler/` and `libs/`)

- **Two hosts, always:** all our Idris (`compiler/checker`, `compiler/uop`,
  `compiler/front`, `libs/`) compiles under stock Idris 2 on Chez and under
  `idris-llvm` itself in the strict subset. Linearity is a performance
  property, never a correctness one; `libs/` primitives keep pure bodies as
  their meaning on stock Chez, replaced via `Faster` hooks on `idris-llvm`.
- **Type-driven Idris, zero `believe_me` in our code.** Use indices, views,
  erased proofs, and QTT `0`/`1`/`ω` where they eliminate real runtime checks;
  do not build 35k-line termination proof towers that still check bounds at
  runtime.
- **`compiler/checker` is ours** (derived from Idris 2 with attribution); fix
  its bugs directly and evolve its representations post-self-host. Stock
  `third_party/Idris2` stays unmodified except for pinned bootstrap patches.

## Upstream bugs

- Patch bugs in pinned upstreams (`LLVM`, `Clang`, `LLD`, `Idris2`,
  `snmalloc`, `simdutf`, `ChezScheme`) cleanly under
  `upstream/<NN>-<bug>/<project>.patch`, applied by `tools/bootstrap.sh`,
  recorded in `PINS.md` with a reproducer test in `tests/upstream-<bug>`.
  Delete any patch once the pin fixes it or nothing reaches it. Never send
  AI-generated PRs to upstream Idris 2.

## Tests and checks

- Tests assert contracts only (exit status, stdout/stderr, programmatic
  UOp/LLVM properties, `idris_rt_checked.o` memory safety, differential
  pass-skipping checks) — never SSA names, clone numbers, or op order.
- Run `make build` and `make test` after changes; never report skipped tests
  as passed. Every test command has a timeout.
